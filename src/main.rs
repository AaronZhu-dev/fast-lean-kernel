use fast_lean_kernel::kernel::decl::{
    check_arena_with_config, check_file_with_config, check_ndjson_bytes_with_config,
    topo_sort_olean_arena, CheckConfig, CheckStats,
};
use fast_lean_kernel::kernel::CheckPolicy;
use fast_lean_kernel::parse::olean_fast::load_module_closure_parallel;
use fast_lean_kernel::parse::olean_loader::{LoadOptions, ModuleClosureSummary, OleanSearchPath};
use fast_lean_kernel::parse::olean_private::load_module_closure_with_private;
use fast_lean_kernel::types::KernelOutcome;
use std::env;
use std::io::{self, Read};
use std::path::PathBuf;
use std::process;
use std::time::{Duration, Instant};

struct CliArgs {
    input_file: Option<String>,
    olean_modules: Vec<String>,
    lean_paths: Vec<String>,
    threads: Option<usize>,
    policy: Option<CheckPolicy>,
    public_only: bool,
    stats: bool,
    json: bool,
    help: bool,
}

fn print_usage() {
    println!(
        "Usage: fast-lean-kernel [OPTIONS] [FILE.ndjson]\n\
         \n\
         Modes:\n\
         \x20 [FILE.ndjson]            Verify a Lean4Lean NDJSON export (or $IN env var, or stdin)\n\
         \x20 --olean <Module>         Verify Lean 4 .olean module closure (repeatable)\n\
         \n\
         Options:\n\
         \x20 -j, --threads <N>        Worker threads (0 = all cores; default 1 for NDJSON, 0 for --olean)\n\
         \x20 --lean-path <Dir>        Search path for .olean lookup (repeatable, ':'/';'-separated; fallback: LEAN_PATH, LEAN_INIT_LIB)\n\
         \x20 --public-only            Load public .olean only (skip .olean.private proof bodies)\n\
         \x20 --strict-arena           Enforce strict Arena policy (reject unsafe/partial, decline trustCompiler)\n\
         \x20 --allow-unsafe           Use OleanLibrary policy (skip unsafe, typecheck partial & trust axioms)\n\
         \x20 --stats                  Print verification statistics to stderr\n\
         \x20 --json                   Print benchmark JSON summary to stdout\n\
         \x20 -h, --help               Show this help message"
    );
}

fn parse_threads_value(val: &str) -> Result<usize, String> {
    val.parse::<usize>()
        .map_err(|_| format!("invalid thread count: {val:?}"))
}

fn parse_args() -> Result<CliArgs, String> {
    let mut cli = CliArgs {
        input_file: None,
        olean_modules: Vec::new(),
        lean_paths: Vec::new(),
        threads: None,
        policy: None,
        public_only: false,
        stats: false,
        json: false,
        help: false,
    };

    let mut it = env::args().skip(1);
    let mut positional_only = false;

    while let Some(arg) = it.next() {
        if positional_only {
            if cli.input_file.is_some() {
                return Err(format!("unexpected extra positional argument: {arg}"));
            }
            cli.input_file = Some(arg);
            continue;
        }
        match arg.as_str() {
            "--" => {
                positional_only = true;
            }
            "-h" | "--help" => {
                cli.help = true;
            }
            "--strict-arena" => {
                cli.policy = Some(CheckPolicy::StrictArena);
            }
            "--allow-unsafe" => {
                cli.policy = Some(CheckPolicy::OleanLibrary);
            }
            "--public-only" => {
                cli.public_only = true;
            }
            "--stats" => {
                cli.stats = true;
            }
            "--json" => {
                cli.json = true;
            }
            "-j" | "--threads" => {
                let val = it
                    .next()
                    .ok_or_else(|| format!("{arg} requires a numeric argument"))?;
                cli.threads = Some(parse_threads_value(&val)?);
            }
            "--olean" => {
                let val = it
                    .next()
                    .ok_or_else(|| "--olean requires a module name".to_string())?;
                cli.olean_modules.push(val);
            }
            "--lean-path" => {
                let val = it
                    .next()
                    .ok_or_else(|| "--lean-path requires a directory path".to_string())?;
                cli.lean_paths.push(val);
            }
            s if s.starts_with("--threads=") => {
                let val = &s["--threads=".len()..];
                cli.threads = Some(parse_threads_value(val)?);
            }
            s if s.starts_with("-j=") => {
                let val = &s["-j=".len()..];
                cli.threads = Some(parse_threads_value(val)?);
            }
            s if s.starts_with("--olean=") => {
                cli.olean_modules.push(s["--olean=".len()..].to_string());
            }
            s if s.starts_with("--lean-path=") => {
                cli.lean_paths.push(s["--lean-path=".len()..].to_string());
            }
            s if s.starts_with('-') && s.len() > 1 => {
                return Err(format!("unknown option: {s}"));
            }
            _ => {
                if cli.input_file.is_some() {
                    return Err(format!("unexpected extra positional argument: {arg}"));
                }
                cli.input_file = Some(arg);
            }
        }
    }

    if !cli.olean_modules.is_empty() && cli.input_file.is_some() {
        return Err("cannot combine --olean with a positional NDJSON file".to_string());
    }

    Ok(cli)
}

fn push_split_paths(roots: &mut Vec<PathBuf>, value: &std::ffi::OsStr) {
    for part in env::split_paths(value) {
        #[cfg(windows)]
        {
            if !part.as_os_str().is_empty() {
                roots.push(part);
            }
        }
        #[cfg(not(windows))]
        {
            if let Some(s) = part.to_str() {
                for sub in s.split(';') {
                    if !sub.is_empty() {
                        roots.push(PathBuf::from(sub));
                    }
                }
            } else if !part.as_os_str().is_empty() {
                roots.push(part);
            }
        }
    }
}

fn build_search_path(cli_paths: &[String]) -> OleanSearchPath {
    let mut roots: Vec<PathBuf> = Vec::new();
    if !cli_paths.is_empty() {
        for p in cli_paths {
            push_split_paths(&mut roots, std::ffi::OsStr::new(p));
        }
    } else {
        if let Some(lp) = env::var_os("LEAN_PATH") {
            push_split_paths(&mut roots, &lp);
        }
        if let Some(init_lib) = env::var_os("LEAN_INIT_LIB") {
            if !init_lib.is_empty() {
                roots.push(PathBuf::from(init_lib));
            }
        }
    }
    OleanSearchPath::new(roots)
}

fn effective_thread_count(requested: usize) -> usize {
    if requested == 0 {
        std::thread::available_parallelism().map_or(1, |n| n.get())
    } else {
        requested
    }
}

fn json_non_neg_f64(v: f64) -> f64 {
    if v.is_finite() && v >= 0.0 {
        v
    } else {
        0.0
    }
}

fn peak_rss_mib() -> f64 {
    #[cfg(target_os = "linux")]
    {
        if let Ok(status) = std::fs::read_to_string("/proc/self/status") {
            for line in status.lines() {
                if let Some(rest) = line.strip_prefix("VmHWM:") {
                    if let Some(tok) = rest.split_whitespace().next() {
                        if let Ok(kib) = tok.parse::<f64>() {
                            return json_non_neg_f64(kib / 1024.0);
                        }
                    }
                }
            }
        }
        0.0
    }
    #[cfg(not(target_os = "linux"))]
    {
        0.0
    }
}

fn json_escape(s: &str) -> String {
    let mut out = String::with_capacity(s.len() + 2);
    out.push('"');
    for ch in s.chars() {
        match ch {
            '"' => out.push_str("\\\""),
            '\\' => out.push_str("\\\\"),
            '\n' => out.push_str("\\n"),
            '\r' => out.push_str("\\r"),
            '\t' => out.push_str("\\t"),
            c if (c as u32) < 0x20 => {
                out.push_str(&format!("\\u{:04x}", c as u32));
            }
            c => out.push(c),
        }
    }
    out.push('"');
    out
}

struct RunReport<'a> {
    label: &'a str,
    modules: &'a [String],
    threads: usize,
    policy: CheckPolicy,
    load_summary: Option<&'a ModuleClosureSummary>,
    stats: &'a CheckStats,
    total_wall: Duration,
    rss_mib: f64,
    outcome: &'a KernelOutcome,
}

fn policy_name(policy: CheckPolicy) -> &'static str {
    match policy {
        CheckPolicy::OleanLibrary => "olean_library",
        CheckPolicy::StrictArena => "strict_arena",
    }
}

fn print_stats_stderr(r: &RunReport<'_>) {
    let status = match r.outcome {
        KernelOutcome::Accepted => "ACCEPTED",
        KernelOutcome::Rejected(_) => "REJECTED",
        KernelOutcome::Declined(_) => "DECLINED",
    };
    eprintln!(
        "[fast-lean-kernel] {} | status={status} policy={:?} threads={} wall={:.3}s rss={:.1}MiB",
        r.label,
        r.policy,
        r.threads,
        r.total_wall.as_secs_f64(),
        r.rss_mib,
    );
    if let Some(load) = r.load_summary {
        eprintln!(
            "  load: modules={} bytes={} constants={} unique={} exprs={} elapsed={:.3}s (discover={:.3}s decode={:.3}s)",
            load.modules,
            load.total_bytes,
            load.constants,
            load.unique_constants,
            load.expr_nodes,
            load.elapsed.as_secs_f64(),
            load.discovery_time.as_secs_f64(),
            load.loading_time.as_secs_f64(),
        );
    }
    eprintln!(
        "  check: total={} safe_checked={} ind_blocks={} unsafe_skipped={} trust_axioms={} dag_time={:.3}s check_time={:.3}s",
        r.stats.total_decls,
        r.stats.safe_checked,
        r.stats.inductive_blocks,
        r.stats.unsafe_skipped,
        r.stats.trust_axioms,
        r.stats.dag_time.as_secs_f64(),
        r.stats.check_time.as_secs_f64(),
    );
    if r.stats.dag_nodes > 0 {
        eprintln!(
            "  dag: nodes={} edges={} ideal_weighted_speedup={:.2}x | cache: hits={} misses={} inserts={} evictions={}",
            r.stats.dag_nodes,
            r.stats.dag_edges,
            r.stats.ideal_weighted_speedup,
            r.stats.cache_stats.hits,
            r.stats.cache_stats.misses,
            r.stats.cache_stats.inserts,
            r.stats.cache_stats.evictions,
        );
    }
}

fn format_json_report(r: &RunReport<'_>) -> String {
    let ok = matches!(r.outcome, KernelOutcome::Accepted);
    let wall_s = json_non_neg_f64(r.total_wall.as_secs_f64()).max(1e-9);
    let rss_mib = json_non_neg_f64(r.rss_mib);
    let load_s = json_non_neg_f64(r.load_summary.map_or(0.0, |l| l.elapsed.as_secs_f64()));
    let dag_s = json_non_neg_f64(r.stats.dag_time.as_secs_f64());
    let check_s = json_non_neg_f64(r.stats.check_time.as_secs_f64());
    let ideal_speedup = json_non_neg_f64(r.stats.ideal_weighted_speedup);
    let modules_loaded = r.load_summary.map_or(1, |l| l.modules);
    let policy_str = policy_name(r.policy);
    let modules_field = if r.modules.is_empty() {
        String::new()
    } else {
        let items: Vec<String> = r.modules.iter().map(|m| json_escape(m)).collect();
        format!(", \"modules\": [{}]", items.join(", "))
    };
    let (outcome_str, err_field) = match r.outcome {
        KernelOutcome::Accepted => ("accepted", String::new()),
        KernelOutcome::Rejected(e) => (
            "rejected",
            format!(", \"error\": {}", json_escape(&e.to_string())),
        ),
        KernelOutcome::Declined(reason) => {
            ("declined", format!(", \"error\": {}", json_escape(reason)))
        }
    };
    format!(
        "{{\"kernel\": \"fast-lean-kernel\", \"runs\": [{{\"module\": {}, \"constants\": {}, \"wall_s\": {:.6}, \"peak_rss_mib\": {:.3}, \"ok\": {}, \"outcome\": {}, \"policy\": {}, \"threads\": {}, \"modules_loaded\": {}, \"load_s\": {:.6}, \"dag_s\": {:.6}, \"check_s\": {:.6}, \"safe_checked\": {}, \"inductive_blocks\": {}, \"unsafe_skipped\": {}, \"trust_axioms\": {}, \"dag_nodes\": {}, \"dag_edges\": {}, \"ideal_weighted_speedup\": {:.3}, \"cache_hits\": {}, \"cache_misses\": {}{}{}}}]}}",
        json_escape(r.label),
        r.stats.total_decls,
        wall_s,
        rss_mib,
        ok,
        json_escape(outcome_str),
        json_escape(policy_str),
        r.threads,
        modules_loaded,
        load_s,
        dag_s,
        check_s,
        r.stats.safe_checked,
        r.stats.inductive_blocks,
        r.stats.unsafe_skipped,
        r.stats.trust_axioms,
        r.stats.dag_nodes,
        r.stats.dag_edges,
        ideal_speedup,
        r.stats.cache_stats.hits,
        r.stats.cache_stats.misses,
        modules_field,
        err_field,
    )
}

fn print_json_stdout(r: &RunReport<'_>) {
    println!("{}", format_json_report(r));
}

fn finish_run(cli: &CliArgs, report: &RunReport<'_>) -> ! {
    if cli.stats {
        print_stats_stderr(report);
    }
    if cli.json {
        print_json_stdout(report);
    }
    exit_for_outcome(report.outcome);
}

fn main() {
    let cli = match parse_args() {
        Ok(c) => c,
        Err(msg) => {
            eprintln!("error: {msg}");
            eprintln!("Run with --help for usage.");
            process::exit(2);
        }
    };

    if cli.help {
        print_usage();
        process::exit(0);
    }

    if !cli.olean_modules.is_empty() {
        let req_threads = cli.threads.unwrap_or(0);
        let eff_threads = effective_thread_count(req_threads);
        let policy = cli.policy.unwrap_or(CheckPolicy::OleanLibrary);
        let search = build_search_path(&cli.lean_paths);
        let label = cli.olean_modules.join(",");
        let wall_start = Instant::now();

        let load_res: Result<(fast_lean_kernel::arena::intern::GlobalArena, ModuleClosureSummary), _> =
            if cli.public_only {
                load_module_closure_parallel(
                    &search,
                    &cli.olean_modules,
                    LoadOptions::default(),
                    req_threads,
                )
            } else {
                load_module_closure_with_private(
                    &search,
                    &cli.olean_modules,
                    LoadOptions::default(),
                    req_threads,
                )
                .map(|(arena, priv_summary)| (arena, priv_summary.base))
            };

        match load_res {
            Ok((mut arena, load_summary)) => {
                if let Err(err) = topo_sort_olean_arena(&mut arena) {
                    let outcome = KernelOutcome::Rejected(err);
                    let stats = CheckStats::default();
                    let report = RunReport {
                        label: &label,
                        modules: &cli.olean_modules,
                        threads: eff_threads,
                        policy,
                        load_summary: Some(&load_summary),
                        stats: &stats,
                        total_wall: wall_start.elapsed(),
                        rss_mib: peak_rss_mib(),
                        outcome: &outcome,
                    };
                    finish_run(&cli, &report);
                }
                let config = CheckConfig {
                    num_threads: req_threads,
                    policy,
                    ..CheckConfig::default()
                };
                let (outcome, stats) = check_arena_with_config(&arena, config);
                let report = RunReport {
                    label: &label,
                    modules: &cli.olean_modules,
                    threads: eff_threads,
                    policy,
                    load_summary: Some(&load_summary),
                    stats: &stats,
                    total_wall: wall_start.elapsed(),
                    rss_mib: peak_rss_mib(),
                    outcome: &outcome,
                };
                finish_run(&cli, &report);
            }
            Err(err) => {
                let outcome = KernelOutcome::Rejected(err);
                let stats = CheckStats::default();
                let report = RunReport {
                    label: &label,
                    modules: &cli.olean_modules,
                    threads: eff_threads,
                    policy,
                    load_summary: None,
                    stats: &stats,
                    total_wall: wall_start.elapsed(),
                    rss_mib: peak_rss_mib(),
                    outcome: &outcome,
                };
                finish_run(&cli, &report);
            }
        }
    }

    // NDJSON / Arena mode (100% backward-compatible with positional arg, $IN, and stdin).
    let req_threads = cli.threads.unwrap_or(1);
    let eff_threads = effective_thread_count(req_threads);
    let policy = cli.policy.unwrap_or(CheckPolicy::StrictArena);
    let config = CheckConfig {
        num_threads: req_threads,
        policy,
        ..CheckConfig::default()
    };

    let wall_start = Instant::now();
    let (label, outcome, stats) = if let Some(path) = cli.input_file.as_deref() {
        let (outcome, stats) = check_file_with_config(path, config);
        (path.to_string(), outcome, stats)
    } else if let Ok(in_path) = env::var("IN") {
        let (outcome, stats) = check_file_with_config(&in_path, config);
        (in_path, outcome, stats)
    } else {
        let mut buf = Vec::new();
        if let Err(e) = io::stdin().read_to_end(&mut buf) {
            eprintln!("I/O error reading stdin: {e}");
            process::abort();
        }
        let (outcome, stats) = check_ndjson_bytes_with_config(&buf, config);
        ("<stdin>".to_string(), outcome, stats)
    };
    let report = RunReport {
        label: &label,
        modules: &[],
        threads: eff_threads,
        policy,
        load_summary: None,
        stats: &stats,
        total_wall: wall_start.elapsed(),
        rss_mib: peak_rss_mib(),
        outcome: &outcome,
    };

    finish_run(&cli, &report);
}

fn exit_for_outcome(outcome: &KernelOutcome) -> ! {
    match outcome {
        KernelOutcome::Accepted => process::exit(0),
        KernelOutcome::Rejected(err) => {
            eprintln!("REJECTED: {err}");
            process::exit(1);
        }
        KernelOutcome::Declined(reason) => {
            eprintln!("DECLINED: {reason}");
            process::exit(2);
        }
    }
}

#[cfg(test)]
mod tests {
    use super::*;
    use fast_lean_kernel::types::KernelError;

    #[test]
    fn push_split_paths_handles_colon_semicolon_and_empty_segments() {
        let mut roots = Vec::new();
        #[cfg(not(windows))]
        push_split_paths(&mut roots, std::ffi::OsStr::new("dir1:dir2::dir3"));
        push_split_paths(&mut roots, std::ffi::OsStr::new("dir4;dir5;"));
        push_split_paths(&mut roots, std::ffi::OsStr::new(""));
        #[cfg(not(windows))]
        assert_eq!(
            roots,
            vec![
                PathBuf::from("dir1"),
                PathBuf::from("dir2"),
                PathBuf::from("dir3"),
                PathBuf::from("dir4"),
                PathBuf::from("dir5"),
            ]
        );
        #[cfg(windows)]
        assert_eq!(roots, vec![PathBuf::from("dir4"), PathBuf::from("dir5")]);
    }

    #[test]
    fn format_json_report_includes_policy_modules_and_safe_floats() {
        let mods = vec!["Init.Prelude".to_string(), "Init.Core".to_string()];
        let stats = CheckStats {
            total_decls: 12,
            ideal_weighted_speedup: f64::NAN,
            ..CheckStats::default()
        };
        let outcome = KernelOutcome::Accepted;
        let report = RunReport {
            label: "Init.Prelude,Init.Core",
            modules: &mods,
            threads: 4,
            policy: CheckPolicy::OleanLibrary,
            load_summary: None,
            stats: &stats,
            total_wall: Duration::from_millis(25),
            rss_mib: f64::NEG_INFINITY,
            outcome: &outcome,
        };
        let json = format_json_report(&report);
        assert!(json.contains("\"kernel\": \"fast-lean-kernel\""));
        assert!(json.contains("\"module\": \"Init.Prelude,Init.Core\""));
        assert!(json.contains("\"policy\": \"olean_library\""));
        assert!(json.contains("\"modules\": [\"Init.Prelude\", \"Init.Core\"]"));
        assert!(json.contains("\"peak_rss_mib\": 0.000"));
        assert!(json.contains("\"ideal_weighted_speedup\": 0.000"));
        assert!(json.contains("\"ok\": true"));

        let err_outcome = KernelOutcome::Rejected(KernelError::new("TEST", "bad"));
        let err_report = RunReport {
            label: "Missing",
            modules: &["Missing".to_string()],
            threads: 1,
            policy: CheckPolicy::StrictArena,
            load_summary: None,
            stats: &stats,
            total_wall: Duration::ZERO,
            rss_mib: -1.0,
            outcome: &err_outcome,
        };
        let err_json = format_json_report(&err_report);
        assert!(err_json.contains("\"policy\": \"strict_arena\""));
        assert!(err_json.contains("\"modules\": [\"Missing\"]"));
        assert!(err_json.contains("\"ok\": false"));
        assert!(err_json.contains("\"peak_rss_mib\": 0.000"));
    }
}
