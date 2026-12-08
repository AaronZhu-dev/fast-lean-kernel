use fast_lean_kernel::arena::intern::GlobalArena;
use fast_lean_kernel::kernel::decl::{
    check_arena_with_config, check_file_with_config, check_ndjson_bytes_with_config,
    topo_sort_olean_arena, CheckConfig, CheckStats,
};
use fast_lean_kernel::kernel::CheckPolicy;
use fast_lean_kernel::parse::kproof::load_kproof_file;
use fast_lean_kernel::parse::ndjson::parse_ndjson;
use fast_lean_kernel::parse::olean_fast::load_module_closure_parallel;
use fast_lean_kernel::parse::olean_loader::{LoadOptions, ModuleClosureSummary, OleanSearchPath};
use fast_lean_kernel::parse::olean_private::load_module_closure_with_private;
use fast_lean_kernel::types::{Decl, KernelError, KernelOutcome};
use std::collections::HashSet;
use std::env;
use std::fs::File;
use std::io::{self, BufReader, Read};
use std::path::{Path, PathBuf};
use std::process;
use std::time::{Duration, Instant};

struct CliArgs {
    input_file: Option<String>,
    olean_modules: Vec<String>,
    kproof_files: Vec<String>,
    lean_paths: Vec<String>,
    allowed_axioms: Option<Vec<String>>,
    threads: Option<usize>,
    policy: Option<CheckPolicy>,
    public_only: bool,
    stats: bool,
    json: bool,
    help: bool,
}

#[derive(Copy, Clone, Eq, PartialEq, Debug)]
enum RunMode {
    Ndjson,
    Olean,
    KProof,
    OleanAndKProof,
}

impl RunMode {
    fn as_str(self) -> &'static str {
        match self {
            RunMode::Ndjson => "ndjson",
            RunMode::Olean => "olean",
            RunMode::KProof => "kproof",
            RunMode::OleanAndKProof => "olean+kproof",
        }
    }
}

fn print_usage() {
    println!(
        "Usage: fast-lean-kernel [OPTIONS] [FILE.ndjson]\n\
         \n\
         Modes:\n\
         \x20 [FILE.ndjson]            Verify a Lean4Lean NDJSON export (or $IN env var, or stdin)\n\
         \x20 --olean <Module>         Verify Lean 4 .olean module closure (repeatable)\n\
         \x20 --kproof <File>          Verify Goldbach \"KPRF\\x01\" binary proof bundle (repeatable; combinable with --olean)\n\
         \n\
         Options:\n\
         \x20 -j, --threads <N>        Worker threads (0 = all cores; default 1 for NDJSON, 0 for --olean/--kproof)\n\
         \x20 --lean-path <Dir>        Search path for .olean lookup (repeatable, ':'/';'-separated; fallback: LEAN_PATH, LEAN_INIT_LIB)\n\
         \x20 --public-only            Load public .olean only (skip .olean.private proof bodies)\n\
         \x20 --strict-arena           Enforce strict Arena policy (reject unsafe/partial, decline trustCompiler)\n\
         \x20 --allow-unsafe           Use OleanLibrary policy (skip unsafe, typecheck partial & trust axioms)\n\
         \x20 --allowed-axioms <List>  Comma-separated axiom whitelist (repeatable; empty string forbids all axioms)\n\
         \x20 --stats                  Print verification statistics to stderr\n\
         \x20 --json                   Print benchmark JSON summary to stdout\n\
         \x20 -h, --help               Show this help message"
    );
}

fn parse_threads_value(val: &str) -> Result<usize, String> {
    val.parse::<usize>()
        .map_err(|_| format!("invalid thread count: {val:?}"))
}

fn push_allowed_axioms(slot: &mut Option<Vec<String>>, raw: &str) {
    let list = slot.get_or_insert_with(Vec::new);
    for part in raw.split(',') {
        let trimmed = part.trim();
        if !trimmed.is_empty() && !list.iter().any(|existing| existing == trimmed) {
            list.push(trimmed.to_string());
        }
    }
}

fn parse_args() -> Result<CliArgs, String> {
    parse_args_from(env::args().skip(1))
}

fn parse_args_from<I: Iterator<Item = String>>(mut it: I) -> Result<CliArgs, String> {
    let mut cli = CliArgs {
        input_file: None,
        olean_modules: Vec::new(),
        kproof_files: Vec::new(),
        lean_paths: Vec::new(),
        allowed_axioms: None,
        threads: None,
        policy: None,
        public_only: false,
        stats: false,
        json: false,
        help: false,
    };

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
            "--kproof" => {
                let val = it
                    .next()
                    .ok_or_else(|| "--kproof requires a file path".to_string())?;
                cli.kproof_files.push(val);
            }
            "--lean-path" => {
                let val = it
                    .next()
                    .ok_or_else(|| "--lean-path requires a directory path".to_string())?;
                cli.lean_paths.push(val);
            }
            "--allowed-axioms" => {
                let val = it.next().ok_or_else(|| {
                    "--allowed-axioms requires a comma-separated axiom list".to_string()
                })?;
                push_allowed_axioms(&mut cli.allowed_axioms, &val);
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
            s if s.starts_with("--kproof=") => {
                cli.kproof_files.push(s["--kproof=".len()..].to_string());
            }
            s if s.starts_with("--lean-path=") => {
                cli.lean_paths.push(s["--lean-path=".len()..].to_string());
            }
            s if s.starts_with("--allowed-axioms=") => {
                push_allowed_axioms(&mut cli.allowed_axioms, &s["--allowed-axioms=".len()..]);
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
    if !cli.kproof_files.is_empty() && cli.input_file.is_some() {
        return Err("cannot combine --kproof with a positional NDJSON file".to_string());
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

fn json_str_array(items: &[String]) -> String {
    let escaped: Vec<String> = items.iter().map(|s| json_escape(s)).collect();
    format!("[{}]", escaped.join(", "))
}

fn append_json_str_array_field(out: &mut String, key: &str, items: &[String]) {
    out.push_str(", \"");
    out.push_str(key);
    out.push_str("\": ");
    out.push_str(&json_str_array(items));
}

struct RunReport<'a> {
    mode: RunMode,
    label: &'a str,
    modules: &'a [String],
    kproof_files: &'a [String],
    kproof_modules: &'a [String],
    kproof_parse_ms: f64,
    threads: usize,
    policy: CheckPolicy,
    load_summary: Option<&'a ModuleClosureSummary>,
    stats: &'a CheckStats,
    total_wall: Duration,
    rss_mib: f64,
    outcome: &'a KernelOutcome,
    allowed_axioms: Option<&'a [String]>,
    disallowed_axioms: Option<&'a [String]>,
}

fn policy_name(policy: CheckPolicy) -> &'static str {
    match policy {
        CheckPolicy::OleanLibrary => "olean_library",
        CheckPolicy::StrictArena => "strict_arena",
    }
}

fn outcome_exit_code(outcome: &KernelOutcome) -> i32 {
    match outcome {
        KernelOutcome::Accepted => 0,
        KernelOutcome::Rejected(_) => 1,
        KernelOutcome::Declined(_) => 2,
    }
}

fn print_stats_stderr(r: &RunReport<'_>) {
    let status = match r.outcome {
        KernelOutcome::Accepted => "ACCEPTED",
        KernelOutcome::Rejected(_) => "REJECTED",
        KernelOutcome::Declined(_) => "DECLINED",
    };
    eprintln!(
        "[fast-lean-kernel] {} | mode={} status={status} policy={:?} threads={} wall={:.3}s rss={:.1}MiB",
        r.label,
        r.mode.as_str(),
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
    if !r.kproof_files.is_empty() {
        eprintln!(
            "  kproof: files={} modules=[{}] parse_ms={:.3}",
            r.kproof_files.len(),
            r.kproof_modules.join(","),
            json_non_neg_f64(r.kproof_parse_ms),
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
    if let Some(allowed) = r.allowed_axioms {
        eprintln!(
            "  axioms: allowed=[{}] disallowed=[{}]",
            allowed.join(","),
            r.disallowed_axioms.unwrap_or(&[]).join(","),
        );
    }
}

fn format_json_report(r: &RunReport<'_>) -> String {
    let ok = matches!(r.outcome, KernelOutcome::Accepted);
    let exit_code = outcome_exit_code(r.outcome);
    let wall_s = json_non_neg_f64(r.total_wall.as_secs_f64()).max(1e-9);
    let elapsed_ms = json_non_neg_f64(r.total_wall.as_secs_f64() * 1000.0);
    let rss_mib = json_non_neg_f64(r.rss_mib);
    let kproof_parse_ms = json_non_neg_f64(r.kproof_parse_ms);
    let load_s = json_non_neg_f64(
        r.load_summary.map_or(0.0, |l| l.elapsed.as_secs_f64()) + kproof_parse_ms / 1000.0,
    );
    let dag_s = json_non_neg_f64(r.stats.dag_time.as_secs_f64());
    let check_s = json_non_neg_f64(r.stats.check_time.as_secs_f64());
    let ideal_speedup = json_non_neg_f64(r.stats.ideal_weighted_speedup);
    let modules_loaded = if r.kproof_files.is_empty() {
        r.load_summary.map_or(1, |l| l.modules)
    } else {
        r.load_summary.map_or(0, |l| l.modules) + r.kproof_modules.len()
    };
    let policy_str = policy_name(r.policy);
    let mut extra_fields = String::new();
    if !r.modules.is_empty() {
        append_json_str_array_field(&mut extra_fields, "modules", r.modules);
    }
    if !r.kproof_files.is_empty() {
        append_json_str_array_field(&mut extra_fields, "kproof_files", r.kproof_files);
        append_json_str_array_field(&mut extra_fields, "kproof_modules", r.kproof_modules);
        extra_fields.push_str(&format!(", \"kproof_parse_ms\": {kproof_parse_ms:.3}"));
    }
    if let Some(allowed) = r.allowed_axioms {
        append_json_str_array_field(&mut extra_fields, "allowed_axioms", allowed);
        append_json_str_array_field(
            &mut extra_fields,
            "disallowed_axioms",
            r.disallowed_axioms.unwrap_or(&[]),
        );
    }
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
        "{{\"kernel\": \"fast-lean-kernel\", \"runs\": [{{\"module\": {}, \"mode\": {}, \"constants\": {}, \"decls\": {}, \"wall_s\": {:.6}, \"elapsed_ms\": {:.3}, \"peak_rss_mib\": {:.3}, \"ok\": {}, \"outcome\": {}, \"exit_code\": {}, \"policy\": {}, \"threads\": {}, \"modules_loaded\": {}, \"load_s\": {:.6}, \"dag_s\": {:.6}, \"check_s\": {:.6}, \"safe_checked\": {}, \"inductive_blocks\": {}, \"unsafe_skipped\": {}, \"trust_axioms\": {}, \"dag_nodes\": {}, \"dag_edges\": {}, \"ideal_weighted_speedup\": {:.3}, \"cache_hits\": {}, \"cache_misses\": {}{}{}}}]}}",
        json_escape(r.label),
        json_escape(r.mode.as_str()),
        r.stats.total_decls,
        r.stats.total_decls,
        wall_s,
        elapsed_ms,
        rss_mib,
        ok,
        json_escape(outcome_str),
        exit_code,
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
        extra_fields,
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

fn collect_disallowed_axioms(arena: &GlobalArena, allowed: &[String]) -> Vec<String> {
    let allowed_set: HashSet<&str> = allowed.iter().map(String::as_str).collect();
    let mut disallowed = Vec::new();
    let mut seen = HashSet::new();
    for decl in &arena.decls {
        if let Decl::Axiom { name, .. } = decl {
            let formatted = arena.format_name(*name);
            if !allowed_set.contains(formatted.as_str()) && seen.insert(formatted.clone()) {
                disallowed.push(formatted);
            }
        }
    }
    disallowed.sort();
    disallowed
}

fn disallowed_axioms_error(disallowed: &[String]) -> KernelOutcome {
    KernelOutcome::Rejected(KernelError::new(
        "DISALLOWED_AXIOM",
        format!("disallowed axiom(s): {}", disallowed.join(", ")),
    ))
}

fn audit_allowed_axioms(
    arena: &GlobalArena,
    allowed: Option<&[String]>,
    outcome: &mut KernelOutcome,
) -> Option<Vec<String>> {
    let allowed_list = allowed?;
    let disallowed = collect_disallowed_axioms(arena, allowed_list);
    if !disallowed.is_empty() && matches!(outcome, KernelOutcome::Accepted) {
        *outcome = disallowed_axioms_error(&disallowed);
    }
    Some(disallowed)
}

fn build_run_label(
    mode: RunMode,
    olean_modules: &[String],
    kproof_files: &[String],
    kproof_modules: &[String],
) -> String {
    match mode {
        RunMode::Olean => olean_modules.join(","),
        RunMode::KProof => {
            if kproof_modules.len() == kproof_files.len() && !kproof_modules.is_empty() {
                kproof_modules.join(",")
            } else {
                kproof_files.join(",")
            }
        }
        RunMode::OleanAndKProof => {
            let mut parts = olean_modules.to_vec();
            if kproof_modules.len() == kproof_files.len() && !kproof_modules.is_empty() {
                parts.extend(kproof_modules.iter().cloned());
            } else {
                parts.extend(kproof_files.iter().cloned());
            }
            parts.join(",")
        }
        RunMode::Ndjson => String::new(),
    }
}

fn fail_loaded_arena(
    arena: &GlobalArena,
    allowed: Option<&[String]>,
    err: KernelError,
) -> (KernelOutcome, CheckStats, Option<Vec<String>>) {
    let stats = CheckStats {
        total_decls: arena.num_decls(),
        ..CheckStats::default()
    };
    let disallowed = allowed.map(|list| collect_disallowed_axioms(arena, list));
    (KernelOutcome::Rejected(err), stats, disallowed)
}

fn run_module_or_kproof_mode(cli: &CliArgs) -> ! {
    let mode = match (cli.olean_modules.is_empty(), cli.kproof_files.is_empty()) {
        (false, true) => RunMode::Olean,
        (true, false) => RunMode::KProof,
        (false, false) => RunMode::OleanAndKProof,
        (true, true) => unreachable!("NDJSON mode handled separately"),
    };
    let req_threads = cli.threads.unwrap_or(0);
    let eff_threads = effective_thread_count(req_threads);
    let policy = cli.policy.unwrap_or(if cli.olean_modules.is_empty() {
        CheckPolicy::StrictArena
    } else {
        CheckPolicy::OleanLibrary
    });
    let wall_start = Instant::now();

    let mut arena = GlobalArena::new();
    let mut load_summary: Option<ModuleClosureSummary> = None;
    let mut kproof_modules = Vec::with_capacity(cli.kproof_files.len());
    let mut kproof_parse_ms = 0.0f64;

    let (outcome, stats, disallowed_axioms) = (|| {
        if !cli.olean_modules.is_empty() {
            let search = build_search_path(&cli.lean_paths);
            let load_res: Result<(GlobalArena, ModuleClosureSummary), KernelError> =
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
                    .map(|(loaded, priv_summary)| (loaded, priv_summary.base))
                };
            match load_res {
                Ok((loaded, summary)) => {
                    arena = loaded;
                    load_summary = Some(summary);
                }
                Err(err) => {
                    let disallowed = cli.allowed_axioms.as_ref().map(|_| Vec::new());
                    return (
                        KernelOutcome::Rejected(err),
                        CheckStats::default(),
                        disallowed,
                    );
                }
            }
        }

        for path in &cli.kproof_files {
            match load_kproof_file(Path::new(path), &mut arena) {
                Ok(kp_stats) => {
                    kproof_modules.push(kp_stats.header.module_name);
                    kproof_parse_ms += kp_stats.parse_ms;
                }
                Err(err) => {
                    return fail_loaded_arena(&arena, cli.allowed_axioms.as_deref(), err);
                }
            }
        }

        if let Err(err) = topo_sort_olean_arena(&mut arena) {
            return fail_loaded_arena(&arena, cli.allowed_axioms.as_deref(), err);
        }

        let config = CheckConfig {
            num_threads: req_threads,
            policy,
            ..CheckConfig::default()
        };
        let (mut outcome, stats) = check_arena_with_config(&arena, config);
        let disallowed = audit_allowed_axioms(&arena, cli.allowed_axioms.as_deref(), &mut outcome);
        (outcome, stats, disallowed)
    })();

    let label = build_run_label(mode, &cli.olean_modules, &cli.kproof_files, &kproof_modules);
    let report = RunReport {
        mode,
        label: &label,
        modules: &cli.olean_modules,
        kproof_files: &cli.kproof_files,
        kproof_modules: &kproof_modules,
        kproof_parse_ms,
        threads: eff_threads,
        policy,
        load_summary: load_summary.as_ref(),
        stats: &stats,
        total_wall: wall_start.elapsed(),
        rss_mib: peak_rss_mib(),
        outcome: &outcome,
        allowed_axioms: cli.allowed_axioms.as_deref(),
        disallowed_axioms: disallowed_axioms.as_deref(),
    };
    finish_run(cli, &report);
}

fn check_ndjson_bytes_for_audit(
    bytes: &[u8],
    config: CheckConfig,
    allowed: &[String],
) -> (KernelOutcome, CheckStats, Vec<String>) {
    if bytes
        .iter()
        .all(|&b| matches!(b, b' ' | b'\t' | b'\r' | b'\n'))
    {
        return (
            KernelOutcome::Rejected(KernelError::new("EMPTY_INPUT", "empty ndjson input")),
            CheckStats::default(),
            Vec::new(),
        );
    }
    match parse_ndjson(bytes) {
        Ok(arena) => {
            let (mut outcome, stats) = check_arena_with_config(&arena, config);
            let disallowed = collect_disallowed_axioms(&arena, allowed);
            if !disallowed.is_empty() && matches!(outcome, KernelOutcome::Accepted) {
                outcome = disallowed_axioms_error(&disallowed);
            }
            (outcome, stats, disallowed)
        }
        Err(e) if e.code == "UNIMPLEMENTED" => (
            KernelOutcome::Declined(e.detail),
            CheckStats::default(),
            Vec::new(),
        ),
        Err(e) => (
            KernelOutcome::Rejected(e),
            CheckStats::default(),
            Vec::new(),
        ),
    }
}

fn check_ndjson_file_for_audit(
    path: &str,
    config: CheckConfig,
    allowed: &[String],
) -> (KernelOutcome, CheckStats, Vec<String>) {
    let file = match File::open(path) {
        Ok(f) => f,
        Err(e) => {
            return (
                KernelOutcome::Declined(format!("cannot open {path}: {e}")),
                CheckStats::default(),
                Vec::new(),
            );
        }
    };
    let meta = match file.metadata() {
        Ok(m) => m,
        Err(e) => {
            return (
                KernelOutcome::Declined(format!("metadata error {path}: {e}")),
                CheckStats::default(),
                Vec::new(),
            );
        }
    };
    if meta.len() == 0 {
        return (
            KernelOutcome::Rejected(KernelError::new("EMPTY_INPUT", "empty file")),
            CheckStats::default(),
            Vec::new(),
        );
    }
    let mut bytes = Vec::with_capacity(usize::try_from(meta.len()).unwrap_or(0));
    if let Err(e) = BufReader::new(file).read_to_end(&mut bytes) {
        return (
            KernelOutcome::Declined(format!("read error {path}: {e}")),
            CheckStats::default(),
            Vec::new(),
        );
    }
    check_ndjson_bytes_for_audit(&bytes, config, allowed)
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

    if !cli.olean_modules.is_empty() || !cli.kproof_files.is_empty() {
        run_module_or_kproof_mode(&cli);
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
    let (label, outcome, stats, disallowed_axioms) = if let Some(path) = cli.input_file.as_deref() {
        if let Some(allowed) = cli.allowed_axioms.as_deref() {
            let (outcome, stats, disallowed) = check_ndjson_file_for_audit(path, config, allowed);
            (path.to_string(), outcome, stats, Some(disallowed))
        } else {
            let (outcome, stats) = check_file_with_config(path, config);
            (path.to_string(), outcome, stats, None)
        }
    } else if let Ok(in_path) = env::var("IN") {
        if let Some(allowed) = cli.allowed_axioms.as_deref() {
            let (outcome, stats, disallowed) =
                check_ndjson_file_for_audit(&in_path, config, allowed);
            (in_path, outcome, stats, Some(disallowed))
        } else {
            let (outcome, stats) = check_file_with_config(&in_path, config);
            (in_path, outcome, stats, None)
        }
    } else {
        let mut buf = Vec::new();
        if let Err(e) = io::stdin().read_to_end(&mut buf) {
            eprintln!("I/O error reading stdin: {e}");
            process::abort();
        }
        if let Some(allowed) = cli.allowed_axioms.as_deref() {
            let (outcome, stats, disallowed) = check_ndjson_bytes_for_audit(&buf, config, allowed);
            ("<stdin>".to_string(), outcome, stats, Some(disallowed))
        } else {
            let (outcome, stats) = check_ndjson_bytes_with_config(&buf, config);
            ("<stdin>".to_string(), outcome, stats, None)
        }
    };
    let report = RunReport {
        mode: RunMode::Ndjson,
        label: &label,
        modules: &[],
        kproof_files: &[],
        kproof_modules: &[],
        kproof_parse_ms: 0.0,
        threads: eff_threads,
        policy,
        load_summary: None,
        stats: &stats,
        total_wall: wall_start.elapsed(),
        rss_mib: peak_rss_mib(),
        outcome: &outcome,
        allowed_axioms: cli.allowed_axioms.as_deref(),
        disallowed_axioms: disallowed_axioms.as_deref(),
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
    fn parse_args_supports_kproof_allowed_axioms_and_conflicts() {
        let args = [
            "--olean",
            "Init.Core",
            "--kproof",
            "a.kproof",
            "--kproof=b.kproof",
            "--allowed-axioms",
            "propext, Classical.choice",
            "--allowed-axioms=Quot.sound,propext",
            "--json",
        ]
        .into_iter()
        .map(String::from);
        let parsed = parse_args_from(args).expect("valid args");
        assert_eq!(parsed.olean_modules, vec!["Init.Core"]);
        assert_eq!(parsed.kproof_files, vec!["a.kproof", "b.kproof"]);
        assert_eq!(
            parsed.allowed_axioms,
            Some(vec![
                "propext".to_string(),
                "Classical.choice".to_string(),
                "Quot.sound".to_string(),
            ])
        );
        assert!(parsed.json);

        let empty_allow = parse_args_from(
            ["--kproof", "a.kproof", "--allowed-axioms="]
                .into_iter()
                .map(String::from),
        )
        .expect("empty allowed axioms");
        assert_eq!(empty_allow.allowed_axioms, Some(Vec::new()));

        let conflict = parse_args_from(
            ["--kproof", "a.kproof", "file.ndjson"]
                .into_iter()
                .map(String::from),
        );
        assert!(conflict.is_err());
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
            mode: RunMode::Olean,
            label: "Init.Prelude,Init.Core",
            modules: &mods,
            kproof_files: &[],
            kproof_modules: &[],
            kproof_parse_ms: 0.0,
            threads: 4,
            policy: CheckPolicy::OleanLibrary,
            load_summary: None,
            stats: &stats,
            total_wall: Duration::from_millis(25),
            rss_mib: f64::NEG_INFINITY,
            outcome: &outcome,
            allowed_axioms: None,
            disallowed_axioms: None,
        };
        let json = format_json_report(&report);
        assert!(json.contains("\"kernel\": \"fast-lean-kernel\""));
        assert!(json.contains("\"mode\": \"olean\""));
        assert!(json.contains("\"module\": \"Init.Prelude,Init.Core\""));
        assert!(json.contains("\"policy\": \"olean_library\""));
        assert!(json.contains("\"modules\": [\"Init.Prelude\", \"Init.Core\"]"));
        assert!(json.contains("\"decls\": 12"));
        assert!(json.contains("\"exit_code\": 0"));
        assert!(json.contains("\"peak_rss_mib\": 0.000"));
        assert!(json.contains("\"ideal_weighted_speedup\": 0.000"));
        assert!(json.contains("\"ok\": true"));

        let err_outcome = KernelOutcome::Rejected(KernelError::new("TEST", "bad"));
        let kfiles = vec!["a\"b.kproof".to_string()];
        let kmods = vec!["Mod.A".to_string()];
        let allowed = vec!["propext".to_string()];
        let disallowed = vec!["sorryAx".to_string()];
        let err_report = RunReport {
            mode: RunMode::OleanAndKProof,
            label: "Missing,Mod.A",
            modules: &["Missing".to_string()],
            kproof_files: &kfiles,
            kproof_modules: &kmods,
            kproof_parse_ms: 1.25,
            threads: 1,
            policy: CheckPolicy::StrictArena,
            load_summary: None,
            stats: &stats,
            total_wall: Duration::ZERO,
            rss_mib: -1.0,
            outcome: &err_outcome,
            allowed_axioms: Some(&allowed),
            disallowed_axioms: Some(&disallowed),
        };
        let err_json = format_json_report(&err_report);
        assert!(err_json.contains("\"mode\": \"olean+kproof\""));
        assert!(err_json.contains("\"policy\": \"strict_arena\""));
        assert!(err_json.contains("\"modules\": [\"Missing\"]"));
        assert!(err_json.contains("\"kproof_files\": [\"a\\\"b.kproof\"]"));
        assert!(err_json.contains("\"kproof_modules\": [\"Mod.A\"]"));
        assert!(err_json.contains("\"kproof_parse_ms\": 1.250"));
        assert!(err_json.contains("\"allowed_axioms\": [\"propext\"]"));
        assert!(err_json.contains("\"disallowed_axioms\": [\"sorryAx\"]"));
        assert!(err_json.contains("\"exit_code\": 1"));
        assert!(err_json.contains("\"ok\": false"));
        assert!(err_json.contains("\"peak_rss_mib\": 0.000"));
    }
}
