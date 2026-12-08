#!/usr/bin/env python3
"""Drive `BIN --olean MOD --lean-path DIR --threads N --json` over several thread counts and aggregate the repeats.

Usage: python3 scripts/bench_multi_threads.py --bin BIN --module MOD --lean-path DIR [--threads 1,2,4,8]
       [--repeat K] [--timeout SEC] [--public-only] [--strict-arena] [-o OUT.json] [--strict] | --self-test
Thread counts run in ascending order, K rounds each (subprocess, shell=False). A round that times out, prints no
valid JSON, exits non-zero with ok=true, or has malformed fields fails as bad output; valid JSON with ok=false is
recorded as a failed tier (ok=false, wall_s=null, preserving error/outcome). Per thread count: ok = every round ok;
wall_s / check_s / load_s = median of valid rounds when ok else null; peak_rss_mib = max parsed (0.0 without one);
constants = first parsed (0 without one). Exit: 0 = done, 1 = --strict failure, 2 = bad arguments/paths.
"""
import argparse, contextlib, io, json, math, os, shutil, statistics, subprocess, sys, tempfile, time
from pathlib import Path

STUB_ENV = "BENCH_MULTI_THREADS_STUB"      # only used by --self-test to tell the mock checker what to do
STUB = '''import json, os, sys, time
cfg, args = json.loads(os.environ["BENCH_MULTI_THREADS_STUB"]), sys.argv[1:]
threads = args[args.index("--threads") + 1]
with open(cfg["log"], "a+", encoding="utf-8") as fh:
    fh.write(" ".join(args) + "\\n"); fh.seek(0)
    round_no = sum(1 for line in fh if f"--threads {threads} " in line) - 1
if threads in cfg.get("raw", {}):
    print(json.dumps(cfg["raw"][threads])); sys.exit(cfg.get("exit", {}).get(threads, 1))
mode = cfg["modes"].get(threads, ["ok"])[round_no % len(cfg["modes"].get(threads, ["ok"]))]
if mode == "timeout": time.sleep(cfg["sleep"])
elif mode == "crash": sys.exit(3)
elif mode == "badjson": print("not json"); sys.exit(0)
wall = cfg["wall"][threads][round_no % len(cfg["wall"][threads])]
run = {"module": args[1], "constants": 1000 + int(threads), "wall_s": wall, "check_s": wall / 2, "load_s": 0.01,
       "peak_rss_mib": 100.0 + round_no, "ok": True, **({"wall_s": "fast"} if mode == "badfield" else {})}
print(json.dumps({"kernel": "stub-kernel", "runs": [run, run] if mode == "two" else [run]}))
sys.exit(cfg.get("exit", {}).get(threads, 0))
'''

def number(value, what, positive=False):
    """Finite non-negative number (positive when asked) or ValueError; booleans are not numbers."""
    if type(value) not in (int, float) or not math.isfinite(value) or value < 0 or (positive and value == 0):
        raise ValueError(f"{what} must be a finite {'positive' if positive else 'non-negative'} number")
    return float(value)

def parse_threads(text):
    """'1,2,4' -> [1, 2, 4]; ValueError unless the list is non-empty, positive, integer and free of duplicates."""
    try:
        counts = [int(part) for part in text.split(",")]
    except ValueError:
        raise ValueError("--threads must be a comma-separated list of positive integers") from None
    if not counts or min(counts) < 1 or len(set(counts)) != len(counts):
        raise ValueError("--threads must be non-empty, positive and free of duplicates")
    return counts

def run_once(cmd, timeout):
    """Run the checker once -> (validated run dict | None, elapsed seconds, error | None); a bad round never raises."""
    start = time.perf_counter()
    try:
        done = subprocess.run(cmd, shell=False, capture_output=True, text=True, timeout=timeout)
    except subprocess.TimeoutExpired:
        return None, time.perf_counter() - start, f"timeout after {timeout}s"
    except (OSError, ValueError) as exc:
        return None, time.perf_counter() - start, f"cannot run the checker: {exc}"
    try:
        data = json.loads(done.stdout)
        run = data["runs"][0] if isinstance(data, dict) and isinstance(data.get("runs"), list) and len(data["runs"]) == 1 else None
        ok = run["ok"]
        if not isinstance(ok, bool) or (done.returncode != 0 and ok):
            raise ValueError(f"checker exited with {done.returncode}" if done.returncode else "ok must be a boolean")
        opt = lambda k, pos=False: number(run[k], k, pos) if ok or run.get(k) is not None else None
        consts = 0 if not ok and run.get("constants") is None else run.get("constants")
        if type(consts) is not int or consts < 0:
            raise ValueError("constants must be a non-negative integer")
        fields = {"constants": consts, "wall_s": opt("wall_s", True), "check_s": opt("check_s"),
                  "load_s": opt("load_s"), "peak_rss_mib": opt("peak_rss_mib") or 0.0}
    except (ValueError, TypeError, KeyError, IndexError) as exc:
        return None, time.perf_counter() - start, f"bad output: {exc}"
    kernel = data.get("kernel")
    info = {k: run[k].strip() for k in ("outcome", "error") if isinstance(run.get(k), str) and run[k].strip()}
    msg = None if ok else (f"{info['outcome']}: {info['error']}" if len(info) == 2 else next(iter(info.values()),
                           f"checker exited with {done.returncode} (ok=false)" if done.returncode else "checker reported ok=false"))
    return {**fields, "ok": ok, "kernel": kernel if isinstance(kernel, str) else "", **info}, time.perf_counter() - start, msg

def bench(bin_path, module, lean_path, threads, repeat, timeout, extra):
    """Run every thread count (ascending) `repeat` times and aggregate; returns the report dict."""
    runs, kernel = [], ""
    for count in sorted(threads):
        cmd = [bin_path, "--olean", module, "--lean-path", lean_path, "--threads", str(count), "--json", *extra]
        rounds = [run_once(cmd, timeout) for _ in range(repeat)]
        parsed = [payload for payload, _, _ in rounds if payload is not None]
        good = [payload for payload in parsed if payload["ok"]]
        tier_ok = len(good) == repeat
        median = lambda key: statistics.median(payload[key] for payload in good) if tier_ok else None
        kernel = kernel or next((payload["kernel"] for payload in parsed if payload["kernel"]), "")
        tier = {"module": module, "threads": count,
                "constants": (good[0] if good else parsed[0])["constants"] if parsed else 0,
                "wall_s": median("wall_s"), "check_s": median("check_s"), "load_s": median("load_s"),
                "peak_rss_mib": max([p["peak_rss_mib"] for p in parsed if p["peak_rss_mib"] > 0], default=0.0), "ok": tier_ok,
                "samples_wall_s": [p["wall_s"] if p is not None and p["wall_s"] is not None else round(e, 6) for p, e, _ in rounds],
                "errors": [error for _, _, error in rounds if error]}
        if not tier_ok:
            tier.update({k: v for k in ("outcome", "error") if (v := next((p.get(k) for p in parsed if p.get(k)), None)) is not None})
        runs.append(tier)
    return {"kernel": kernel or Path(bin_path).name, "module": module, "repeats": repeat, "runs": runs}

def self_test():
    """Mock checker (a Python stub run with sys.executable): median of 3 repeats, failed JSON / crash / timeout, bad args."""
    def run(*argv):
        with contextlib.redirect_stdout(io.StringIO()), contextlib.redirect_stderr(io.StringIO()):
            try:
                return main(argv)
            except SystemExit as exc:
                return exc.code

    with tempfile.TemporaryDirectory() as temp:
        root = Path(temp)
        stub, launcher = root / "stub.py", root / ("stub.cmd" if os.name == "nt" else "stub.sh")
        stub.write_text(STUB, encoding="utf-8")
        launcher.write_text(f'@"{sys.executable}" "{stub}" %*\n' if os.name == "nt" else f'#!/bin/sh\nexec "{sys.executable}" "{stub}" "$@"\n', encoding="utf-8")
        if os.name != "nt": launcher.chmod(0o755)
        (root / "lean").mkdir()
        log, counts = root / "calls.log", (1, 2, 4, 8, 16, 32)
        wall = {str(t): [0.3, 0.1, 0.2] if t == 1 else [0.2, 0.2, 0.3] for t in counts}
        modes = {"4": ["badjson"], "8": ["crash"], "16": ["two"], "32": ["badfield"]}
        os.environ[STUB_ENV] = json.dumps({"log": str(log), "sleep": 2, "modes": modes, "wall": wall})
        try:
            out, good = root / "report.json", ("--bin", str(launcher), "--module", "Init.Prelude", "--lean-path", str(root / "lean"))
            base = (*good, "--threads", "32,1,8,2,4,16", "--repeat", "3", "--timeout", "30", "--public-only", "--strict-arena")
            assert run(*base, "--strict", "-o", str(out)) == 1
            report = json.loads(out.read_text(encoding="utf-8"))
            one, two = report["runs"][0], report["runs"][1]
            assert [r["threads"] for r in report["runs"]] == list(counts) and (report["kernel"], report["module"], report["repeats"]) == ("stub-kernel", "Init.Prelude", 3)
            assert (one["wall_s"], one["check_s"], one["load_s"], one["peak_rss_mib"], one["constants"], one["ok"]) == (0.2, 0.1, 0.01, 102.0, 1001, True)
            assert one["samples_wall_s"] == [0.3, 0.1, 0.2] and one["errors"] == [] and (two["wall_s"], two["constants"], two["ok"]) == (0.2, 1002, True)
            assert all(not r["ok"] and r["wall_s"] is None and r["constants"] == 0 and r["peak_rss_mib"] == 0.0 and len(r["errors"]) == 3 for r in report["runs"][2:])
            calls = log.read_text(encoding="utf-8").splitlines()
            assert len(calls) == 18 and all(c.startswith("--olean Init.Prelude --lean-path ") and c.endswith("--json --public-only --strict-arena") for c in calls)
            assert [c.split("--threads ")[1].split()[0] for c in calls] == [str(t) for t in counts for _ in range(3)]
            slow = root / "timeout.json"                 # every round times out: captured, never raised
            os.environ[STUB_ENV] = json.dumps({"log": str(log), "sleep": 2, "modes": {"1": ["timeout"]}, "wall": {"1": [0.1]}})
            assert run(*good, "--threads", "1", "--repeat", "2", "--timeout", "0.5", "--strict", "-o", str(slow)) == 1
            timed = json.loads(slow.read_text(encoding="utf-8"))["runs"][0]
            assert not timed["ok"] and timed["wall_s"] is None and timed["constants"] == 0 and len(timed["errors"]) == 2
            assert all("timeout" in error for error in timed["errors"]) and timed["samples_wall_s"][0] > 0.4
            fail_out = root / "failed_json.json"         # non-zero exit with valid ok=false JSON (and exit 1 with ok=true rejected)
            raw = {"1": {"runs": [{"module": "Init.Core", "ok": False, "wall_s": 0.01, "peak_rss_mib": 10.0, "constants": 0}]},
                   "2": {"kernel": "stub-kernel", "runs": [{"module": "Init.Core", "ok": False, "wall_s": 0.02, "peak_rss_mib": 12.0, "constants": 5, "outcome": "declined", "error": "axiom"}]}}
            os.environ[STUB_ENV] = json.dumps({"log": str(log), "sleep": 2, "modes": {}, "wall": {"4": [0.1]}, "raw": raw, "exit": {"1": 1, "2": 2, "4": 1}})
            assert run(*good, "--threads", "1,2,4", "--strict", "-o", str(fail_out)) == 1
            f1, f2, f4 = json.loads(fail_out.read_text(encoding="utf-8"))["runs"]
            assert not f1["ok"] and f1["wall_s"] is None and f1["peak_rss_mib"] == 10.0 and f1["constants"] == 0 and f1["errors"] and all("bad output" not in e for e in f1["errors"])
            assert not f2["ok"] and f2["wall_s"] is None and f2["outcome"] == "declined" and f2["error"] == "axiom" and all("bad output" not in e and "axiom" in e for e in f2["errors"])
            assert not f4["ok"] and f4["wall_s"] is None and any("bad output" in e for e in f4["errors"])
            for argv in ((), good[:2], good[:4], (*good[:4], str(root / "absent")), (*good, "--threads", ""), (*good, "--threads", "1,1"),
                         (*good, "--threads", "1,0"), (*good, "--threads", "1,x"), (*good, "--repeat", "0"), (*good, "--repeat", "-2"),
                         (*good, "--timeout", "0"), (*good, "--timeout", "nan"), (*good, "--timeout", "inf"), (*good, "-o", str(root / ".." / "x.json")),
                         ("--bin", str(root / "absent"), *good[2:]), ("--bin", str(launcher), "--module", " ", "--lean-path", str(root / "lean"))):
                assert run(*argv) == 2, argv
            assert len(log.read_text(encoding="utf-8").splitlines()) == 23          # rejected arguments run nothing
            os.environ[STUB_ENV] = json.dumps({"log": str(log), "sleep": 2, "modes": {}, "wall": {"1": [0.1], "2": [0.1]}})
            assert run(*good, "--threads", "1,2") == 0 and run(*good, "--threads", "1,2", "--strict") == 0
        finally:
            os.environ.pop(STUB_ENV, None)
    print("self-test passed")

def main(argv=None):
    parser = argparse.ArgumentParser(description=__doc__.splitlines()[0])
    parser.add_argument("--bin", help="checker executable, e.g. target/release/fast-lean-kernel")
    parser.add_argument("--module", help="module to verify, e.g. Init.Prelude")
    parser.add_argument("--lean-path", help="directory holding the .olean files")
    parser.add_argument("--threads", default="1,2,4,8", help="comma-separated thread counts (default 1,2,4,8)")
    parser.add_argument("--repeat", type=int, default=1, help="rounds per thread count (default 1)")
    parser.add_argument("--timeout", type=float, default=300.0, help="seconds allowed per round (default 300)")
    parser.add_argument("-o", "--out", type=Path, help="write the JSON report here instead of stdout")
    for flag, desc in (("--public-only", "forward --public-only to the checker"), ("--strict-arena", "forward --strict-arena to the checker"),
                       ("--strict", "exit 1 unless every thread count is ok"), ("--self-test", "run built-in regression checks")):
        parser.add_argument(flag, action="store_true", help=desc)
    args = parser.parse_args(argv)
    if args.self_test: self_test(); return 0
    try: threads = parse_threads(args.threads)
    except ValueError as exc: parser.error(str(exc))
    if not args.bin or not args.module or not args.module.strip() or args.lean_path is None:
        parser.error("--bin, --module and --lean-path are required")
    if not Path(args.lean_path).is_dir() or shutil.which(args.bin) is None:      # which() also checks the exec bit on POSIX
        parser.error("--lean-path must be an existing directory and --bin an executable")
    if args.repeat < 1 or not math.isfinite(args.timeout) or args.timeout <= 0:
        parser.error("--repeat must be >= 1 and --timeout a finite positive number")
    if args.out is not None and (".." in args.out.parts or args.out.is_dir() or not args.out.parent.is_dir()):
        parser.error("-o must be a file path without '..' whose parent directory exists")
    extra = [flag for flag in ("--public-only", "--strict-arena") if getattr(args, flag[2:].replace("-", "_"))]
    report = bench(args.bin, args.module.strip(), args.lean_path, threads, args.repeat, args.timeout, extra)
    text = json.dumps(report, indent=2)
    if args.out is not None:
        try:
            args.out.resolve().write_text(text + "\n", encoding="utf-8")
        except OSError as exc:
            parser.error(str(exc))
        print(f"bench_multi_threads: {len(report['runs'])} thread count(s), {sum(run['ok'] for run in report['runs'])} ok -> {args.out}", file=sys.stderr)
    else:
        print(text)
    return 1 if args.strict and not all(run["ok"] for run in report["runs"]) else 0

if __name__ == "__main__":
    sys.exit(main())
