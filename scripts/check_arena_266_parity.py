#!/usr/bin/env python3
"""Verify Arena 266 corpus parity and strict-arena exit-code contract (0/1/2)."""

import argparse, json, math, shutil, subprocess, sys, time
from concurrent.futures import ThreadPoolExecutor, as_completed
from pathlib import Path
from tempfile import TemporaryDirectory

DECLINE_TOKENS = ("trustCompiler", "ofReduce")
OUTCOMES = {
    "bad": {1: "PASS", 0: "UNSOUND_FALSE_ACCEPT", 2: "DECLINED"},
    "good": {0: "PASS", 1: "FALSE_REJECT", 2: "DECLINED"},
    "declined": {2: "DECLINED", 0: "UNSOUND_FALSE_ACCEPT", 1: "DECLINED_MISMATCH"},
}


def _md_cell(val: object) -> str:
    return str(val).replace("\r\n", " ").replace("\n", " ").replace("\r", " ").replace("|", "\\|")


def _classify(path: Path, root: Path) -> str:
    parts = set(path.relative_to(root).parts[:-1])
    if "bad" in parts or root.name == "bad":
        return "bad"
    if "good" in parts or root.name == "good":
        return "good"
    if "declined" in parts or root.name == "declined" or any(t in path.name for t in DECLINE_TOKENS):
        return "declined"
    return "extra"


def discover_cases(assets: Path | None, extra_dirs: list[Path]) -> list[tuple[str, Path, str]]:
    cases, seen = [], set()

    def add(cat: str, path: Path, base: Path) -> None:
        resolved = path.resolve()
        if resolved.is_file() and resolved not in seen:
            seen.add(resolved); cases.append((cat, resolved, path.relative_to(base).as_posix()))

    if assets is not None:
        a = assets.resolve()
        for cat in ("bad", "good", "declined"):
            if (a / cat).is_dir():
                for p in sorted((a / cat).rglob("*.ndjson")): add(cat, p, a)
        if (arena_tests := a / "lean-kernel-arena" / "tests").is_dir():
            for p in sorted(arena_tests.rglob("*.ndjson")): add(_classify(p, arena_tests), p, a)
    for ed in (d.resolve() for d in extra_dirs):
        for p in sorted(ed.rglob("*.ndjson")): add(_classify(p, ed), p, ed)
    return cases


def run_one(bin_path: Path, cat: str, file_path: Path, rel: str, timeout: float, threads: int | None) -> dict[str, object]:
    cmd = [str(bin_path), "--strict-arena", *(["-j", str(threads)] if threads is not None else []), str(file_path)]
    t0 = time.monotonic()
    try:
        proc = subprocess.run(cmd, shell=False, stdout=subprocess.DEVNULL, stderr=subprocess.PIPE, timeout=timeout)
    except subprocess.TimeoutExpired:
        return {"category": cat, "path": rel, "status": "TIMEOUT", "exit_code": -1,
                "seconds": round(time.monotonic() - t0, 3), "detail": f"timeout after {timeout:g}s"}
    dt, rc = round(time.monotonic() - t0, 3), proc.returncode
    lines = proc.stderr.decode("utf-8", errors="replace").strip().splitlines()
    detail = lines[-1].strip() if lines else ""
    status = (OUTCOMES[cat].get(rc, f"CRASH({rc})") if cat in OUTCOMES
              else ("PASS" if rc in (0, 1) else ("DECLINED" if rc == 2 else f"CRASH({rc})")))
    return {"category": cat, "path": rel, "status": status, "exit_code": rc, "seconds": dt, "detail": detail}


def run_parity(bin_path: Path, cases: list[tuple[str, Path, str]], threads: int | None, jobs: int, timeout: float) -> dict[str, object]:
    t0 = time.monotonic()
    with ThreadPoolExecutor(max_workers=jobs) as pool:
        rows = [f.result() for f in as_completed(
            pool.submit(run_one, bin_path, cat, fp, rel, timeout, threads) for cat, fp, rel in cases)]
    rows.sort(key=lambda r: (str(r["category"]), str(r["path"])))
    by_cat = {c: dict(total=0, pass_=0, declined=0, unsound=0, timeout=0, crash=0, fail=0)
              for c in ("bad", "good", "declined", "extra")}
    unsound, failures = [], []
    for r in rows:
        cat, st = str(r["category"]), str(r["status"])
        b = by_cat[cat]; b["total"] += 1
        if st == "PASS": b["pass_"] += 1
        elif st == "DECLINED":
            b["declined"] += 1
            if cat in ("bad", "good"): failures.append(r)
        elif st == "UNSOUND_FALSE_ACCEPT":
            b["unsound"] += 1; unsound.append(str(r["path"])); failures.append(r)
        elif st == "TIMEOUT":
            b["timeout"] += 1; failures.append(r)
        else:
            b["crash" if st.startswith("CRASH(") else "fail"] += 1; failures.append(r)
    timeouts = sum(v["timeout"] for v in by_cat.values())
    crashes = sum(v["crash"] for v in by_cat.values())
    unsound_n = sum(v["unsound"] for v in by_cat.values())
    ok = (bool(rows) and not unsound_n and not timeouts and not crashes
          and by_cat["bad"]["pass_"] == by_cat["bad"]["total"]
          and by_cat["good"]["pass_"] == by_cat["good"]["total"] and by_cat["declined"]["fail"] == 0)
    summary = {"total": len(rows), "bad_pass": by_cat["bad"]["pass_"], "bad_total": by_cat["bad"]["total"],
               "good_pass": by_cat["good"]["pass_"], "good_total": by_cat["good"]["total"],
               "unsound_false_accept": unsound_n, "declined": sum(v["declined"] for v in by_cat.values()),
               "timeouts": timeouts, "crashes": crashes, "wall_s": round(time.monotonic() - t0, 3), "ok": ok}
    return {"summary": summary, "by_category": by_cat, "unsound": unsound, "failures": failures, "results": rows}


def render_markdown(report: dict[str, object]) -> str:
    s = report["summary"]
    lines = [
        f"Arena 266 Parity: {'PASS' if s['ok'] else 'FAIL'} (total={s['total']}, bad={s['bad_pass']}/{s['bad_total']}, "
        f"good={s['good_pass']}/{s['good_total']}, declined={s['declined']}, unsound={s['unsound_false_accept']}, "
        f"timeouts={s['timeouts']}, crashes={s['crashes']}, wall_s={s['wall_s']:.3f})",
        "", "| Category | Total | Pass | Declined | Unsound | Timeout | Crash |", "|---|---:|---:|---:|---:|---:|---:|",
    ] + [f"| {c} | {b['total']} | {b['pass_']} | {b['declined']} | {b['unsound']} | {b['timeout']} | {b['crash']} |"
         for c, b in report["by_category"].items()]
    if report["failures"]:
        lines += ["", "| Category | Case | Status | Exit | Detail |", "|---|---|---|---:|---|"] + [
            f"| {r['category']} | {_md_cell(r['path'])} | {_md_cell(r['status'])} | {r['exit_code']} | {_md_cell(r['detail'])} |"
            for r in report["failures"][:20]]
    return "\n".join(lines)


def _check(cond: bool, msg: str) -> None:
    if not cond: raise RuntimeError(msg)


def self_test() -> None:
    self_path = str(Path(__file__).resolve())
    with TemporaryDirectory() as tmp:
        root = Path(tmp).resolve(); checker = root / "mock_checker.py"
        checker.resolve().write_text(
            f"#!{sys.executable}\nimport sys\nfrom pathlib import Path\na = sys.argv[1:]\n"
            "if '--strict-arena' not in a: sys.exit(5)\n"
            "if '-j' in a and a[a.index('-j') + 1] != '4': sys.exit(6)\n"
            "sys.exit(int(Path(a[-1]).resolve().read_text(encoding='utf-8').strip()))\n", encoding="utf-8")
        checker.chmod(0o755); assets = root / "assets"
        for rel, code in (("bad/a.ndjson", "1"), ("good/b.ndjson", "0"),
                          ("lean-kernel-arena/tests/bugs/c_trustCompiler.ndjson", "2"),
                          ("lean-kernel-arena/tests/other/d.ndjson", "1")):
            p = (assets / rel).resolve(); p.parent.mkdir(parents=True, exist_ok=True); p.write_text(code, encoding="utf-8")
        out_file = root / "report.json"
        run = lambda *xs: subprocess.run([sys.executable, self_path, *xs], shell=False, capture_output=True, text=True)
        r1 = run("--bin", str(checker), "--assets", str(assets), "--threads", "4", "--jobs", "2", "--strict", "--json", "-o", str(out_file))
        _check(r1.returncode == 0, f"expected 0, got {r1.returncode}: {r1.stderr}")
        d1 = json.loads(r1.stdout); s1 = d1["summary"]
        _check(d1 == json.loads(out_file.resolve().read_text(encoding="utf-8")), "out file mismatch")
        _check(s1["ok"] and s1["total"] == 4 and s1["bad_pass"] == 1 and s1["good_pass"] == 1 and s1["declined"] == 1, f"{s1}")
        rmd = run("--bin", str(checker), "--assets", str(assets), "--threads", "4")
        _check(rmd.returncode == 0 and "| Category | Total |" in rmd.stdout, "markdown failed")
        (assets / "bad/unsound.ndjson").resolve().write_text("0", encoding="utf-8")
        ru = run("--bin", str(checker), "--assets", str(assets), "--threads", "4", "--json")
        _check(ru.returncode == 1 and json.loads(ru.stdout)["summary"]["unsound_false_accept"] == 1, "unsound must exit 1")
        empty_dir = root / "empty"; empty_dir.mkdir()
        for bad in ([], ["--bin", str(checker)], ["--bin", str(checker), "--assets", str(empty_dir)],
                    ["--bin", str(checker), "--assets", str(assets), "--threads", "0"]):
            _check(run(*bad).returncode == 2, f"expected 2 for {bad}")
    print("Self-test passed")


def main() -> int:
    ap = argparse.ArgumentParser(description=__doc__)
    ap.add_argument("--bin", help="path to fast-lean-kernel executable")
    ap.add_argument("--assets", type=Path, help="Arena assets directory (bad/, good/, lean-kernel-arena/tests/)")
    ap.add_argument("--extra-dir", action="append", type=Path, default=[], help="additional directory of .ndjson cases")
    ap.add_argument("--threads", type=int, help="pass -j N to checker")
    ap.add_argument("--jobs", type=int, default=4, help="concurrent worker threads (default: 4)")
    ap.add_argument("--timeout", type=float, default=60.0, help="per-case timeout in seconds (default: 60.0)")
    ap.add_argument("-o", "--out", type=Path, help="write JSON report to FILE")
    for flag, desc in (("--json", "emit JSON report"), ("--strict", "exit 1 if summary.ok is false"),
                       ("--self-test", "run built-in self-test")):
        ap.add_argument(flag, action="store_true", help=desc)
    args = ap.parse_args()
    if args.self_test: self_test(); return 0
    if not args.bin or (args.assets is None and not args.extra_dir):
        ap.error("--bin and --assets (or --extra-dir) are required unless --self-test is set")
    resolved_bin = shutil.which(args.bin)
    if resolved_bin is None or not Path(resolved_bin).resolve().is_file():
        ap.error(f"--bin must be an executable file: {args.bin}")
    if (args.threads is not None and args.threads <= 0) or args.jobs <= 0 or not math.isfinite(args.timeout) or args.timeout <= 0:
        ap.error("--threads, --jobs, and --timeout must be positive")
    if (args.assets is not None and not args.assets.resolve().is_dir()) or any(not d.resolve().is_dir() for d in args.extra_dir):
        ap.error("--assets and --extra-dir must be existing directories")
    if args.out is not None and (".." in args.out.parts or args.out.is_dir()):
        ap.error("-o/--out must be a valid file path without '..'")
    cases = discover_cases(args.assets, args.extra_dir)
    if not cases: print("error: no .ndjson cases found", file=sys.stderr); return 2
    report = run_parity(Path(resolved_bin).resolve(), cases, args.threads, args.jobs, args.timeout)
    json_text = json.dumps(report, ensure_ascii=False, indent=2)
    if args.out is not None:
        out_path = args.out.resolve(); out_path.parent.mkdir(parents=True, exist_ok=True)
        out_path.write_text(json_text + "\n", encoding="utf-8")
    print(json_text if args.json else render_markdown(report))
    return 1 if report["summary"]["unsound_false_accept"] > 0 or (args.strict and not report["summary"]["ok"]) else 0


if __name__ == "__main__":
    if hasattr(sys.stdout, "reconfigure"): sys.stdout.reconfigure(encoding="utf-8")
    sys.exit(main())
