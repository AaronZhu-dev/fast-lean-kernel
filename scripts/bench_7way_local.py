#!/usr/bin/env python3
"""Multi-checker head-to-head race driver on local hardware (Python 3.10+ stdlib)."""
import argparse, json, math, shlex, subprocess, sys, time
from pathlib import Path
from tempfile import TemporaryDirectory

RC_STATUS = {0: "ACCEPT", 1: "REJECT", 2: "DECLINE"}


def parse_checkers(raw_specs: list[str], parser: argparse.ArgumentParser):
    if not raw_specs:
        parser.error("at least one --checker NAME=CMD is required")
    checkers, seen = [], set()
    for spec in raw_specs:
        name, sep, cmd = spec.partition("=")
        name, cmd = name.strip(), cmd.strip()
        if not sep or not name:
            parser.error(f"invalid --checker {spec!r}: expected NAME=CMD")
        if name in seen:
            parser.error(f"duplicate checker name: {name!r}")
        if "{input}" not in cmd:
            parser.error(f"checker {name!r} command must include {{input}}")
        try:
            tokens = shlex.split(cmd)
        except ValueError as exc:
            parser.error(f"invalid command for {name!r}: {exc}")
        if not tokens or not any("{input}" in tok for tok in tokens):
            parser.error(f"checker {name!r} command must parse cleanly with {{input}}")
        seen.add(name)
        checkers.append((name, cmd, tokens))
    return checkers


def parse_cases(raw_cases: str | None, parser: argparse.ArgumentParser) -> list[Path]:
    if not raw_cases:
        parser.error("--cases is required")
    parts = [part.strip() for part in raw_cases.split(",")]
    if not parts or any(not part for part in parts):
        parser.error("--cases must be a non-empty comma-separated list of files")
    cases = []
    for part in parts:
        resolved = Path(part).resolve()
        if not resolved.is_file():
            parser.error(f"case file does not exist: {part}")
        cases.append(resolved)
    return cases


def run_one(tokens: list[str], case_path: Path, timeout: float) -> dict:
    argv = [tok.replace("{input}", str(case_path)) for tok in tokens]
    t0 = time.perf_counter()
    try:
        proc = subprocess.run(argv, shell=False, capture_output=True, text=True, errors="replace", timeout=timeout)
        elapsed, rc = time.perf_counter() - t0, proc.returncode
        status = RC_STATUS.get(rc, "ERROR")
    except subprocess.TimeoutExpired:
        elapsed, rc, status = time.perf_counter() - t0, None, "TIMEOUT"
    except OSError:
        elapsed, rc, status = time.perf_counter() - t0, None, "ERROR"
    return {"rc": rc, "status": status, "elapsed_s": round(elapsed, 6)}


def build_report(checkers, cases: list[Path], timeout: float) -> dict:
    matrix_map = {str(c): {} for c in cases}
    raw_totals = {}
    for name, _cmd, tokens in checkers:
        total = 0.0
        for case_path in cases:
            res = run_one(tokens, case_path, timeout)
            matrix_map[str(case_path)][name] = res
            total += res["elapsed_s"]
        raw_totals[name] = total

    divergences = []
    for case_path in cases:
        ckey = str(case_path)
        statuses = {name: matrix_map[ckey][name]["status"] for name, _, _ in checkers}
        if {"ACCEPT", "REJECT"}.issubset(statuses.values()):
            divergences.append({"case": ckey, "statuses": statuses})

    div_cases = {d["case"] for d in divergences}
    base_total = raw_totals[checkers[0][0]]
    summary = []
    for name, cmd, _ in checkers:
        passed = sum(1 for c in cases if matrix_map[str(c)][name]["rc"] in (0, 1))
        total_s = raw_totals[name]
        speedup = (base_total / total_s) if total_s > 0 and math.isfinite(base_total / total_s) else None
        divs = sum(1 for c in div_cases if matrix_map[c][name]["status"] in ("ACCEPT", "REJECT"))
        summary.append({
            "name": name, "cmd": cmd, "passed": passed, "total_cases": len(cases),
            "total_s": round(total_s, 6),
            "speedup_vs_first": round(speedup, 4) if speedup is not None else None,
            "divergences": divs,
        })
    matrix = [{"case": str(c), "results": matrix_map[str(c)]} for c in cases]
    return {"ok": len(divergences) == 0, "checkers": summary, "divergences": divergences, "matrix": matrix}


def format_markdown(report: dict) -> str:
    lines = ["| Checker | Cases | Total (s) | Speedup vs Base | Divergences |", "| --- | ---: | ---: | ---: | ---: |"]
    for row in report["checkers"]:
        sp = f"{row['speedup_vs_first']:.2f}x" if row["speedup_vs_first"] is not None else "-"
        lines.append(f"| {row['name']} | {row['passed']}/{row['total_cases']} | {row['total_s']:.4f} | {sp} | {row['divergences']} |")
    names = [c["name"] for c in report["checkers"]]
    lines += ["", "| Case | " + " | ".join(names) + " |", "| --- | " + " | ".join(["---"] * len(names)) + " |"]
    for entry in report["matrix"]:
        cells = []
        for r in (entry["results"][n] for n in names):
            tag = f"ERROR({r['rc']})" if r["status"] == "ERROR" and r["rc"] is not None else r["status"]
            cells.append(f"{tag} ({r['elapsed_s']:.4f}s)")
        lines.append(f"| {Path(entry['case']).name} | " + " | ".join(cells) + " |")
    return "\n".join(lines)


def self_test() -> None:
    script = Path(__file__).resolve()
    with TemporaryDirectory() as tmp:
        root = Path(tmp).resolve()
        c1, c2 = root / "case1.ndjson", root / "case2.ndjson"
        c1.write_text("{}\n", encoding="utf-8")
        c2.write_text("{}\n", encoding="utf-8")
        m_ok, m_var = root / "ok.py", root / "var.py"
        m_ok.write_text("import sys; sys.exit(0)\n", encoding="utf-8")
        m_var.write_text(
            "import sys, time\nif '--sleep' in sys.argv: time.sleep(0.5)\n"
            "sys.exit(1 if 'case2' in sys.argv[-1] else 0)\n",
            encoding="utf-8",
        )
        cases_arg = f"{c1},{c2}"
        py_q, ok_q, var_q = shlex.quote(sys.executable), shlex.quote(str(m_ok)), shlex.quote(str(m_var))
        run_cli = lambda extra: subprocess.run([sys.executable, str(script), *extra], capture_output=True, text=True)

        r1 = run_cli(["--checker", f"a={py_q} {ok_q} {{input}}", "--checker", f"b={py_q} {ok_q} {{input}}",
                      "--cases", cases_arg, "--strict", "--json"])
        d1 = json.loads(r1.stdout)
        assert r1.returncode == 0 and d1["ok"] and d1["checkers"][0]["passed"] == 2

        r1_md = run_cli(["--checker", f"a={py_q} {ok_q} {{input}}", "--cases", cases_arg])
        assert r1_md.returncode == 0 and "Checker | Cases | Total (s) | Speedup vs Base | Divergences" in r1_md.stdout

        r2 = run_cli(["--checker", f"a={py_q} {ok_q} {{input}}", "--checker", f"b={py_q} {var_q} {{input}}",
                      "--cases", cases_arg, "--strict", "--json"])
        d2 = json.loads(r2.stdout)
        assert r2.returncode == 1 and not d2["ok"] and len(d2["divergences"]) == 1

        r3 = run_cli(["--checker", f"a={py_q} {ok_q} {{input}}", "--checker", f"s={py_q} {var_q} --sleep {{input}}",
                      "--cases", str(c1), "--timeout", "0.1", "--json"])
        d3 = json.loads(r3.stdout)
        assert r3.returncode == 0 and d3["matrix"][0]["results"]["s"]["status"] == "TIMEOUT"
        assert d3["matrix"][0]["results"]["s"]["rc"] is None

        for bad in (
            ["--cases", cases_arg], ["--checker", "badcmd", "--cases", cases_arg],
            ["--checker", "a=echo hi", "--cases", cases_arg],
            ["--checker", f"a={py_q} {ok_q} {{input}}", "--checker", f"a={py_q} {ok_q} {{input}}", "--cases", cases_arg],
            ["--checker", f"a={py_q} {ok_q} {{input}}", "--cases", str(root / "missing.ndjson")],
            ["--checker", f"a={py_q} {ok_q} {{input}}", "--cases", cases_arg, "--timeout", "0"],
            ["--checker", f"a={py_q} {ok_q} {{input}}", "--cases", cases_arg, "--timeout", "nan"],
        ):
            assert run_cli(bad).returncode == 2, f"expected exit 2 for {bad}"
    print("Self-test passed")


def main() -> int:
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--checker", action="append", default=[], metavar="NAME=CMD", help="checker cmd with {input}")
    parser.add_argument("--cases", default=None, help="comma-separated list of existing case files")
    parser.add_argument("--timeout", type=float, default=30.0, help="per-case timeout in seconds (> 0)")
    parser.add_argument("--json", action="store_true", help="emit JSON report")
    parser.add_argument("--strict", action="store_true", help="exit 1 if any ACCEPT/REJECT divergence occurs")
    parser.add_argument("--self-test", action="store_true", help="run built-in self-tests")
    args = parser.parse_args()
    if args.self_test:
        self_test()
        return 0
    if not math.isfinite(args.timeout) or args.timeout <= 0:
        parser.error("--timeout must be finite and > 0")
    checkers, cases = parse_checkers(args.checker, parser), parse_cases(args.cases, parser)
    report = build_report(checkers, cases, args.timeout)
    print(json.dumps(report, indent=2, ensure_ascii=False, allow_nan=False) if args.json else format_markdown(report))
    return 1 if args.strict and not report["ok"] else 0


if __name__ == "__main__":
    if hasattr(sys.stdout, "reconfigure"):
        sys.stdout.reconfigure(encoding="utf-8")
    sys.exit(main())
