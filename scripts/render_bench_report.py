#!/usr/bin/env python3
"""Render the JSON written by `run_arena_bench.py --out-json` as a GitHub Markdown
scoreboard: per-kernel pass / false-accept / crash counts, wall time, and speedup
against an official-kernel baseline.

Usage:
  python3 scripts/render_bench_report.py                                      # ./bench_results.json
  python3 scripts/render_bench_report.py ours.json other.json                 # compare runs
  python3 scripts/render_bench_report.py --official leck=official.json ours.json
  python3 scripts/render_bench_report.py --json ours.json
  python3 scripts/render_bench_report.py --self-test

Each RESULT is `[NAME=]JSON` (the name defaults to the file stem); `--official` takes
the same form (name defaults to `official`) and is both the baseline row and the
speedup denominator: official wall / run wall, shown only when both runs cover the
same number of tests (a `--quick` run is not comparable with a full one).

Exit status: 0 = rendered, 1 = a listed run has false accepts or crashes (same rule as
run_arena_bench.py), 2 = an input file is missing or malformed.
"""
import argparse, json, math, subprocess, sys
from pathlib import Path
from tempfile import TemporaryDirectory

DEFAULT_RESULT = "bench_results.json"
FAILING = ("[P0 UNSOUND]", "[CRASH]")  # verdicts that make the exit status 1

def md(text) -> str:
    """Escape text for a Markdown table cell or code span (pipes, backticks, newlines)."""
    return str(text).replace("|", "\\|").replace("`", "'").replace("\n", " ")

def row(cells: list) -> str:
    """Join cells into one GitHub Markdown table row."""
    return "| " + " | ".join(str(c) for c in cells) + " |"

def split_arg(arg: str, default: str) -> tuple:
    """Split a `NAME=JSON` argument into (name, path); a bare path keeps `default` as its name."""
    name, sep, path = arg.partition("=")
    if not sep or (not Path(path).is_file() and Path(arg).is_file()):
        return default, arg  # also a path that merely contains `=`
    return name or default, path

def fold(statuses: dict) -> dict:
    """Fold one category's `status -> count` map; every `CRASH(rc)` collapses into `CRASH`."""
    out = {}
    for status, n in statuses.items():
        key = "CRASH" if status.startswith("CRASH") else status
        out[key] = out.get(key, 0) + int(n)
    return out

def load_run(arg: str, default: str) -> dict:
    """Read one bench result JSON; `bad` / `good` hold its folded `status -> count` maps."""
    name, path = split_arg(arg, default)
    try:
        data = json.loads(Path(path).resolve().read_text(encoding="utf-8-sig"))
        unsound, s = data["unsound"], data["summary"]
        if not isinstance(unsound, list):
            raise TypeError("unsound must be a list")
        wall = float(s["total_wall_s"])
        if not math.isfinite(wall) or wall < 0:
            raise ValueError("total_wall_s must be finite and non-negative")
        return {"name": name, "path": path, "unsound": [str(p) for p in unsound],
                "wall": wall, "tests": int(s["total_tests"]),
                "bad": fold(s["bad"]), "good": fold(s["good"])}
    except (OSError, ValueError, KeyError, TypeError, AttributeError) as e:
        reason = f"missing key {e}" if isinstance(e, KeyError) else e
        print(f"error: cannot read bench result `{arg}`: {reason}", file=sys.stderr)
        sys.exit(2)

def ratio(counts: dict) -> str:
    """`passed/total` of one category, e.g. `98/98`."""
    return f"{counts.get('PASS', 0)}/{sum(counts.values())}"

def crash(run: dict) -> int:
    """Number of tests that crashed or timed out, in both categories."""
    return sum(c.get("CRASH", 0) + c.get("TIMEOUT", 0) for c in (run["bad"], run["good"]))

def verdict(run: dict) -> str:
    """Verdict of one run; false accepts come first, as in run_arena_bench.py's alerts."""
    if run["bad"].get("UNSOUND_FALSE_ACCEPT", 0):
        return "[P0 UNSOUND]"
    if crash(run):
        return "[CRASH]"
    if run["tests"] and all(c.get("PASS", 0) == sum(c.values()) for c in (run["bad"], run["good"])):
        return "[OK]"
    return "[NOT PASS]"

def speedup(run: dict, base: dict) -> str:
    """Baseline wall / run wall, or `-` when the two cover different test counts."""
    if run["tests"] != base["tests"] or run["wall"] <= 0:
        return "-"
    return f"{base['wall'] / run['wall']:.2f}x"

def render(runs: list, base) -> str:
    """Render the runs (baseline first) as a GitHub Markdown scoreboard."""
    headers = ["Kernel", "bad PASS", "bad false-accept", "good PASS", "good false-reject", "Declined",
               "Crash/Timeout", "Tests", "Wall (s)"]
    if base is not None:
        headers.append(f"Speedup vs {md(base['name'])}")
    headers.append("Verdict")
    out = ["## Arena Scoreboard", "", row(headers), row(["---"] + ["---:"] * (len(headers) - 2) + ["---"])]
    for r in runs:
        false_accept = r["bad"].get("UNSOUND_FALSE_ACCEPT", 0)
        cells = [md(r["name"]), ratio(r["bad"]), f"**{false_accept}**" if false_accept else "0", ratio(r["good"]),
                 r["good"].get("FALSE_REJECT", 0),
                 r["bad"].get("DECLINED", 0) + r["good"].get("DECLINED", 0), crash(r), r["tests"], f"{r['wall']:.3f}"]
        if base is not None:
            cells.append(speedup(r, base))
        out.append(row(cells + [verdict(r)]))
    out += ["", "### Sources", ""] + [f"- {md(r['name'])}: `{md(r['path'])}`" for r in runs]
    if any(r["unsound"] for r in runs):
        out += ["", "## False accepts (P0 soundness red line)", ""]
        out += [f"- {md(r['name'])}: `{md(p)}`" for r in runs for p in r["unsound"]]
    if base is not None:
        skipped = [r for r in runs if r["tests"] != base["tests"]]
        if skipped:
            out += ["", f"Speedup is `-` for runs covering a different number of tests than the baseline "
                        f"({base['tests']}): " + ", ".join(f"{md(r['name'])} ({r['tests']})" for r in skipped)]
    return "\n".join(out)

def report_json(runs: list, base) -> dict:
    """Build machine-readable scoreboard summary with unsound_total and ok."""
    rows = [{"kernel": r["name"], "path": r["path"], "bad_pass": ratio(r["bad"]),
             "bad_false_accept": r["bad"].get("UNSOUND_FALSE_ACCEPT", 0), "good_pass": ratio(r["good"]),
             "good_false_reject": r["good"].get("FALSE_REJECT", 0),
             "declined": r["bad"].get("DECLINED", 0) + r["good"].get("DECLINED", 0),
             "crash_timeout": crash(r), "tests": r["tests"], "wall_s": round(r["wall"], 3),
             "speedup": speedup(r, base) if base is not None else None,
             "verdict": verdict(r), "unsound": r["unsound"], "is_official": r is base} for r in runs]
    unsound_total = sum(max(r["bad"].get("UNSOUND_FALSE_ACCEPT", 0), len(r["unsound"])) for r in runs)
    return {"rows": rows, "unsound_total": unsound_total, "ok": unsound_total == 0}

def _write_case(root: Path, name: str, bad: dict, good: dict, wall: float, tests: int, unsound: list) -> str:
    path = root / name
    path.write_text(json.dumps({"summary": {"bad": bad, "good": good, "total_wall_s": wall,
                                            "total_tests": tests}, "unsound": unsound}), encoding="utf-8")
    return str(path)

def self_test() -> None:
    """Verify speedup, mismatched counts, CRASH(*) folding, [P0 UNSOUND], --json, and exit 2."""
    with TemporaryDirectory() as tmp:
        root = Path(tmp)
        off = _write_case(root, "official.json", {"PASS": 2}, {"PASS": 2}, 10.0, 4, [])
        ours = _write_case(root, "ours.json", {"PASS": 2}, {"PASS": 2}, 5.0, 4, [])
        quick = _write_case(root, "quick.json", {"PASS": 1}, {"PASS": 1}, 1.0, 2, [])
        crashed = _write_case(root, "crash.json", {"PASS": 1, "CRASH(139)": 2, "CRASH(-11)": 1},
                              {"PASS": 1, "TIMEOUT": 1}, 2.0, 6, [])
        unsound = _write_case(root, "unsound.json", {"PASS": 1, "UNSOUND_FALSE_ACCEPT": 1},
                              {"PASS": 2}, 3.0, 4, ["bad/u.lean"])
        bad_json = root / "broken.json"
        bad_json.write_text("{broken", encoding="utf-8")
        def run_cli(*a):
            return subprocess.run([sys.executable, __file__, *a], shell=False, capture_output=True, text=True, encoding="utf-8")
        p1 = run_cli("--official", f"off={off}", f"ours={ours}", f"quick={quick}")
        assert p1.returncode == 0 and "2.00x" in p1.stdout and "| - |" in p1.stdout
        p2 = run_cli("--official", f"off={off}", f"ours={ours}", f"quick={quick}", "--json")
        j2 = json.loads(p2.stdout)
        assert p2.returncode == 0 and j2["ok"] is True and j2["unsound_total"] == 0
        assert [r["speedup"] for r in j2["rows"]] == ["1.00x", "2.00x", "-"]
        p3 = run_cli(crashed)
        assert p3.returncode == 1 and "[CRASH]" in p3.stdout and "| 4 |" in p3.stdout
        p4 = run_cli(unsound)
        assert p4.returncode == 1 and "[P0 UNSOUND]" in p4.stdout and "bad/u.lean" in p4.stdout
        p5 = run_cli("--json", unsound)
        j5 = json.loads(p5.stdout)
        assert p5.returncode == 1 and j5["ok"] is False and j5["unsound_total"] == 1
        assert run_cli(str(root / "missing.json")).returncode == 2
        assert run_cli(str(bad_json)).returncode == 2
    print("self-test passed")

def main():
    ap = argparse.ArgumentParser(
        description="Render run_arena_bench.py --out-json results as a GitHub Markdown scoreboard "
                    "with the speedup against an official-kernel baseline.")
    ap.add_argument("result", nargs="*", default=[DEFAULT_RESULT], metavar="[NAME=]JSON",
                    help="bench result JSON, e.g. from run_arena_bench.py --out-json (default: bench_results.json)")
    ap.add_argument("--official", metavar="[NAME=]JSON",
                    help="baseline result of the official kernel: adds its row and a speedup column")
    ap.add_argument("--json", action="store_true", help="emit machine-readable JSON")
    ap.add_argument("--self-test", action="store_true", help="run built-in self-tests")
    args = ap.parse_args()
    if args.self_test:
        self_test()
        return
    base = load_run(args.official, "official") if args.official else None
    runs = ([base] if base else []) + [load_run(a, Path(a).stem) for a in args.result]
    print(json.dumps(report_json(runs, base), indent=2, ensure_ascii=False, allow_nan=False) if args.json else render(runs, base))
    if any(verdict(r) in FAILING for r in runs):
        sys.exit(1)

if __name__ == "__main__":
    if hasattr(sys.stdout, "reconfigure"):
        sys.stdout.reconfigure(encoding="utf-8")
    main()
