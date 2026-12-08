#!/usr/bin/env python3
"""Summarize multiple export_flamegraph_summary --json files into a hotspot matrix."""
import argparse
import json
import math
from pathlib import Path
import subprocess
import sys
from tempfile import TemporaryDirectory


def _is_num(val):
    return isinstance(val, (int, float)) and not isinstance(val, bool) and math.isfinite(val)


def parse_input_spec(spec):
    if "=" in spec:
        label, path_str = spec.split("=", 1)
        if not label.strip() or not path_str.strip():
            raise ValueError(f"invalid LABEL=PATH input: {spec}")
        return label.strip(), Path(path_str)
    path = Path(spec)
    if not path.stem:
        raise ValueError(f"cannot derive label from input: {spec}")
    return path.stem, path


def load_case(path):
    resolved = path.resolve()
    if not resolved.is_file():
        raise ValueError(f"input file not found: {path}")
    data = json.loads(resolved.read_text(encoding="utf-8"))
    if not isinstance(data, dict) or not isinstance(data.get("top"), list):
        raise ValueError(f"invalid flamegraph summary schema: {path}")
    grouped = {}
    for row in data["top"]:
        if not isinstance(row, dict):
            raise ValueError(f"invalid top entry in {path}")
        dso, sym, pct = row.get("dso"), row.get("symbol"), row.get("self_pct")
        if not isinstance(dso, str) or not isinstance(sym, str) or not _is_num(pct) or pct < 0:
            raise ValueError(f"invalid hotspot fields in {path}")
        grouped.setdefault((dso, sym), []).append(float(pct))
    return {key: math.fsum(vals) for key, vals in grouped.items()}


def summarize_suite(specs, top_n, min_avg):
    cases, seen = [], set()
    for spec in specs:
        label, path = parse_input_spec(spec)
        if label in seen:
            raise ValueError(f"duplicate case label: {label}")
        seen.add(label)
        cases.append((label, load_case(path)))
    n_cases = len(cases)
    rows = []
    for key in sorted({key for _, case_map in cases for key in case_map}):
        vals = [case_map.get(key, 0.0) for _, case_map in cases]
        avg_raw = math.fsum(vals) / n_cases
        if avg_raw < min_avg:
            continue
        max_raw = max(vals)
        rows.append((
            -avg_raw, -max_raw, key[1], key[0],
            {
                "dso": key[0], "symbol": key[1],
                "avg_pct": round(avg_raw, 4), "max_pct": round(max_raw, 4),
                "present_in": sum(1 for _, case_map in cases if key in case_map),
                "per_case": {label: round(case_map.get(key, 0.0), 4) for label, case_map in cases},
            },
        ))
    rows.sort(key=lambda item: item[:4])
    return {"cases": [label for label, _ in cases], "case_count": n_cases,
            "top_n": top_n, "min_avg": min_avg, "top": [item[4] for item in rows[:top_n]]}


def cell(text, max_len=100):
    clean = str(text).replace("\r\n", " ").replace("\n", " ").replace("\r", " ")
    if len(clean) > max_len:
        clean = clean[: max_len - 1] + "…"
    return clean.replace("\\", "\\\\").replace("|", r"\|")


def render_markdown(report):
    labels = report["cases"]
    n_cases = report["case_count"]
    lines = [
        "## perf suite hotspot matrix",
        "",
        f"Cases ({n_cases}): {', '.join(cell(lbl, 40) for lbl in labels)} · "
        f"top={report['top_n']} · min_avg={report['min_avg']:.2f}% · shown={len(report['top'])}",
        "",
        "| # | DSO | Symbol | Avg % | Max % | Present | "
        + " | ".join(f"{cell(lbl, 40)} %" for lbl in labels)
        + " |",
        "|---:|---|---|---:|---:|---:|" + "---:|" * n_cases,
    ]
    for idx, row in enumerate(report["top"], 1):
        case_cells = " | ".join(f"{row['per_case'][lbl]:.2f}" for lbl in labels)
        lines.append(
            f"| {idx} | {cell(row['dso'], 40)} | {cell(row['symbol'], 100)} "
            f"| {row['avg_pct']:.2f} | {row['max_pct']:.2f} | {row['present_in']}/{n_cases} | {case_cells} |"
        )
    return "\n".join(lines)


def self_test():
    with TemporaryDirectory() as tmp:
        root = Path(tmp).resolve()
        p1, p2, p3, bad = [root / n for n in ("a.json", "b.json", "c.json", "bad.json")]
        long_sym = "sym|long_" + "x" * 120
        p1.resolve().write_text(json.dumps({"top": [
            {"dso": "app", "symbol": "hot", "self_pct": 10.0},
            {"dso": "app", "symbol": "hot", "self_pct": 5.0},
            {"dso": "app", "symbol": "shared", "self_pct": 6.0},
            {"dso": "app", "symbol": "only_a", "self_pct": 1.2},
            {"dso": "lib", "symbol": long_sym, "self_pct": 3.0},
        ]}), encoding="utf-8")
        p2.resolve().write_text(json.dumps({"top": [
            {"dso": "app", "symbol": "hot", "self_pct": 9.0},
            {"dso": "app", "symbol": "shared", "self_pct": 3.0},
        ]}), encoding="utf-8")
        p3.resolve().write_text(json.dumps({"top": [
            {"dso": "app", "symbol": "shared", "self_pct": 9.0},
            {"dso": "app", "symbol": "cold", "self_pct": 0.3},
        ]}), encoding="utf-8")
        bad.resolve().write_text("{broken", encoding="utf-8")

        def run(*args, expected=0):
            proc = subprocess.run([sys.executable, __file__, *map(str, args)],
                                  capture_output=True, text=True, errors="replace")
            assert proc.returncode == expected, (args, proc.returncode, proc.stderr)
            return proc.stdout

        specs = [str(p1), f"case_b={p2}", f"case_c={p3}"]
        res = json.loads(run(*specs, "--json"))
        assert res["cases"] == ["a", "case_b", "case_c"] and res["case_count"] == 3
        assert [r["symbol"] for r in res["top"]] == ["hot", "shared", long_sym]
        hot = res["top"][0]
        assert hot["avg_pct"] == 8.0 and hot["max_pct"] == 15.0 and hot["present_in"] == 2
        assert hot["per_case"] == {"a": 15.0, "case_b": 9.0, "case_c": 0.0}
        assert len(json.loads(run(*specs, "--top", "1", "--json"))["top"]) == 1
        assert [r["symbol"] for r in json.loads(run(*specs, "--min-avg", "0.2", "--json"))["top"]] == [
            "hot", "shared", long_sym, "only_a"
        ]
        out_file = root / "sub" / "matrix.json"
        assert run(*specs, "--json", "-o", str(out_file)) == ""
        assert json.loads(out_file.resolve().read_text(encoding="utf-8"))["top"] == res["top"]
        md = run(*specs)
        assert "sym\\|long_" in md and "…" in md and "| case_b % |" in md
        for invalid in ([], [str(root / "missing.json")], [str(bad)], [str(p1), f"a={p2}"],
                        [*specs, "--top", "0"], [*specs, "--min-avg", "-0.5"], [*specs, "--min-avg", "nan"]):
            run(*invalid, expected=2)
        baselines = sorted((Path(__file__).resolve().parent.parent / "bench_data" / "baselines").glob("m4_wave1_perf_*.json"))
        if baselines:
            real = json.loads(run(*map(str, baselines), "--top", "5", "--json"))
            assert real["case_count"] == len(baselines) and 1 <= len(real["top"]) <= 5
    print("self-test passed")


def main():
    if hasattr(sys.stdout, "reconfigure"):
        sys.stdout.reconfigure(encoding="utf-8")
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("inputs", nargs="*", help="input JSON files (PATH or LABEL=PATH)")
    parser.add_argument("--top", type=int, default=15, help="max hotspots by avg_pct (default: 15)")
    parser.add_argument("--min-avg", type=float, default=0.5, help="minimum avg_pct threshold (default: 0.5)")
    parser.add_argument("--json", action="store_true", help="output structured JSON")
    parser.add_argument("-o", "--out", type=Path, help="write output to FILE instead of stdout")
    parser.add_argument("--self-test", action="store_true", help="run built-in self-tests")
    args = parser.parse_args()
    if args.self_test:
        self_test()
        return 0
    if not args.inputs or args.top < 1 or not math.isfinite(args.min_avg) or args.min_avg < 0:
        parser.error("provide inputs, positive --top, and finite nonnegative --min-avg")
    try:
        report = summarize_suite(args.inputs, args.top, args.min_avg)
        output = json.dumps(report, ensure_ascii=False, indent=2, allow_nan=False) if args.json else render_markdown(report)
        if args.out is not None:
            out_path = args.out.resolve()
            out_path.parent.mkdir(parents=True, exist_ok=True)
            out_path.write_text(output + "\n", encoding="utf-8")
        else:
            print(output)
    except (OSError, UnicodeDecodeError, ValueError) as exc:
        parser.error(str(exc))
    return 0


if __name__ == "__main__":
    sys.exit(main())
