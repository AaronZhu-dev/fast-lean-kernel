#!/usr/bin/env python3
"""Compare Arena latency profiles across optimization waves."""

import argparse
import json
import math
from pathlib import Path
import subprocess
import sys
from tempfile import TemporaryDirectory


def _pct(vals, p):
    return vals[math.ceil(p * len(vals) / 100) - 1]


def _fmt(val):
    return f"{val:.3f}" if val is not None else "n/a"


def _esc(text):
    return text.replace("|", "\\|").replace("\n", " ").replace("\r", " ")


def load_stage(spec, seen, parser):
    if "=" not in spec:
        parser.error(f"invalid --stage '{spec}': expected LABEL=FILE")
    label, raw_path = (s.strip() for s in spec.split("=", 1))
    if not label or not raw_path:
        parser.error(f"invalid --stage '{spec}': empty label or path")
    if label in seen:
        parser.error(f"duplicate stage label: {label}")
    seen.add(label)
    path = Path(raw_path).resolve()
    if not path.is_file():
        parser.error(f"stage file not found: {raw_path}")
    try:
        data = json.loads(path.read_text(encoding="utf-8-sig"))
    except (OSError, UnicodeDecodeError, json.JSONDecodeError) as exc:
        parser.error(f"failed to read JSON '{raw_path}': {exc}")
    if not isinstance(data, dict) or not isinstance(data.get("cases"), list) or not isinstance(data.get("latency_s"), dict):
        parser.error(f"invalid profile schema in '{raw_path}': expected cases list and latency_s dict")
    cases = {}
    for row in data["cases"]:
        if not isinstance(row, dict):
            parser.error(f"invalid case entry in '{raw_path}'")
        cpath, status, sec = row.get("path"), row.get("status"), row.get("seconds")
        if (not isinstance(cpath, str) or not cpath or not isinstance(status, str) or not status
                or isinstance(sec, bool) or not isinstance(sec, (int, float)) or not math.isfinite(sec) or sec < 0):
            parser.error(f"invalid case fields in '{raw_path}'")
        cases[cpath] = {"status": status, "ms": float(sec) * 1000.0}
    return label, cases


def analyze(stages, top_k, regress_pct, min_ms):
    common = sorted(set.intersection(*(set(c) for _, c in stages)))
    if not common:
        raise ValueError("no common cases across stages")
    _, base_c = stages[0]
    _, final_c = stages[-1]
    base_total = sum(base_c[p]["ms"] for p in common if base_c[p]["status"] == "PASS")
    summaries = []
    for label, cmap in stages:
        pass_ms = sorted(cmap[p]["ms"] for p in common if cmap[p]["status"] == "PASS")
        total_ms = sum(pass_ms)
        ratios = [base_c[p]["ms"] / cmap[p]["ms"] for p in common
                  if base_c[p]["status"] == "PASS" and cmap[p]["status"] == "PASS"
                  and base_c[p]["ms"] > 0 and cmap[p]["ms"] > 0]
        summaries.append({
            "label": label, "total_ms": total_ms, "pass_count": len(pass_ms), "total_common": len(common),
            "p50_ms": _pct(pass_ms, 50) if pass_ms else None, "p90_ms": _pct(pass_ms, 90) if pass_ms else None,
            "p99_ms": _pct(pass_ms, 99) if pass_ms else None, "max_ms": pass_ms[-1] if pass_ms else None,
            "total_speedup": (base_total / total_ms) if base_total > 0 and total_ms > 0 else None,
            "geomean_speedup": math.exp(sum(math.log(r) for r in ratios) / len(ratios)) if ratios else None,
        })
    ordered = sorted(common, key=lambda p: (-max(base_c[p]["ms"], final_c[p]["ms"]), p))
    top_cases = []
    for p in ordered[:top_k]:
        b, f = base_c[p], final_c[p]
        sp = (b["ms"] / f["ms"]) if b["status"] == "PASS" and f["status"] == "PASS" and b["ms"] > 0 and f["ms"] > 0 else None
        top_cases.append({"path": p, "max_ms": max(b["ms"], f["ms"]), "speedup": sp,
                          "stages": {lbl: cmap[p] for lbl, cmap in stages}})
    regressions = []
    for p in common:
        b, f = base_c[p], final_c[p]
        if b["status"] == "PASS" and f["status"] != "PASS":
            regressions.append({"path": p, "kind": "status", "base_status": b["status"],
                                "final_status": f["status"], "base_ms": b["ms"], "final_ms": f["ms"], "delta_pct": None})
        elif b["status"] == "PASS" and f["status"] == "PASS" and f["ms"] >= min_ms and f["ms"] > b["ms"] * (1.0 + regress_pct / 100.0):
            delta = ((f["ms"] - b["ms"]) / b["ms"] * 100.0) if b["ms"] > 0 else None
            regressions.append({"path": p, "kind": "latency", "base_status": "PASS", "final_status": "PASS",
                                "base_ms": b["ms"], "final_ms": f["ms"], "delta_pct": delta})
    return {"stages": summaries, "top_cases": top_cases, "regressions": regressions, "ok": not regressions}


def render_markdown(report, labels):
    n_common = report["stages"][0]["total_common"]
    lines = [
        f"# Wave Profile Comparison ({len(labels)} stages, {n_common} common cases)", "", "## Stage Summary", "",
        "| Stage | PASS | Total (ms) | P50 (ms) | P90 (ms) | P99 (ms) | Max (ms) | Total Speedup | Geomean Speedup |",
        "| --- | ---: | ---: | ---: | ---: | ---: | ---: | ---: | ---: |",
    ]
    for s in report["stages"]:
        sp = f"{s['total_speedup']:.2f}x" if s["total_speedup"] is not None else "n/a"
        gm = f"{s['geomean_speedup']:.2f}x" if s["geomean_speedup"] is not None else "n/a"
        lines.append(f"| {_esc(s['label'])} | {s['pass_count']}/{s['total_common']} | {s['total_ms']:.3f} | "
                     f"{_fmt(s['p50_ms'])} | {_fmt(s['p90_ms'])} | {_fmt(s['p99_ms'])} | {_fmt(s['max_ms'])} | {sp} | {gm} |")
    hdr, sep = " | ".join(_esc(lbl) for lbl in labels), " | ".join("---:" for _ in labels)
    lines.extend(["", f"## Top {len(report['top_cases'])} Cases", "", f"| Rank | Case | {hdr} | Base->Final |", f"| ---: | --- | {sep} | ---: |"])
    for idx, row in enumerate(report["top_cases"], 1):
        cells = [f"{row['stages'][lbl]['ms']:.3f}" if row["stages"][lbl]["status"] == "PASS" else _esc(row["stages"][lbl]["status"]) for lbl in labels]
        sp = f"{row['speedup']:.2f}x" if row["speedup"] is not None else "n/a"
        lines.append(f"| {idx} | {_esc(row['path'])} | {' | '.join(cells)} | {sp} |")
    if report["regressions"]:
        lines.extend(["", f"## Regressions ({len(report['regressions'])})", ""])
        for r in report["regressions"]:
            if r["kind"] == "status":
                lines.append(f"- `{_esc(r['path'])}`: status {r['base_status']} -> {r['final_status']}")
            else:
                pct = f" (+{r['delta_pct']:.1f}%)" if r["delta_pct"] is not None else ""
                lines.append(f"- `{_esc(r['path'])}`: {r['base_ms']:.3f} ms -> {r['final_ms']:.3f} ms{pct}")
    return "\n".join(lines)


def _write_profile(path, cases):
    lat = {"p50": 0.0, "p90": 0.0, "p99": 0.0, "max": max((c["seconds"] for c in cases), default=0.0)}
    path.write_text(json.dumps({"cases": cases, "latency_s": lat}), encoding="utf-8")


def self_test():
    with TemporaryDirectory() as tmp:
        d = Path(tmp)
        f1, f2, f3, fr = d / "w1.json", d / "w2.json", d / "w3.json", d / "reg.json"
        _write_profile(f1, [{"path": "a.ndjson", "status": "PASS", "seconds": 0.1}, {"path": "b.ndjson", "status": "PASS", "seconds": 0.04}, {"path": "only1.ndjson", "status": "PASS", "seconds": 0.5}])
        _write_profile(f2, [{"path": "a.ndjson", "status": "PASS", "seconds": 0.05}, {"path": "b.ndjson", "status": "PASS", "seconds": 0.02}])
        _write_profile(f3, [{"path": "a.ndjson", "status": "PASS", "seconds": 0.025}, {"path": "b.ndjson", "status": "PASS", "seconds": 0.01}])
        _write_profile(fr, [{"path": "a.ndjson", "status": "PASS", "seconds": 0.15}, {"path": "b.ndjson", "status": "TIMEOUT", "seconds": 1.0}])
        cmd = [sys.executable, __file__]
        res = subprocess.run([*cmd, "--stage", f"w1={f1}", "--stage", f"w2={f2}", "--stage", f"w3={f3}", "--json", "--strict"], capture_output=True, text=True)
        assert res.returncode == 0, res.stderr
        rep = json.loads(res.stdout)
        assert rep["ok"] is True and len(rep["stages"]) == 3 and [c["path"] for c in rep["top_cases"]] == ["a.ndjson", "b.ndjson"]
        assert abs(rep["stages"][2]["total_speedup"] - 4.0) < 1e-6 and abs(rep["stages"][2]["geomean_speedup"] - 4.0) < 1e-6
        md = subprocess.run([*cmd, "--stage", f"w1={f1}", "--stage", f"w3={f3}", "--top", "1"], capture_output=True, text=True)
        assert md.returncode == 0 and "Wave Profile Comparison" in md.stdout and "a.ndjson" in md.stdout and "b.ndjson" not in md.stdout
        rr = subprocess.run([*cmd, "--stage", f"w1={f1}", "--stage", f"reg={fr}", "--strict", "--json"], capture_output=True, text=True)
        assert rr.returncode == 1 and json.loads(rr.stdout)["ok"] is False and len(json.loads(rr.stdout)["regressions"]) == 2
        md_r = subprocess.run([*cmd, "--stage", f"w1={f1}", "--stage", f"reg={fr}"], capture_output=True, text=True)
        assert md_r.returncode == 0 and "Regressions (2)" in md_r.stdout and "TIMEOUT" in md_r.stdout
        bad, disj = d / "bad.json", d / "disj.json"
        bad.write_text('{"cases": "nope", "latency_s": {}}', encoding="utf-8")
        _write_profile(disj, [{"path": "other.ndjson", "status": "PASS", "seconds": 0.01}])
        invalid = [[], ["--stage", f"w1={f1}"], ["--stage", "no_eq", "--stage", f"w2={f2}"], ["--stage", f"={f1}", "--stage", f"w2={f2}"],
                   ["--stage", f"w1={f1}", "--stage", f"w1={f2}"], ["--stage", f"w1={f1}", "--stage", f"w2={d / 'missing.json'}"],
                   ["--stage", f"w1={f1}", "--stage", f"w2={bad}"], ["--stage", f"w1={f1}", "--stage", f"w2={disj}"],
                   ["--stage", f"w1={f1}", "--stage", f"w2={f2}", "--top", "0"], ["--stage", f"w1={f1}", "--stage", f"w2={f2}", "--regress-pct", "-1"],
                   ["--stage", f"w1={f1}", "--stage", f"w2={f2}", "--min-ms", "nan"]]
        for args in invalid:
            assert subprocess.run([*cmd, *args], capture_output=True).returncode == 2, f"expected rc=2 for {args}"
    print("self-test passed")


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--stage", action="append", default=[], metavar="LABEL=FILE", help="profile stage (repeat >= 2)")
    parser.add_argument("--top", type=int, default=15, help="top K common cases (default: 15)")
    parser.add_argument("--regress-pct", type=float, default=10.0, help="regression threshold %% (default: 10.0)")
    parser.add_argument("--min-ms", type=float, default=5.0, help="minimum final ms for latency regression (default: 5.0)")
    parser.add_argument("--json", action="store_true", help="emit JSON report")
    parser.add_argument("--strict", action="store_true", help="exit 1 if any regression is detected")
    parser.add_argument("--self-test", action="store_true", help="run built-in self-test")
    args = parser.parse_args()
    if args.self_test:
        self_test()
        return 0
    if len(args.stage) < 2 or args.top < 1:
        parser.error("need >= 2 --stage arguments and --top >= 1")
    for val, name in ((args.regress_pct, "--regress-pct"), (args.min_ms, "--min-ms")):
        if not math.isfinite(val) or val < 0:
            parser.error(f"{name} must be finite and >= 0")
    seen = set()
    stages = [load_stage(spec, seen, parser) for spec in args.stage]
    try:
        report = analyze(stages, args.top, args.regress_pct, args.min_ms)
    except ValueError as exc:
        parser.error(str(exc))
    print(json.dumps(report, ensure_ascii=False, indent=2) if args.json else render_markdown(report, [s[0] for s in stages]))
    return int(args.strict and not report["ok"])


if __name__ == "__main__":
    if hasattr(sys.stdout, "reconfigure"):
        sys.stdout.reconfigure(encoding="utf-8")
    sys.exit(main())
