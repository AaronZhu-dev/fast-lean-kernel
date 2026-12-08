#!/usr/bin/env python3
"""Export a one-page milestone evolution scoreboard from bench_data/history.jsonl."""

import argparse, json, math, subprocess, sys
from pathlib import Path
from tempfile import TemporaryDirectory


def _num(value, name: str, as_int: bool = False):
    if as_int:
        if type(value) is not int or value < 0:
            raise ValueError(f"{name} must be a non-negative integer")
        return value
    if type(value) not in (int, float) or not math.isfinite(value) or value <= 0:
        raise ValueError(f"{name} must be a finite positive number")
    return float(value)


def _loads(text: str):
    return json.loads(text, parse_constant=lambda t: (_ for _ in ()).throw(ValueError(f"invalid JSON constant: {t}")))

def _read_json(path_arg: str | Path, label: str) -> dict:
    p = Path(path_arg).resolve()
    if not p.is_file():
        raise ValueError(f"{label} file not found: {path_arg}")
    data = _loads(p.read_text(encoding="utf-8-sig"))
    if not isinstance(data, dict):
        raise ValueError(f"{label} must be a JSON object")
    return data

def load_history(path_arg: str | Path) -> list[dict]:
    p = Path(path_arg).resolve()
    if not p.is_file():
        raise ValueError(f"history file not found: {path_arg}")
    lines = [ln.strip() for ln in p.read_text(encoding="utf-8-sig").splitlines() if ln.strip()]
    if not lines:
        raise ValueError(f"history file is empty: {path_arg}")
    records = []
    for idx, line in enumerate(lines, 1):
        rec = _loads(line)
        if not isinstance(rec, dict) or not isinstance(rec.get("arena_238"), dict):
            raise ValueError(f"history line {idx}: missing 'arena_238' object")
        a = rec["arena_238"]
        records.append({
            "timestamp": str(rec.get("timestamp", "")), "label": str(rec.get("label", "")) or f"row-{idx}",
            "commit": str(rec.get("commit", "")), "host": str(rec.get("host", "")),
            "arena_238": {
                "wall_s": _num(a.get("wall_s"), f"line {idx}.wall_s"), "p50_ms": _num(a.get("p50_ms"), f"line {idx}.p50_ms"),
                "p90_ms": _num(a.get("p90_ms"), f"line {idx}.p90_ms"), "bad_pass": _num(a.get("bad_pass", 0), f"line {idx}.bad_pass", True),
                "bad_unsound": _num(a.get("bad_unsound", 0), f"line {idx}.bad_unsound", True), "good_pass": _num(a.get("good_pass", 0), f"line {idx}.good_pass", True),
            },
        })
    return records


def _index_olean_runs(data: dict, label: str) -> tuple[str, dict[str, dict]]:
    runs = data.get("runs")
    if not isinstance(runs, list) or not runs:
        raise ValueError(f"{label} missing non-empty 'runs' list")
    by_mod: dict[str, dict] = {}
    for idx, r in enumerate(runs):
        if not isinstance(r, dict) or not isinstance(r.get("module"), str) or not r["module"].strip():
            raise ValueError(f"{label} runs[{idx}] missing 'module'")
        threads = r.get("threads", 1)
        if type(threads) is not int or threads <= 0:
            raise ValueError(f"{label} runs[{idx}] invalid 'threads'")
        entry = {"threads": threads, "wall_s": _num(r.get("wall_s"), f"{label}.wall_s"),
                 "peak_rss_mib": _num(r.get("peak_rss_mib"), f"{label}.peak_rss_mib")}
        if r["module"] not in by_mod or threads > by_mod[r["module"]]["threads"]:
            by_mod[r["module"]] = entry
    return str(data.get("kernel", label)), by_mod

def compute_olean_vs_leck(olean_path: str | Path, leck_path: str | Path) -> dict:
    ours_name, ours = _index_olean_runs(_read_json(olean_path, "olean-latest"), "olean-latest")
    leck_name, leck = _index_olean_runs(_read_json(leck_path, "leck-ref"), "leck-ref")
    common = sorted(set(ours) & set(leck))
    if not common:
        raise ValueError("olean-latest and leck-ref share no common modules")
    ow, lw = sum(ours[m]["wall_s"] for m in common), sum(leck[m]["wall_s"] for m in common)
    orr, lrr = sum(ours[m]["peak_rss_mib"] for m in common), sum(leck[m]["peak_rss_mib"] for m in common)
    return {"ours_kernel": ours_name, "leck_kernel": leck_name, "modules_compared": len(common),
            "ours_wall_s": round(ow, 6), "leck_wall_s": round(lw, 6), "total_speedup": round(lw / ow, 4),
            "ours_peak_rss_mib": round(orr, 3), "leck_peak_rss_mib": round(lrr, 3), "mem_ratio": round(orr / lrr, 4)}

def parse_microbench(mb_path: str | Path) -> dict:
    bm = _read_json(mb_path, "microbench").get("benchmarks")
    if not isinstance(bm, dict):
        raise ValueError("microbench missing 'benchmarks' object")
    real, dag = bm.get("kproof_parse_and_intern", {}).get("real_file"), bm.get("dag_from_arena_range")
    if not isinstance(real, dict) or not isinstance(dag, dict):
        raise ValueError("microbench missing 'real_file' or 'dag_from_arena_range'")
    return {"kproof_real_exprs_per_s": round(_num(real.get("exprs_per_s"), "kproof real exprs_per_s"), 2),
            "kproof_real_mb_per_s": round(_num(real.get("mb_per_s"), "kproof real mb_per_s"), 2) if "mb_per_s" in real else None,
            "dag_incremental_speedup": round(_num(dag.get("speedup_vs_full"), "dag speedup_vs_full"), 4)}

def build_scoreboard(records: list[dict], olean: dict | None = None, micro: dict | None = None) -> dict:
    base = records[0]["arena_238"]
    ms = [{**r, "p50_speedup": round(base["p50_ms"] / r["arena_238"]["p50_ms"], 4),
           "p90_speedup": round(base["p90_ms"] / r["arena_238"]["p90_ms"], 4),
           "wall_speedup": round(base["wall_s"] / r["arena_238"]["wall_s"], 4)} for r in records]
    f, l = ms[0], ms[-1]
    report: dict = {"milestones": ms, "summary": {
        "count": len(ms), "baseline_label": f["label"], "baseline_commit": f["commit"],
        "latest_label": l["label"], "latest_commit": l["commit"], "p50_speedup": l["p50_speedup"],
        "p90_speedup": l["p90_speedup"], "wall_speedup": l["wall_speedup"], "latest_arena": l["arena_238"]}}
    if olean is not None:
        report["olean_vs_leck"] = olean
    if micro is not None:
        report["microbench"] = micro
    return report

def render_markdown(report: dict) -> str:
    s, la = report["summary"], report["summary"]["latest_arena"]
    lines = [
        "# Wave Evolution Scoreboard", "",
        f"- **Evolution**: `{s['baseline_label']}` (`{s['baseline_commit']}`) -> `{s['latest_label']}` (`{s['latest_commit']}`) ({s['count']} milestones)",
        f"- **Total Speedup**: `p50` **{s['p50_speedup']:.2f}x** | `p90` **{s['p90_speedup']:.2f}x** | `wall` **{s['wall_speedup']:.2f}x**",
        f"- **Latest Arena 238**: `bad={la['bad_pass']}` `unsound={la['bad_unsound']}` `good={la['good_pass']}` (`wall={la['wall_s']:.2f}s`, `p50={la['p50_ms']:.2f}ms`, `p90={la['p90_ms']:.2f}ms`)",
        "", "| Label | Commit | Timestamp | Arena (bad/unsound/good) | Wall (s) | Wall x | p50 (ms) | p50 x | p90 (ms) | p90 x |",
        "| --- | --- | --- | :---: | ---: | ---: | ---: | ---: | ---: | ---: |",
    ]
    for m in report["milestones"]:
        a = m["arena_238"]
        lines.append(f"| {m['label']} | `{m['commit']}` | `{m['timestamp']}` | `{a['bad_pass']}/{a['bad_unsound']}/{a['good_pass']}` | "
                     f"{a['wall_s']:.2f} | {m['wall_speedup']:.2f}x | {a['p50_ms']:.2f} | {m['p50_speedup']:.2f}x | {a['p90_ms']:.2f} | {m['p90_speedup']:.2f}x |")
    if "olean_vs_leck" in report:
        o = report["olean_vs_leck"]
        lines += ["", "## `.olean` vs `leck`",
                  f"- Modules: `{o['modules_compared']}` | Wall: `{o['ours_wall_s']:.3f}s` vs `{o['leck_wall_s']:.3f}s` -> **{o['total_speedup']:.2f}x speedup**",
                  f"- Peak RSS sum: `{o['ours_peak_rss_mib']:.1f}` vs `{o['leck_peak_rss_mib']:.1f}` MiB -> **{o['mem_ratio']:.2f}x memory ratio**"]
    if "microbench" in report:
        mb = report["microbench"]
        lines += ["", "## Kernel Microbench", f"- Real `.kproof` parse: **{mb['kproof_real_exprs_per_s']:,.0f} exprs/s**",
                  f"- Incremental DAG (`dag_from_arena_range`): **{mb['dag_incremental_speedup']:.2f}x** vs full DAG"]
    return "\n".join(lines)

def self_test() -> None:
    script = str(Path(__file__).resolve())
    with TemporaryDirectory() as tmp:
        d = Path(tmp).resolve()
        hist, empty, bad = (d / "h.jsonl").resolve(), (d / "empty.jsonl").resolve(), (d / "bad.jsonl").resolve()
        hist.write_text("\n".join([
            json.dumps({"timestamp": "t0", "label": "base", "commit": "c0", "arena_238": {"wall_s": 100.0, "bad_pass": 98, "bad_unsound": 0, "good_pass": 140, "p50_ms": 10.0, "p90_ms": 1000.0}}),
            json.dumps({"timestamp": "t1", "label": "w1", "commit": "c1", "arena_238": {"wall_s": 50.0, "bad_pass": 98, "bad_unsound": 0, "good_pass": 140, "p50_ms": 2.5, "p90_ms": 200.0}}),
        ]) + "\n", encoding="utf-8")
        empty.write_text("", encoding="utf-8"); bad.write_text("{bad\n", encoding="utf-8")
        op, lp, mp, outp = (d / "o.json").resolve(), (d / "l.json").resolve(), (d / "m.json").resolve(), (d / "out.json").resolve()
        op.write_text(json.dumps({"kernel": "flk", "runs": [{"module": "Init.Core", "threads": 8, "wall_s": 0.2, "peak_rss_mib": 20.0}]}), encoding="utf-8")
        lp.write_text(json.dumps({"kernel": "leck", "runs": [{"module": "Init.Core", "wall_s": 1.0, "peak_rss_mib": 100.0}]}), encoding="utf-8")
        mp.write_text(json.dumps({"benchmarks": {"kproof_parse_and_intern": {"real_file": {"exprs_per_s": 12e6}}, "dag_from_arena_range": {"speedup_vs_full": 140.5}}}), encoding="utf-8")
        r = subprocess.run([sys.executable, script, "--history", str(hist), "--olean-latest", str(op), "--leck-ref", str(lp), "--microbench", str(mp), "--json", "-o", str(outp)], shell=False, capture_output=True, text=True)
        assert r.returncode == 0, r.stderr
        data = json.loads(outp.resolve().read_text(encoding="utf-8"))
        assert (data["summary"]["p50_speedup"], data["summary"]["p90_speedup"], data["summary"]["wall_speedup"]) == (4.0, 5.0, 2.0)
        assert data["olean_vs_leck"]["total_speedup"] == 5.0 and data["olean_vs_leck"]["mem_ratio"] == 0.2
        assert data["microbench"]["kproof_real_exprs_per_s"] == 12000000.0 and data["microbench"]["dag_incremental_speedup"] == 140.5
        for bad_path in (empty, bad, d / "missing.jsonl"):
            assert subprocess.run([sys.executable, script, "--history", str(bad_path)], shell=False, capture_output=True, text=True).returncode == 2
        real_hist = (Path(__file__).resolve().parent.parent / "bench_data" / "history.jsonl").resolve()
        if real_hist.is_file():
            rr = subprocess.run([sys.executable, script, "--history", str(real_hist), "--json"], shell=False, capture_output=True, text=True)
            assert rr.returncode == 0 and json.loads(rr.stdout)["summary"]["count"] >= 3
    print("self-test passed")

def main(argv=None) -> int:
    ap = argparse.ArgumentParser(description=__doc__)
    for flags, kw in [
        (("--history",), {"type": Path, "default": Path("bench_data/history.jsonl"), "help": "path to history.jsonl"}),
        (("--olean-latest",), {"type": Path, "help": "optional latest bench_olean_suite.py JSON"}),
        (("--leck-ref",), {"type": Path, "help": "optional leck reference JSON"}),
        (("--microbench",), {"type": Path, "help": "optional bench_kernel_micro.rs JSON"}),
        (("--json",), {"action": "store_true", "help": "output JSON instead of Markdown"}),
        (("-o", "--out"), {"type": Path, "help": "write output to FILE instead of stdout"}),
        (("--self-test",), {"action": "store_true", "help": "run built-in self-tests"}),
    ]:
        ap.add_argument(*flags, **kw)
    args = ap.parse_args(argv)
    if args.self_test:
        self_test(); return 0
    if bool(args.olean_latest) != bool(args.leck_ref):
        print("error: --olean-latest and --leck-ref must be provided together", file=sys.stderr); return 2
    try:
        olean = compute_olean_vs_leck(args.olean_latest, args.leck_ref) if args.olean_latest else None
        micro = parse_microbench(args.microbench) if args.microbench else None
        report = build_scoreboard(load_history(args.history), olean, micro)
        text = json.dumps(report, ensure_ascii=False, indent=2) if args.json else render_markdown(report)
        if args.out is not None:
            out_path = args.out.resolve(); out_path.parent.mkdir(parents=True, exist_ok=True); out_path.write_text(text + "\n", encoding="utf-8")
        else:
            print(text)
    except (OSError, ValueError, json.JSONDecodeError) as exc:
        print(f"error: {exc}", file=sys.stderr); return 2
    return 0

if __name__ == "__main__":
    raise SystemExit(main())
