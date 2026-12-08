#!/usr/bin/env python3
"""Compare two bench_kernel_micro JSON outputs (base vs candidate)."""
import argparse
import json
import math
from pathlib import Path
import subprocess
import sys
from tempfile import TemporaryDirectory

IMPROVE_THRESHOLD = 1.05


def _is_pos(val):
    return isinstance(val, (int, float)) and not isinstance(val, bool) and math.isfinite(val) and val > 0


def _add(out, name, unit, better, obj, key):
    if isinstance(obj, dict) and key in obj:
        val = obj[key]
        if not _is_pos(val):
            raise ValueError(f"invalid positive number for {name}: {val!r}")
        out[name] = (unit, better, float(val))


def extract_metrics(data):
    if not isinstance(data, dict) or not isinstance(data.get("benchmarks"), dict):
        raise ValueError("missing 'benchmarks' object")
    b, out = data["benchmarks"], {}
    kp = b.get("kproof_parse_and_intern")
    if isinstance(kp, dict):
        for sec, alias in (("synthetic", "synthetic"), ("real_file", "real_file")):
            _add(out, f"kproof.{alias}.exprs_per_s", "exprs/s", "higher", kp.get(sec), "exprs_per_s")
            _add(out, f"kproof.{alias}.p50_ms", "ms", "lower", kp.get(sec), "p50_ms")
    dag = b.get("dag_from_arena_range")
    if isinstance(dag, dict):
        for sec, alias in (("full_dag", "full"), ("incremental_range", "incremental")):
            _add(out, f"dag.{alias}.decls_per_s", "decls/s", "higher", dag.get(sec), "decls_per_s")
            _add(out, f"dag.{alias}.p50_ms", "ms", "lower", dag.get(sec), "p50_ms")
    sc = b.get("session_cache_mt_scaling")
    if isinstance(sc, dict):
        for sec, alias in (("mixed_scaling", "mixed"), ("cold_empty_scaling", "cold_empty")):
            rows = sc.get(sec)
            if isinstance(rows, list):
                for item in rows:
                    if isinstance(item, dict) and type(item.get("threads")) is int:
                        _add(out, f"session_cache.{alias}.{item['threads']}t.ops_per_s", "ops/s", "higher", item, "ops_per_s")
        _add(out, "session_cache.retain_below.evictions_per_s", "evict/s", "higher", sc.get("retain_below"), "evictions_per_s")
    nf = b.get("nat_fast_hotpath")
    if isinstance(nf, dict):
        _add(out, "nat_fast.aggregate.mops_per_s", "Mops/s", "higher", nf, "aggregate_mops_per_s")
        if isinstance(nf.get("cases"), list):
            for c in nf["cases"]:
                if isinstance(c, dict) and isinstance(c.get("name"), str):
                    _add(out, f"nat_fast.cases.{c['name']}.mops_per_s", "Mops/s", "higher", c, "mops_per_s")
    nd = b.get("ndjson_parse_and_check")
    if isinstance(nd, dict):
        for sec, alias in (("parse_only", "parse_only"), ("parse_and_check_1t", "check_1t"), ("parse_and_check_mt", "check_mt")):
            _add(out, f"ndjson.{alias}.decls_per_s", "decls/s", "higher", nd.get(sec), "decls_per_s")
            _add(out, f"ndjson.{alias}.p50_ms", "ms", "lower", nd.get(sec), "p50_ms")
    return out


def load_metrics(path):
    p = Path(path).resolve()
    if not p.is_file():
        raise ValueError(f"file not found: {p}")
    try:
        raw = p.read_text(encoding="utf-8")
        data = json.loads(raw)
    except (OSError, json.JSONDecodeError) as exc:
        raise ValueError(f"failed to read JSON {p}: {exc}") from exc
    return extract_metrics(data)


def compare_microbench(base_path, cand_path, regress_threshold=0.90):
    base_m = load_metrics(base_path)
    cand_m = load_metrics(cand_path)
    common = [k for k in base_m if k in cand_m]
    if not common:
        raise ValueError("no common microbenchmark metrics found")
    rows, speedups = [], []
    counts = {"IMPROVED": 0, "REGRESSED": 0, "FLAT": 0}
    for key in common:
        unit, better, bval = base_m[key]
        _, _, cval = cand_m[key]
        speedup = (cval / bval) if better == "higher" else (bval / cval)
        speedups.append(speedup)
        status = "REGRESSED" if speedup < regress_threshold else "IMPROVED" if speedup > IMPROVE_THRESHOLD else "FLAT"
        counts[status] += 1
        rows.append({
            "metric": key, "unit": unit, "better": better,
            "base": bval, "cand": cval, "speedup": round(speedup, 6), "status": status,
        })
    geomean = math.exp(math.fsum(math.log(s) for s in speedups) / len(speedups))
    return {
        "base": str(Path(base_path).resolve()),
        "cand": str(Path(cand_path).resolve()),
        "regress_threshold": regress_threshold,
        "improve_threshold": IMPROVE_THRESHOLD,
        "geomean_speedup": round(geomean, 6),
        "improved": counts["IMPROVED"],
        "regressed": counts["REGRESSED"],
        "flat": counts["FLAT"],
        "total": len(rows),
        "ok": counts["REGRESSED"] == 0,
        "rows": rows,
    }


def _fmt(val):
    return f"{val:.2f}" if val >= 1000 else f"{val:.4f}"


def render_markdown(res):
    lines = [
        "## Rust Microbench Diff",
        "",
        f"- **geomean_speedup**: `{res['geomean_speedup']:.4f}x` | "
        f"improved={res['improved']} | regressed={res['regressed']} | flat={res['flat']} | total={res['total']}",
        "",
        "| Metric | Unit | Base | Cand | Speedup | Status |",
        "|---|---|---:|---:|---:|---|",
    ]
    for r in res["rows"]:
        lines.append(f"| `{r['metric']}` | {r['unit']} | {_fmt(r['base'])} | {_fmt(r['cand'])} | {r['speedup']:.4f}x | {r['status']} |")
    return "\n".join(lines)


def self_test():
    with TemporaryDirectory() as tmp:
        root = Path(tmp).resolve()
        base_p, cand_p = (root / "base.json").resolve(), (root / "cand.json").resolve()
        base_doc = {"benchmarks": {
            "kproof_parse_and_intern": {"synthetic": {"exprs_per_s": 1000.0, "p50_ms": 10.0}},
            "nat_fast_hotpath": {"aggregate_mops_per_s": 100.0, "cases": [{"name": "a", "mops_per_s": 50.0}]},
            "ndjson_parse_and_check": {"parse_only": {"decls_per_s": 200.0, "p50_ms": 5.0}},
        }}
        cand_doc = {"benchmarks": {
            "kproof_parse_and_intern": {"synthetic": {"exprs_per_s": 1200.0, "p50_ms": 8.0}},
            "nat_fast_hotpath": {"aggregate_mops_per_s": 80.0, "cases": [{"name": "a", "mops_per_s": 51.0}]},
            "ndjson_parse_and_check": {"parse_only": {"decls_per_s": 200.0, "p50_ms": 5.0}},
        }}
        base_p.write_text(json.dumps(base_doc), encoding="utf-8")
        cand_p.write_text(json.dumps(cand_doc), encoding="utf-8")
        r_strict = subprocess.run([sys.executable, __file__, "--base", str(base_p), "--cand", str(cand_p), "--strict", "--json"], shell=False, capture_output=True, text=True)
        assert r_strict.returncode == 1, r_strict.stderr
        data = json.loads(r_strict.stdout)
        assert data["improved"] == 2 and data["regressed"] == 1 and data["flat"] == 3, data
        r_ok = subprocess.run([sys.executable, __file__, "--base", str(base_p), "--cand", str(cand_p), "--regress-threshold", "0.75"], shell=False, capture_output=True, text=True)
        assert r_ok.returncode == 0 and "geomean_speedup" in r_ok.stdout
        r_miss = subprocess.run([sys.executable, __file__, "--base", str(root / "missing.json"), "--cand", str(cand_p)], shell=False, capture_output=True, text=True)
        assert r_miss.returncode == 2, r_miss.returncode
        bad_p = (root / "bad.json").resolve()
        bad_p.write_text("{bad", encoding="utf-8")
        r_bad = subprocess.run([sys.executable, __file__, "--base", str(bad_p), "--cand", str(cand_p)], shell=False, capture_output=True, text=True)
        assert r_bad.returncode == 2, r_bad.returncode
    baseline = (Path(__file__).resolve().parent.parent / "bench_data" / "baselines" / "m4_wave3_48c_microbench.json").resolve()
    assert baseline.is_file(), f"missing baseline: {baseline}"
    self_cmp = compare_microbench(baseline, baseline)
    assert self_cmp["geomean_speedup"] == 1.0 and self_cmp["regressed"] == 0 and self_cmp["improved"] == 0 and self_cmp["total"] == 33, self_cmp
    print("Self-test passed")


def main():
    ap = argparse.ArgumentParser(description=__doc__)
    ap.add_argument("--base", type=Path, help="baseline microbench JSON path")
    ap.add_argument("--cand", type=Path, help="candidate microbench JSON path")
    ap.add_argument("--regress-threshold", type=float, default=0.90, help="regressed if speedup < threshold (default: 0.90)")
    ap.add_argument("--json", action="store_true", help="output JSON")
    ap.add_argument("--strict", action="store_true", help="exit 1 if any metric regressed")
    ap.add_argument("--self-test", action="store_true", help="run built-in self-tests")
    args = ap.parse_args()
    if args.self_test:
        self_test()
        return 0
    if not args.base or not args.cand:
        ap.error("--base and --cand are required unless --self-test is set")
    if not math.isfinite(args.regress_threshold) or args.regress_threshold <= 0 or args.regress_threshold > IMPROVE_THRESHOLD:
        ap.error("--regress-threshold must be in (0, 1.05]")
    try:
        result = compare_microbench(args.base, args.cand, args.regress_threshold)
    except ValueError as exc:
        print(f"error: {exc}", file=sys.stderr)
        return 2
    print(json.dumps(result, ensure_ascii=False, indent=2) if args.json else render_markdown(result))
    return 1 if (args.strict and not result["ok"]) else 0


if __name__ == "__main__":
    if hasattr(sys.stdout, "reconfigure"):
        sys.stdout.reconfigure(encoding="utf-8")
    sys.exit(main())
