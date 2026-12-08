#!/usr/bin/env python3
"""Compare two export_flamegraph_summary.py --json outputs (base vs candidate)."""
import argparse
import json
import math
import subprocess
import sys
import tempfile
from pathlib import Path

STAT_KEYS = ("ipc", "cache_miss_pct", "branch_miss_pct", "elapsed_s")
STAT_LABELS = {"ipc": "IPC", "cache_miss_pct": "Cache Miss %",
               "branch_miss_pct": "Branch Miss %", "elapsed_s": "Elapsed (s)"}


def _is_num(val):
    return isinstance(val, (int, float)) and not isinstance(val, bool) and math.isfinite(val)


def load_report(path_str):
    data = json.loads(Path(path_str).resolve().read_text(encoding="utf-8"))
    if not isinstance(data, dict) or not isinstance(data.get("top"), list):
        raise ValueError(f"invalid summary schema in {path_str}")
    agg = {}
    for row in data["top"]:
        if not isinstance(row, dict):
            raise ValueError(f"invalid top row in {path_str}")
        dso, sym, pct = row.get("dso"), row.get("symbol"), row.get("self_pct")
        if not isinstance(dso, str) or not isinstance(sym, str) or not _is_num(pct) or pct < 0:
            raise ValueError(f"invalid hotspot entry in {path_str}")
        agg.setdefault((dso, sym), []).append(float(pct))
    stat = data.get("stat")
    if stat is not None and not isinstance(stat, dict):
        raise ValueError(f"invalid stat object in {path_str}")
    return {k: round(math.fsum(v), 4) for k, v in agg.items()}, stat


def diff_stat(base_stat, cand_stat):
    if base_stat is None or cand_stat is None:
        return None
    out = {}
    for key in STAT_KEYS:
        bv, cv = base_stat.get(key), cand_stat.get(key)
        bnum = float(bv) if _is_num(bv) else None
        cnum = float(cv) if _is_num(cv) else None
        delta = round(cnum - bnum, 4) if bnum is not None and cnum is not None else None
        out[key] = {"base": bnum, "cand": cnum, "delta": 0.0 if delta == 0 else delta}
    return out


def classify(base_pct, cand_pct, delta_pct):
    if base_pct > 0 and cand_pct == 0:
        return "REMOVED"
    if base_pct == 0 and cand_pct > 0:
        return "NEW"
    return "IMPROVED" if delta_pct < 0 else "REGRESSED" if delta_pct > 0 else "FLAT"


def compare_reports(base_path, cand_path, top, min_delta):
    base_map, base_stat = load_report(base_path)
    cand_map, cand_stat = load_report(cand_path)
    rows = []
    for key in sorted(set(base_map) | set(cand_map)):
        base_pct, cand_pct = base_map.get(key, 0.0), cand_map.get(key, 0.0)
        delta_pct = round(cand_pct - base_pct, 2) or 0.0
        if abs(delta_pct) < min_delta:
            continue
        rows.append({"dso": key[0], "symbol": key[1], "base_pct": base_pct,
                     "cand_pct": cand_pct, "delta_pct": delta_pct,
                     "status": classify(base_pct, cand_pct, delta_pct)})
    rows.sort(key=lambda r: (-abs(r["delta_pct"]), r["dso"], r["symbol"]))
    return {
        "stat_diff": diff_stat(base_stat, cand_stat),
        "improved": [r for r in rows if r["status"] == "IMPROVED"],
        "regressed": [r for r in rows if r["status"] == "REGRESSED"],
        "added": [r for r in rows if r["status"] == "NEW"],
        "removed": [r for r in rows if r["status"] == "REMOVED"],
        "rows": rows[:top],
    }


def cell(text, max_len=120):
    text = str(text).replace("\r\n", " ").replace("\n", " ").replace("\r", " ")
    if len(text) > max_len:
        text = text[: max_len - 1] + "…"
    return text.replace("\\", "\\\\").replace("|", r"\|")


def _fmt(val, prec=2, signed=False):
    return "—" if val is None else (f"{val:+.{prec}f}" if signed else f"{val:.{prec}f}")


def markdown(result):
    lines = ["## perf flamegraph diff", ""]
    if result["stat_diff"] is not None:
        lines.extend(["| Metric | Base | Cand | Delta |", "|---|---:|---:|---:|"])
        for key in STAT_KEYS:
            item, prec = result["stat_diff"][key], 3 if key == "elapsed_s" else 2
            lines.append(f"| {STAT_LABELS[key]} | {_fmt(item['base'], prec)} "
                         f"| {_fmt(item['cand'], prec)} | {_fmt(item['delta'], prec, True)} |")
        lines.append("")
    lines.append(
        f"Summary: improved={len(result['improved'])}, regressed={len(result['regressed'])}, "
        f"added={len(result['added'])}, removed={len(result['removed'])}, shown={len(result['rows'])}"
    )
    lines.extend(["", "| # | Status | Base % | Cand % | Delta % | DSO | Symbol |",
                  "|---:|---|---:|---:|---:|---|---|"])
    for idx, row in enumerate(result["rows"], 1):
        lines.append(f"| {idx} | {row['status']} | {row['base_pct']:.2f} | {row['cand_pct']:.2f} "
                     f"| {row['delta_pct']:+.2f} | {cell(row['dso'])} | {cell(row['symbol'])} |")
    return "\n".join(lines)


def self_test():
    with tempfile.TemporaryDirectory() as tmp:
        base_p, cand_p, nostat_p, bad_p = [Path(tmp) / n for n in ("b.json", "c.json", "n.json", "bad.json")]
        long_sym = "sym|" + "x\\" * 70
        base_data = {
            "stat": {"ipc": 2.0, "cache_miss_pct": 5.0, "branch_miss_pct": 10.0, "elapsed_s": 0.2},
            "top": [{"self_pct": 10.0, "dso": "app", "symbol": "fast"},
                    {"self_pct": 5.0, "dso": "app", "symbol": "fast"},
                    {"self_pct": 4.0, "dso": "app", "symbol": "slow"},
                    {"self_pct": 3.0, "dso": "app", "symbol": "gone"},
                    {"self_pct": 2.0, "dso": "app", "symbol": "jitter"},
                    {"self_pct": 1.0, "dso": "app", "symbol": "flat"}],
        }
        cand_data = {
            "stat": {"ipc": 2.5, "cache_miss_pct": 4.0, "branch_miss_pct": 11.0, "elapsed_s": 0.15},
            "top": [{"self_pct": 10.0, "dso": "app", "symbol": "fast"},
                    {"self_pct": 12.0, "dso": "app", "symbol": "slow"},
                    {"self_pct": 6.5, "dso": "app", "symbol": long_sym},
                    {"self_pct": 2.05, "dso": "app", "symbol": "jitter"},
                    {"self_pct": 1.0, "dso": "app", "symbol": "flat"}],
        }
        base_p.write_text(json.dumps(base_data), encoding="utf-8")
        cand_p.write_text(json.dumps(cand_data), encoding="utf-8")
        nostat_p.write_text(json.dumps({"stat": None, "top": base_data["top"]}), encoding="utf-8")
        bad_p.write_text("{not-json", encoding="utf-8")

        def run(*args, expected=0):
            proc = subprocess.run([sys.executable, __file__, *map(str, args)],
                                  capture_output=True, encoding="utf-8", check=False)
            assert proc.returncode == expected, (args, proc.returncode, proc.stderr)
            return proc.stdout

        res = json.loads(run("--base", base_p, "--cand", cand_p, "--min-delta", "0.1", "--json"))
        by = {r["symbol"]: r for r in res["rows"]}
        assert [r["symbol"] for r in res["improved"]] == ["fast"] and by["fast"]["delta_pct"] == -5.0
        assert [r["symbol"] for r in res["regressed"]] == ["slow"] and by["slow"]["delta_pct"] == 8.0
        assert [r["symbol"] for r in res["added"]] == [long_sym] and by[long_sym]["delta_pct"] == 6.5
        assert [r["symbol"] for r in res["removed"]] == ["gone"] and by["gone"]["delta_pct"] == -3.0
        assert "jitter" not in by and "flat" not in by
        assert [r["symbol"] for r in res["rows"]] == ["slow", long_sym, "fast", "gone"]
        assert res["stat_diff"]["ipc"]["delta"] == 0.5 and res["stat_diff"]["elapsed_s"]["delta"] == -0.05
        res_zero = json.loads(run("--base", base_p, "--cand", cand_p, "--min-delta", "0", "--json"))
        assert {r["symbol"]: r["status"] for r in res_zero["rows"]}["flat"] == "FLAT"
        assert json.loads(run("--base", base_p, "--cand", cand_p, "--top", "2", "--json"))["rows"] == res["rows"][:2]
        assert json.loads(run("--base", nostat_p, "--cand", cand_p, "--json"))["stat_diff"] is None
        md_out = run("--base", base_p, "--cand", cand_p)
        assert "sym\\|" in md_out and "\\\\" in md_out and "…" in md_out
        assert len(cell(long_sym).replace("\\\\", "\\").replace("\\|", "|")) == 120
        for bad in ([], ["--base", base_p], ["--base", Path(tmp) / "missing.json", "--cand", cand_p],
                    ["--base", bad_p, "--cand", cand_p], ["--base", base_p, "--cand", cand_p, "--top", "0"],
                    ["--base", base_p, "--cand", cand_p, "--min-delta", "-0.1"]):
            run(*bad, expected=2)
    print("self-test passed")


def main():
    if hasattr(sys.stdout, "reconfigure"):
        sys.stdout.reconfigure(encoding="utf-8")
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--base", help="base export_flamegraph_summary --json file")
    parser.add_argument("--cand", help="candidate export_flamegraph_summary --json file")
    parser.add_argument("--top", type=int, default=15, help="max rows ordered by |delta_pct|")
    parser.add_argument("--min-delta", type=float, default=0.1, help="minimum |delta_pct| threshold")
    parser.add_argument("--json", action="store_true", help="emit structured JSON")
    parser.add_argument("--self-test", action="store_true", help="run built-in self-tests")
    args = parser.parse_args()
    if args.self_test:
        self_test()
        return
    if not args.base or not args.cand or args.top < 1 or not math.isfinite(args.min_delta) or args.min_delta < 0:
        parser.error("supply --base, --cand, positive --top, and finite nonnegative --min-delta")
    try:
        result = compare_reports(args.base, args.cand, args.top, args.min_delta)
        print(json.dumps(result, ensure_ascii=False, allow_nan=False) if args.json else markdown(result))
    except (OSError, ValueError, OverflowError) as exc:
        parser.error(str(exc))


if __name__ == "__main__":
    main()
