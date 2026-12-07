#!/usr/bin/env python3
"""Automated Lean Kernel Arena local scoreboard runner.
Runs 98 bad/ + 140 good/ tests, enforces 0 false accepts, and reports wall time & summary.
"""
import argparse, concurrent.futures, json, os, subprocess, sys, time
from pathlib import Path

def run_one(bin_path: str, file_path: Path, expected: str, timeout_s: int):
    t0 = time.perf_counter()
    try:
        p = subprocess.run(
            [bin_path, str(file_path)],
            stdout=subprocess.DEVNULL,
            stderr=subprocess.PIPE,
            timeout=timeout_s,
        )
        dt = time.perf_counter() - t0
        rc = p.returncode
        err = p.stderr.decode("utf-8", errors="replace").strip().splitlines()[:2]
    except subprocess.TimeoutExpired:
        return (expected, str(file_path), "TIMEOUT", -1, timeout_s, ["timeout"])
    if expected == "bad":
        if rc == 1: status = "PASS"
        elif rc == 0: status = "UNSOUND_FALSE_ACCEPT"
        elif rc == 2: status = "DECLINED"
        else: status = f"CRASH({rc})"
    else:
        if rc == 0: status = "PASS"
        elif rc == 1: status = "FALSE_REJECT"
        elif rc == 2: status = "DECLINED"
        else: status = f"CRASH({rc})"
    return (expected, str(file_path), status, rc, dt, err)

def main():
    ap = argparse.ArgumentParser()
    ap.add_argument("--bin", default="./target/release/fast-lean-kernel")
    ap.add_argument("--tests", default=os.path.expanduser("~/arena-assets"))
    ap.add_argument("--jobs", type=int, default=min(16, os.cpu_count() or 4))
    ap.add_argument("--timeout", type=int, default=30)
    ap.add_argument("--quick", action="store_true", help="Only run first 10 bad + 10 good")
    ap.add_argument("--out-json", default="")
    args = ap.parse_args()

    root = Path(args.tests)
    bad_files = sorted(root.glob("bad/**/*.ndjson"))
    good_files = sorted(root.glob("good/**/*.ndjson"))
    if args.quick:
        bad_files = bad_files[:10]
        good_files = good_files[:10]

    tasks = [("bad", f) for f in bad_files] + [("good", f) for f in good_files]
    t_start = time.perf_counter()
    results = []
    with concurrent.futures.ThreadPoolExecutor(max_workers=args.jobs) as ex:
        futs = [ex.submit(run_one, args.bin, f, exp, args.timeout) for exp, f in tasks]
        for fut in concurrent.futures.as_completed(futs):
            results.append(fut.result())
    wall = time.perf_counter() - t_start

    summary = {"bad": {}, "good": {}, "total_wall_s": round(wall, 3), "total_tests": len(tasks)}
    unsound = []
    false_rej = []
    crashes = []
    for exp, fp, st, rc, dt, err in results:
        summary[exp][st] = summary[exp].get(st, 0) + 1
        if st == "UNSOUND_FALSE_ACCEPT":
            unsound.append(fp)
        elif st == "FALSE_REJECT":
            false_rej.append((fp, err))
        elif st.startswith("CRASH") or st == "TIMEOUT":
            crashes.append((fp, st, err))

    print(f"=== Arena Local Bench ({len(tasks)} tests in {wall:.2f}s, jobs={args.jobs}) ===")
    print(f"  BAD  ({len(bad_files):3d}): {summary['bad']}")
    print(f"  GOOD ({len(good_files):3d}): {summary['good']}")
    if unsound:
        print(f"  [!!! P0 SOUNDNESS ALERT !!!] {len(unsound)} false accepts:")
        for u in unsound[:10]:
            print(f"    - {u}")
    if false_rej:
        print(f"  [FALSE REJECTS] {len(false_rej)} (first 5):")
        for fp, err in false_rej[:5]:
            print(f"    - {fp}: {err}")
    if crashes:
        print(f"  [CRASHES/TIMEOUTS] {len(crashes)} (first 5):")
        for fp, st, err in crashes[:5]:
            print(f"    - {fp} [{st}]: {err}")

    if args.out_json:
        Path(args.out_json).write_text(json.dumps({"summary": summary, "unsound": unsound}, indent=2))

    # Exit non-zero ONLY if unsound false accepts or crashes occurred
    if unsound or crashes:
        sys.exit(1)

if __name__ == "__main__":
    main()
