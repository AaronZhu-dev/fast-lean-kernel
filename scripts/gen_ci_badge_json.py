#!/usr/bin/env python3
"""Generate shields.io Endpoint Badge JSON files from CI and benchmark reports."""
import argparse, json, math, subprocess, sys
from pathlib import Path
from tempfile import TemporaryDirectory


def _badge(label: str, message: str, color: str) -> dict[str, object]:
    return {"schemaVersion": 1, "label": label, "message": message, "color": color}


def _load_json(path: Path, what: str) -> dict[str, object]:
    resolved = path.resolve()
    if not resolved.is_file():
        raise ValueError(f"{what}: file not found: {path}")
    try:
        data = json.loads(resolved.read_text(encoding="utf-8-sig"))
    except (OSError, json.JSONDecodeError) as exc:
        raise ValueError(f"{what}: invalid JSON ({exc})") from exc
    if not isinstance(data, dict):
        raise ValueError(f"{what}: expected a JSON object")
    return data


def _pos_num(value: object, what: str) -> float:
    if type(value) not in (int, float) or not math.isfinite(value) or value <= 0:
        raise ValueError(f"{what} must be a finite positive number")
    return float(value)


def _nonneg_int(value: object, what: str) -> int:
    if type(value) is not int or value < 0:
        raise ValueError(f"{what} must be a non-negative integer")
    return value


def arena_badge(data: dict[str, object]) -> dict[str, object]:
    summary, unsound = data.get("summary"), data.get("unsound")
    if not isinstance(summary, dict) or not isinstance(unsound, list):
        raise ValueError("arena: expected 'summary' object and 'unsound' list")
    bad = summary.get("bad")
    if not isinstance(bad, dict) or not bad or not all(isinstance(k, str) and type(v) is int and v >= 0 for k, v in bad.items()):
        raise ValueError("arena: summary.bad must map status to non-negative int")
    bad_total = sum(bad.values())
    if bad_total <= 0:
        raise ValueError("arena: summary.bad has zero total cases")
    bad_pass, unsound_n = bad.get("PASS", 0), max(len(unsound), bad.get("UNSOUND_FALSE_ACCEPT", 0))
    ok = unsound_n == 0 and bad_pass == bad_total
    return _badge("soundness", f"{bad_pass}/{bad_total} bad ({unsound_n} unsound)", "brightgreen" if ok else "red")


def _index_runs(data: dict[str, object], what: str) -> tuple[str, dict[str, tuple[float, bool]]]:
    runs, kernel = data.get("runs"), data.get("kernel") or ""
    if not isinstance(runs, list) or not isinstance(kernel, str):
        raise ValueError(f"{what}: expected 'runs' list and string 'kernel'")
    indexed: dict[str, tuple[float, bool]] = {}
    for i, run in enumerate(runs):
        if not isinstance(run, dict) or not isinstance(run.get("module"), str) or not run["module"].strip():
            raise ValueError(f"{what}: runs[{i}] missing non-empty 'module'")
        if not isinstance(run.get("ok"), bool):
            raise ValueError(f"{what}: runs[{i}] missing boolean 'ok'")
        indexed[run["module"]] = (_pos_num(run.get("wall_s"), f"{what}: runs[{i}].wall_s"), run["ok"])
    return kernel, indexed


def olean_pk_badge(pk_data: dict[str, object], leck_data: dict[str, object] | None) -> dict[str, object]:
    if "total" in pk_data and leck_data is None:
        total = pk_data.get("total")
        if not isinstance(total, dict):
            raise ValueError("olean-pk: 'total' must be an object")
        speedup, ok = _pos_num(total.get("speedup"), "olean-pk: total.speedup"), total.get("ok", True)
        leck_name = pk_data.get("leck") or "leanchecker"
        if not isinstance(ok, bool) or not isinstance(leck_name, str):
            raise ValueError("olean-pk: invalid 'total.ok' or 'leck'")
    elif "runs" in pk_data and leck_data is not None:
        _, ours_runs = _index_runs(pk_data, "olean-pk")
        leck_kernel, leck_runs = _index_runs(leck_data, "leck")
        common = sorted(set(ours_runs) & set(leck_runs))
        if not common:
            raise ValueError("olean-pk: no common modules with --leck")
        speedup = sum(leck_runs[m][0] for m in common) / sum(ours_runs[m][0] for m in common)
        ok = all(ours_runs[m][1] and leck_runs[m][1] for m in common)
        leck_name = leck_kernel or "leanchecker"
    else:
        raise ValueError("olean-pk: provide render_olean_vs_leck.py --json, or olean_suite with --leck")
    color = "red" if (not ok or speedup < 1.0) else "brightgreen" if speedup >= 5.0 else "green" if speedup >= 2.0 else "yellow"
    return _badge(".olean speedup", f"{speedup:.2f}x vs {leck_name}", color)


def selftest_badge(data: dict[str, object]) -> dict[str, object]:
    passed, failed = _nonneg_int(data.get("passed"), "selftest.passed"), _nonneg_int(data.get("failed"), "selftest.failed")
    total, ok_flag = passed + failed, data.get("ok", True)
    if total <= 0 or not isinstance(ok_flag, bool):
        raise ValueError("selftest: total must be > 0 and 'ok' boolean")
    ok = failed == 0 and ok_flag
    msg = f"{passed}/{total} PASS" if failed == 0 else f"{passed}/{total} FAIL ({failed} failed)"
    return _badge("scripts selftest", msg, "brightgreen" if ok else "red")


def _run_cli(args: list[str]) -> subprocess.CompletedProcess[str]:
    return subprocess.run([sys.executable, str(Path(__file__).resolve()), *args], shell=False, capture_output=True, text=True, errors="replace")


def self_test() -> None:
    with TemporaryDirectory() as tmp:
        d = Path(tmp).resolve()
        out_dir = d / "badges"
        def _w(name: str, text: str) -> str:
            p = (d / name).resolve()
            p.write_text(text, encoding="utf-8")
            return str(p)
        arena_ok = _w("a_ok.json", json.dumps({"summary": {"bad": {"PASS": 98}, "good": {"PASS": 140}}, "unsound": []}))
        arena_bad = _w("a_bad.json", json.dumps({"summary": {"bad": {"PASS": 97, "UNSOUND_FALSE_ACCEPT": 1}}, "unsound": ["bad/x.ndjson"]}))
        pk_hi = _w("pk_hi.json", json.dumps({"leck": "leanchecker", "total": {"speedup": 9.92, "ok": True}}))
        pk_mid = _w("pk_mid.json", json.dumps({"leck": "leanchecker", "total": {"speedup": 2.5, "ok": True}}))
        pk_low = _w("pk_low.json", json.dumps({"leck": "leanchecker", "total": {"speedup": 0.8, "ok": True}}))
        st_ok = _w("st_ok.json", json.dumps({"ok": True, "passed": 58, "failed": 0}))
        st_bad = _w("st_bad.json", json.dumps({"ok": False, "passed": 56, "failed": 2}))
        bad_json = _w("corrupt.json", "{bad")

        r = _run_cli(["--arena", arena_ok, "--olean-pk", pk_hi, "--selftest", st_ok, "--out-dir", str(out_dir), "--json"])
        assert r.returncode == 0, r.stderr
        data = json.loads(r.stdout)
        assert set(data) == {"soundness", "olean_speedup", "scripts_selftest"}
        for name in ("soundness", "olean_speedup", "scripts_selftest"):
            disk = json.loads((out_dir / f"{name}.json").resolve().read_text(encoding="utf-8"))
            assert disk == data[name] and disk["schemaVersion"] == 1 and disk["color"] == "brightgreen"
        assert data["soundness"]["message"] == "98/98 bad (0 unsound)"
        assert data["olean_speedup"]["message"] == "9.92x vs leanchecker"
        assert data["scripts_selftest"]["message"] == "58/58 PASS"
        assert json.loads(_run_cli(["--olean-pk", pk_mid, "--json"]).stdout)["olean_speedup"]["color"] == "green"
        assert json.loads(_run_cli(["--olean-pk", pk_low, "--json"]).stdout)["olean_speedup"]["color"] == "red"
        red = json.loads(_run_cli(["--arena", arena_bad, "--selftest", st_bad, "--json"]).stdout)
        assert red["soundness"]["color"] == "red" and red["scripts_selftest"]["color"] == "red"
        assert _run_cli([]).returncode == 2 and _run_cli(["--arena", bad_json]).returncode == 2
        assert _run_cli(["--arena", str(d / "missing.json")]).returncode == 2

    repo_root = Path(__file__).resolve().parent.parent
    real_arena = (repo_root / "bench_data" / "baselines" / "m4_wave1_48c_arena238.json").resolve()
    assert real_arena.is_file(), f"missing baseline: {real_arena}"
    real_res = _run_cli(["--arena", str(real_arena), "--json"])
    assert real_res.returncode == 0 and json.loads(real_res.stdout)["soundness"] == _badge("soundness", "98/98 bad (0 unsound)", "brightgreen")
    real_suite = (repo_root / "bench_data" / "baselines" / "m4_wave1_48c_olean_suite.json").resolve()
    real_leck = (repo_root / "bench_data" / "baselines" / "m4_infra_48c_leck_fresh.json").resolve()
    if real_suite.is_file() and real_leck.is_file():
        pk_res = _run_cli(["--olean-pk", str(real_suite), "--leck", str(real_leck), "--json"])
        assert pk_res.returncode == 0 and json.loads(pk_res.stdout)["olean_speedup"]["message"] == "9.92x vs leanchecker"
    print("Self-test passed")


def main(argv: list[str] | None = None) -> int:
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--arena", type=Path, help="Arena JSON report path")
    parser.add_argument("--olean-pk", type=Path, help="render_olean_vs_leck.py --json or olean_suite JSON path")
    parser.add_argument("--leck", type=Path, help="leanchecker runs JSON path when --olean-pk is olean_suite")
    parser.add_argument("--selftest", type=Path, help="run_scripts_selftest.py --json report path")
    parser.add_argument("--out-dir", type=Path, help="directory to write <name>.json badge files")
    parser.add_argument("--json", action="store_true", help="print summary dict as JSON")
    parser.add_argument("--self-test", action="store_true", help="run built-in self-tests")
    args = parser.parse_args(argv)
    if args.self_test:
        self_test()
        return 0
    if args.arena is None and args.olean_pk is None and args.selftest is None:
        parser.error("provide at least one of --arena, --olean-pk, --selftest")
    if args.leck is not None and args.olean_pk is None:
        parser.error("--leck requires --olean-pk")
    try:
        badges: dict[str, dict[str, object]] = {}
        if args.arena is not None:
            badges["soundness"] = arena_badge(_load_json(args.arena, "arena"))
        if args.olean_pk is not None:
            badges["olean_speedup"] = olean_pk_badge(_load_json(args.olean_pk, "olean-pk"), _load_json(args.leck, "leck") if args.leck else None)
        if args.selftest is not None:
            badges["scripts_selftest"] = selftest_badge(_load_json(args.selftest, "selftest"))
        if args.out_dir is not None:
            out_dir = args.out_dir.resolve()
            if out_dir.exists() and not out_dir.is_dir():
                raise ValueError(f"--out-dir is not a directory: {args.out_dir}")
            out_dir.mkdir(parents=True, exist_ok=True)
            for name, badge in badges.items():
                (out_dir / f"{name}.json").resolve().write_text(json.dumps(badge, ensure_ascii=False, indent=2) + "\n", encoding="utf-8")
    except (OSError, ValueError) as exc:
        parser.error(str(exc))
    print(json.dumps(badges, ensure_ascii=False, indent=2) if args.json else "\n".join(f"{k}: {v['message']} [{v['color']}]" for k, v in badges.items()))
    return 0


if __name__ == "__main__":
    if hasattr(sys.stdout, "reconfigure"):
        sys.stdout.reconfigure(encoding="utf-8")
    sys.exit(main())
