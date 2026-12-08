#!/usr/bin/env python3
"""Offline schema and soundness validator for bench_data JSON/JSONL artifacts."""

import argparse
import json
import math
from pathlib import Path
import subprocess
import sys
from tempfile import TemporaryDirectory

REQUIRED_HISTORY_KEYS = ("timestamp", "label", "commit", "arena_238")


def _reject_const(token: str) -> None:
    raise ValueError(f"forbidden non-finite JSON constant: {token}")


def _unique_pairs(pairs: list[tuple[str, object]]) -> dict[str, object]:
    obj: dict[str, object] = {}
    for key, val in pairs:
        if key in obj:
            raise ValueError(f"duplicate JSON key: {key!r}")
        obj[key] = val
    return obj


def _loads(raw: str, strict: bool) -> object:
    return json.loads(raw, parse_constant=_reject_const, object_pairs_hook=_unique_pairs if strict else None)


def _check_budget_numbers(obj: object, prefix: str = "") -> None:
    if isinstance(obj, dict):
        if not obj:
            raise ValueError(f"empty budget object at {prefix or '<root>'}")
        for key, val in obj.items():
            _check_budget_numbers(val, f"{prefix}.{key}" if prefix else str(key))
    elif isinstance(obj, list):
        for idx, val in enumerate(obj):
            _check_budget_numbers(val, f"{prefix}[{idx}]")
    elif isinstance(obj, (int, float)) and not isinstance(obj, bool) and (not math.isfinite(obj) or obj <= 0):
        raise ValueError(f"budget {prefix} must be finite positive number, got {obj!r}")


def _validate_history(text: str, strict: bool) -> None:
    records = 0
    for lineno, line in enumerate(text.splitlines(), 1):
        if not line.strip():
            continue
        records += 1
        row = _loads(line, strict)
        if not isinstance(row, dict):
            raise ValueError(f"line {lineno}: expected JSON object")
        missing = [k for k in REQUIRED_HISTORY_KEYS if k not in row]
        if missing:
            raise ValueError(f"line {lineno}: missing keys {missing}")
        for key in ("timestamp", "label", "commit"):
            if not isinstance(row[key], str) or not row[key].strip():
                raise ValueError(f"line {lineno}: {key} must be non-empty string")
        arena = row["arena_238"]
        if not isinstance(arena, dict) or type(arena.get("bad_unsound")) is not int or arena["bad_unsound"] != 0:
            raise ValueError(f"line {lineno}: arena_238.bad_unsound must be 0")
    if records == 0:
        raise ValueError("history.jsonl has no non-empty records")


def _validate_file(rel: Path, text: str, strict: bool) -> str:
    if rel.as_posix() == "history.jsonl":
        _validate_history(text, strict)
        return "history"
    if len(rel.parts) >= 2 and rel.parts[0] == "budgets" and rel.suffix == ".json":
        data = _loads(text, strict)
        if not isinstance(data, dict) or not data:
            raise ValueError("budget must be a non-empty JSON object")
        _check_budget_numbers(data)
        return "budget"
    if len(rel.parts) >= 2 and rel.parts[0] == "baselines" and rel.suffix == ".json":
        data = _loads(text, strict)
        if not isinstance(data, (dict, list)) or not data:
            raise ValueError("baseline must be a non-empty JSON dict or list")
        if isinstance(data, dict) and "unsound" in data and (not isinstance(data["unsound"], list) or data["unsound"]):
            raise ValueError(f"baseline unsound must be [], got {data['unsound']!r}")
        return "baseline"
    if rel.suffix == ".jsonl":
        for line in text.splitlines():
            if line.strip():
                _loads(line, strict)
    else:
        _loads(text, strict)
    return "generic"


def validate_root(root: Path, strict: bool = False) -> dict[str, object]:
    resolved_root = root.resolve()
    files = sorted(
        (p for p in resolved_root.rglob("*") if p.is_file() and p.suffix in {".json", ".jsonl"}),
        key=lambda p: p.relative_to(resolved_root).as_posix(),
    )
    results, errors = [], []
    passed = failed = 0
    for file_path in files:
        rel = file_path.relative_to(resolved_root)
        rel_posix = rel.as_posix()
        kind = "generic"
        try:
            kind = _validate_file(rel, file_path.resolve().read_text(encoding="utf-8"), strict)
            passed += 1
            results.append({"file": rel_posix, "kind": kind, "status": "PASS", "detail": "ok"})
        except (OSError, UnicodeDecodeError, ValueError) as exc:
            failed += 1
            errors.append({"file": rel_posix, "error": str(exc)})
            results.append({"file": rel_posix, "kind": kind, "status": "FAIL", "detail": str(exc)})
    if not files:
        errors.append({"file": ".", "error": "no *.json or *.jsonl files found"})
    ok = len(files) > 0 and failed == 0 and not errors
    return {"root": str(resolved_root), "checked_files": len(files), "passed": passed,
            "failed": failed, "errors": errors, "ok": ok, "results": results}


def render_markdown(report: dict[str, object]) -> str:
    state = "PASS" if report["ok"] else "FAIL"
    lines = [f"Bench data validation: {state} (checked_files={report['checked_files']}, "
             f"passed={report['passed']}, failed={report['failed']}, ok={report['ok']})",
             "", "| File | Kind | Status | Detail |", "|---|---|---|---|"]
    for row in report["results"]:
        detail = row["detail"].replace("\n", " ").replace("|", "\\|")
        lines.append(f"| {row['file']} | {row['kind']} | {row['status']} | {detail} |")
    if not report["results"] and report["errors"]:
        lines.append(f"| . | root | FAIL | {report['errors'][0]['error']} |")
    return "\n".join(lines)


def _run_cli(*cli_args: str) -> subprocess.CompletedProcess[str]:
    return subprocess.run([sys.executable, str(Path(__file__).resolve()), *cli_args],
                          shell=False, capture_output=True, text=True, errors="replace")


def self_test() -> None:
    with TemporaryDirectory() as tmp:
        root = Path(tmp).resolve()
        (root / "budgets").mkdir()
        (root / "baselines").mkdir()
        h, b, a = (root / "history.jsonl").resolve(), (root / "budgets" / "b.json").resolve(), (root / "baselines" / "a.json").resolve()
        valid_row = '{"timestamp":"2026-12-08T00:00:00Z","label":"ok","commit":"abc","arena_238":{"bad_unsound":0}}\n'
        h.write_text(valid_row, encoding="utf-8")
        b.write_text('{"max_wall_s": 10.5, "per_case": {"c1": 2.0}}', encoding="utf-8")
        a.write_text('{"summary": {"total": 1}, "unsound": []}', encoding="utf-8")

        r_ok = _run_cli("--root", str(root), "--strict", "--json")
        assert r_ok.returncode == 0 and json.loads(r_ok.stdout)["ok"] is True, r_ok.stdout
        r_md = _run_cli("--root", str(root))
        assert r_md.returncode == 0 and "| File | Kind | Status | Detail |" in r_md.stdout

        for bad_a in ("{bad json", '{"unsound": ["bad_case"]}'):
            a.write_text(bad_a, encoding="utf-8")
            assert _run_cli("--root", str(root), "--json").returncode == 1
        a.write_text('{"summary": {"total": 1}, "unsound": []}', encoding="utf-8")

        for bad_b in ('{"max_wall_s": NaN}', '{"max_wall_s": Infinity}', '{"max_wall_s": -1}'):
            b.write_text(bad_b, encoding="utf-8")
            assert _run_cli("--root", str(root)).returncode == 1
        b.write_text('{"max_wall_s": 10.5}', encoding="utf-8")
        h.write_text(valid_row.replace('"bad_unsound":0', '"bad_unsound":1'), encoding="utf-8")
        r_uns = _run_cli("--root", str(root), "--json")
        assert r_uns.returncode == 1 and json.loads(r_uns.stdout)["failed"] == 1
        assert _run_cli("--root", str(root / "missing")).returncode == 2
    repo_bench = Path(__file__).resolve().parents[1] / "bench_data"
    if repo_bench.is_dir():
        r_real = _run_cli("--root", str(repo_bench), "--strict", "--json")
        assert r_real.returncode == 0 and json.loads(r_real.stdout)["ok"] is True, r_real.stdout
    print("Self-test passed")


def main() -> int:
    ap = argparse.ArgumentParser(description=__doc__)
    ap.add_argument("--root", type=Path, default=Path("bench_data"), help="bench_data directory")
    ap.add_argument("--json", action="store_true", help="output JSON summary")
    ap.add_argument("--strict", action="store_true", help="enable strict duplicate-key checks")
    ap.add_argument("--self-test", action="store_true", help="run built-in self-tests")
    args = ap.parse_args()
    if args.self_test:
        self_test()
        return 0
    resolved_root = args.root.resolve()
    if not resolved_root.is_dir():
        print(f"error: root directory not found: {resolved_root}", file=sys.stderr)
        return 2
    report = validate_root(resolved_root, strict=args.strict)
    print(json.dumps(report, ensure_ascii=False, indent=2) if args.json else render_markdown(report))
    return 0 if report["ok"] else 1


if __name__ == "__main__":
    sys.exit(main())
