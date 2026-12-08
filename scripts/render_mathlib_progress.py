#!/usr/bin/env python3
"""Render Init/Std/Batteries/Mathlib hierarchical coverage progress bars."""

import argparse
import contextlib
import io
import json
import sys
from pathlib import Path
from tempfile import TemporaryDirectory

NS_ORDER = {"Init": 0, "Std": 1, "Batteries": 2, "Mathlib": 3, "Goldbach": 4}
STATUS_FIELD = {"PASS": "passed", "REJECT": "rejected", "OOM_OR_ABORT": "oom_or_abort", "TIMEOUT": "timeouts"}


def render_bar(passed: int, total: int, width: int) -> tuple[float, str]:
    pct = round(passed * 100.0 / total, 2) if total > 0 else 0.0
    filled = min(width, max(0, round(passed * width / total))) if total > 0 else 0
    bar = "\u2588" * filled + "\u2591" * (width - filled)
    return pct, f"{bar} {pct:.1f}%"


def _empty_bucket(name: str) -> dict[str, object]:
    return {"namespace": name, "total": 0, "passed": 0, "rejected": 0, "oom_or_abort": 0, "timeouts": 0, "other": 0}


def _finalize_bucket(bucket: dict[str, object], width: int) -> dict[str, object]:
    pct, bar = render_bar(int(bucket["passed"]), int(bucket["total"]), width)
    return {**bucket, "pass_pct": pct, "bar": bar}


def parse_report(data: object) -> list[dict[str, str]]:
    if not isinstance(data, dict):
        raise ValueError("input JSON root must be an object")
    rows = data["results"] if "results" in data else data.get("modules")
    if not isinstance(rows, list):
        raise ValueError("input JSON must contain a 'results' or 'modules' list")
    parsed: list[dict[str, str]] = []
    for idx, item in enumerate(rows):
        if not isinstance(item, dict):
            raise ValueError(f"entry {idx} must be an object")
        mod, status = item.get("module"), item.get("status")
        if not isinstance(mod, str) or not mod.strip() or not isinstance(status, str) or not status.strip():
            raise ValueError(f"entry {idx} requires non-empty string 'module' and 'status'")
        parsed.append({"module": mod.strip(), "status": status.strip()})
    return parsed


def summarize_progress(rows: list[dict[str, str]], width: int) -> dict[str, object]:
    groups: dict[str, dict[str, object]] = {}
    totals = _empty_bucket("Total")
    for row in rows:
        ns = row["module"].split(".", 1)[0]
        bucket = groups.setdefault(ns, _empty_bucket(ns))
        field = STATUS_FIELD.get(row["status"], "other")
        for target in (bucket, totals):
            target["total"] = int(target["total"]) + 1
            target[field] = int(target[field]) + 1
    ordered = sorted(groups.keys(), key=lambda name: (NS_ORDER.get(name, 99), name))
    namespaces = [_finalize_bucket(groups[name], width) for name in ordered]
    summary = _finalize_bucket(totals, width)
    summary.pop("namespace", None)
    return {"width": width, "summary": summary, "namespaces": namespaces}


def render_markdown(report: dict[str, object]) -> str:
    lines = [
        "| Namespace | Progress | Passed / Total | Rejected | OOM/Abort | Timeout | Other |",
        "| --- | --- | ---: | ---: | ---: | ---: | ---: |",
    ]
    for ns in report["namespaces"]:
        lines.append(
            f"| {ns['namespace']} | `{ns['bar']}` | {ns['passed']}/{ns['total']} | "
            f"{ns['rejected']} | {ns['oom_or_abort']} | {ns['timeouts']} | {ns['other']} |"
        )
    s = report["summary"]
    lines.append(
        f"| **Total** | `{s['bar']}` | **{s['passed']}/{s['total']}** | "
        f"**{s['rejected']}** | **{s['oom_or_abort']}** | **{s['timeouts']}** | **{s['other']}** |"
    )
    return "\n".join(lines)


def self_test() -> None:
    def invoke(*argv: str) -> tuple[int, str]:
        buf = io.StringIO()
        with contextlib.redirect_stdout(buf), contextlib.redirect_stderr(io.StringIO()):
            try:
                return main(list(argv)), buf.getvalue()
            except SystemExit as exc:
                return (exc.code if isinstance(exc.code, int) else 2), buf.getvalue()

    with TemporaryDirectory() as tmp:
        root = Path(tmp).resolve()
        mixed_file, green_file = root / "mixed.json", root / "green.json"
        empty_file, bad_json, bad_schema = root / "empty.json", root / "bad.json", root / "bad_schema.json"
        out_json, out_md = root / "progress.json", root / "progress.md"
        mixed_rows = [
            {"module": "Mathlib.Data.Nat.Prime", "status": "PASS"},
            {"module": "Mathlib.Algebra.Ring.Basic", "status": "PASS"},
            {"module": "Mathlib.Topology.Basic", "status": "OOM_OR_ABORT"},
            {"module": "Mathlib.CategoryTheory.Iso", "status": "TIMEOUT"},
            {"module": "Mathlib.Logic.Basic", "status": "TIMEOUT"},
            {"module": "Batteries.Data.HashMap", "status": "PASS"},
            {"module": "Batteries.Data.RBMap", "status": "REJECT"},
            {"module": "Batteries.Control.Lawful", "status": "DECLINED"},
            {"module": "Init.Prelude", "status": "PASS"},
            {"module": "Init.Core", "status": "PASS"},
        ]
        mixed_file.write_text(json.dumps({"results": mixed_rows}), encoding="utf-8")
        green_file.write_text(json.dumps({"modules": [{"module": "Init.Core", "status": "PASS"}, {"module": "Mathlib.Init", "status": "PASS"}]}), encoding="utf-8")
        empty_file.write_text(json.dumps({"results": []}), encoding="utf-8")
        bad_json.write_text("{not-json", encoding="utf-8")
        bad_schema.write_text(json.dumps({"results": [{"module": "Init.Core"}]}), encoding="utf-8")

        rc, txt = invoke(str(mixed_file), "--json", "-o", str(out_json), "--strict")
        rep = json.loads(out_json.resolve().read_text(encoding="utf-8"))
        assert rc == 1 and rep == json.loads(txt)
        assert rep["summary"] == {"total": 10, "passed": 5, "rejected": 1, "oom_or_abort": 1, "timeouts": 2, "other": 1, "pass_pct": 50.0, "bar": "\u2588" * 10 + "\u2591" * 10 + " 50.0%"}
        by_ns = {item["namespace"]: item for item in rep["namespaces"]}
        assert [item["namespace"] for item in rep["namespaces"]] == ["Init", "Batteries", "Mathlib"]
        assert by_ns["Init"]["passed"] == 2 and by_ns["Init"]["pass_pct"] == 100.0
        assert by_ns["Batteries"]["rejected"] == 1 and by_ns["Batteries"]["other"] == 1
        assert by_ns["Mathlib"]["bar"] == "\u2588" * 8 + "\u2591" * 12 + " 40.0%"

        rc_w, txt_w = invoke(str(mixed_file), "--width", "10", "--json")
        assert rc_w == 0 and {i["namespace"]: i for i in json.loads(txt_w)["namespaces"]}["Mathlib"]["bar"] == "\u2588" * 4 + "\u2591" * 6 + " 40.0%"
        rc_md, md_txt = invoke(str(mixed_file), "-o", str(out_md))
        assert rc_md == 0 and out_md.resolve().read_text(encoding="utf-8").strip() == md_txt.strip()
        assert "| **Total** |" in md_txt and "| Mathlib |" in md_txt
        assert invoke(str(green_file), "--strict")[0] == 0 and invoke(str(empty_file), "--strict")[0] == 1

        for bad in ((), (str(root / "missing.json"),), (str(root),), (str(bad_json),), (str(bad_schema),),
                    (str(mixed_file), "--width", "0"), (str(mixed_file), "-o", str(root / ".." / "x.md")), (str(mixed_file), "-o", str(root))):
            assert invoke(*bad)[0] == 2, bad
    print("self-test passed")


def main(argv: list[str] | None = None) -> int:
    ap = argparse.ArgumentParser(description=__doc__)
    ap.add_argument("input", nargs="?", type=Path, help="bench_init_matrix JSON report path")
    ap.add_argument("--width", type=int, default=20, help="progress bar width (default: 20)")
    ap.add_argument("--json", action="store_true", help="print JSON instead of Markdown")
    ap.add_argument("-o", "--out", type=Path, help="write rendered output to file")
    ap.add_argument("--strict", action="store_true", help="exit 1 unless 100%% of modules PASS")
    ap.add_argument("--self-test", action="store_true", help="run built-in self-tests")
    args = ap.parse_args(argv)
    if args.self_test:
        self_test()
        return 0
    if args.input is None or args.width < 1 or ".." in args.input.parts:
        ap.error("valid input JSON path and --width >= 1 are required")
    in_path = args.input.expanduser().resolve()
    if not in_path.is_file():
        ap.error(f"input file not found: {in_path}")
    if args.out is not None and (".." in args.out.parts or args.out.is_dir() or not args.out.expanduser().resolve().parent.is_dir()):
        ap.error("-o/--out must not contain '..', must not be a directory, and its parent must exist")
    try:
        rows = parse_report(json.loads(in_path.read_text(encoding="utf-8")))
    except (OSError, UnicodeDecodeError, ValueError) as exc:
        ap.error(str(exc))
    report = summarize_progress(rows, args.width)
    rendered = json.dumps(report, ensure_ascii=False, indent=2) if args.json else render_markdown(report)
    if args.out is not None:
        try:
            args.out.expanduser().resolve().write_text(rendered + "\n", encoding="utf-8")
        except OSError as exc:
            ap.error(str(exc))
    print(rendered)
    s = report["summary"]
    return 1 if args.strict and (s["total"] == 0 or s["passed"] != s["total"]) else 0


if __name__ == "__main__":
    if hasattr(sys.stdout, "reconfigure"):
        sys.stdout.reconfigure(encoding="utf-8")
    sys.exit(main())
