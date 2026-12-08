#!/usr/bin/env python3
"""End-to-end Data Flywheel orchestrator for fast-lean-kernel.

Pipeline stages (all executed with shell=False):
  1. Hygiene gate        (audit_repo_hygiene.py --strict, unless --skip-hygiene)
  2. Arena soundness     (run_arena_bench.py; hard fail exit 1 if unsound or rc != 0)
  3. Latency profiling   (profile_slowest.py --top 20 --json -> <out>/profile.json)
  4. Optional gates      (bench_diff.py if --baseline-arena; check_perf_budget.py if --budget)
  5. Release card        (render_release_card.py -> <out>/release_card.md)
  6. Optional history    (update_bench_history.py if present and --history/--doc set)

Exit status: 0 = all executed stages ok, 1 = gate/pipeline failure, 2 = invalid args or paths.
"""

import argparse
import json
import math
import os
from pathlib import Path
import shutil
import subprocess
import sys
from tempfile import TemporaryDirectory
import time

SCRIPTS_DIR = Path(__file__).resolve().parent
REPO_ROOT = SCRIPTS_DIR.parent
BUDGET_KEYS = frozenset(
    {"max_total_wall_s", "max_p90_ms", "max_p99_ms", "max_case_ms", "per_case_max_ms"}
)
STAGE_ORDER = (
    "hygiene",
    "arena",
    "profile",
    "bench_diff",
    "budget_check",
    "release_card",
    "history",
)


def read_json(path: Path) -> object:
    """Read and decode a JSON file via a resolved Path."""
    return json.loads(path.resolve().read_text(encoding="utf-8-sig"))


def write_text_file(path: Path, text: str) -> Path:
    """Write UTF-8 text via a resolved Path and return the resolved Path."""
    resolved = path.resolve()
    resolved.write_text(text, encoding="utf-8")
    return resolved


def write_json(path: Path, payload: object) -> Path:
    """Serialize payload as indented UTF-8 JSON via a resolved Path."""
    return write_text_file(path, json.dumps(payload, indent=2, ensure_ascii=False) + "\n")


def parse_json_text(text: str) -> object | None:
    """Decode JSON text, returning None if malformed."""
    try:
        return json.loads(text)
    except ValueError:
        return None


def first_err_line(stderr: str, stdout: str = "") -> str:
    """Extract a concise single-line diagnostic from process output."""
    for blob in (stderr, stdout):
        for line in blob.splitlines():
            stripped = line.strip()
            if stripped:
                return stripped
    return "no diagnostic output"


def run_cmd(cmd: list[str], cwd: Path | None = None) -> tuple[int, str, str, float]:
    """Execute a subprocess without a shell and return (rc, stdout, stderr, wall_s)."""
    started = time.perf_counter()
    proc = subprocess.run(
        cmd,
        shell=False,
        cwd=str(cwd) if cwd is not None else None,
        capture_output=True,
        text=True,
        encoding="utf-8",
        errors="replace",
    )
    return proc.returncode, proc.stdout, proc.stderr, round(time.perf_counter() - started, 4)


def resolve_git_commit() -> str:
    """Return short HEAD commit SHA if inside git repo, else 'unknown'."""
    rc, out, _err, _wall = run_cmd(["git", "-C", str(REPO_ROOT), "rev-parse", "--short", "HEAD"])
    return out.strip() if rc == 0 and out.strip() else "unknown"


def format_timeout(timeout_s: float) -> str:
    """Format timeout so integer seconds match int-only and float CLI parsers."""
    return str(int(timeout_s)) if timeout_s.is_integer() else str(timeout_s)


def has_arena_cases(tests_dir: Path) -> bool:
    """Return True if tests_dir has at least one .ndjson file under bad/ or good/."""
    for group in ("bad", "good"):
        sub = tests_dir / group
        if sub.is_dir() and any(p.is_file() for p in sub.rglob("*.ndjson")):
            return True
    return False


def validate_json_input(
    parser: argparse.ArgumentParser, path: Path | None, flag: str, check_fn, schema_msg: str
) -> Path | None:
    """Validate an optional JSON file argument and return its resolved Path."""
    if path is None:
        return None
    resolved = path.resolve()
    if not resolved.is_file():
        parser.error(f"{flag} file not found: {path}")
    try:
        data = read_json(resolved)
    except (OSError, ValueError) as exc:
        parser.error(f"invalid {flag} JSON: {exc}")
    if not check_fn(data):
        parser.error(schema_msg)
    return resolved


def validate_args(parser: argparse.ArgumentParser, args: argparse.Namespace) -> dict:
    """Validate CLI arguments and paths (exits 2 via parser.error on invalid inputs)."""
    if not args.bin or not args.bin.strip() or args.tests is None or args.out_dir is None:
        parser.error("--bin, --tests, and --out-dir are required")
    if args.jobs < 1 or not math.isfinite(args.timeout) or args.timeout <= 0:
        parser.error("--jobs must be >= 1 and --timeout a finite positive number")
    if args.label is not None and not args.label.strip():
        parser.error("--label must not be empty")
    if args.commit is not None and not args.commit.strip():
        parser.error("--commit must not be empty")
    if not str(args.out_dir).strip() or ".." in args.out_dir.parts:
        parser.error("--out-dir must not be empty or contain '..'")
    if args.out_dir.exists() and not args.out_dir.is_dir():
        parser.error("--out-dir must be a directory path, not an existing file")

    checker = shutil.which(os.path.expanduser(args.bin))
    if checker is None or not Path(checker).is_file():
        parser.error(f"checker executable not found: {args.bin}")
    bin_path = os.path.abspath(checker)

    tests_raw = Path(os.path.expanduser(str(args.tests)))
    if not tests_raw.is_dir() or not has_arena_cases(tests_raw):
        parser.error(f"--tests must be a directory with .ndjson cases under bad/ or good/: {args.tests}")
    tests_dir = tests_raw.resolve()

    baseline_path = validate_json_input(
        parser,
        args.baseline_arena,
        "--baseline-arena",
        lambda d: isinstance(d, dict) and isinstance(d.get("summary"), dict) and isinstance(d.get("unsound"), list),
        "--baseline-arena must be a run_arena_bench.py JSON object",
    )
    budget_path = validate_json_input(
        parser,
        args.budget,
        "--budget",
        lambda d: isinstance(d, dict) and set(d) <= BUDGET_KEYS,
        "--budget must be a JSON object with valid budget keys",
    )

    if (args.history is None) != (args.doc is None):
        parser.error("--history and --doc must be provided together")
    history_path = None
    doc_path = None
    if args.history is not None and args.doc is not None:
        for flag, path in (("--history", args.history), ("--doc", args.doc)):
            if not str(path).strip() or ".." in path.parts:
                parser.error(f"{flag} must not be empty or contain '..'")
            if path.exists() and path.is_dir():
                parser.error(f"{flag} must be a file path, not a directory: {path}")
        history_path = args.history.resolve()
        doc_path = args.doc.resolve()

    try:
        args.out_dir.mkdir(parents=True, exist_ok=True)
    except OSError as exc:
        parser.error(f"cannot create --out-dir {args.out_dir}: {exc}")

    return {
        "bin": bin_path,
        "tests": tests_dir,
        "out_dir": args.out_dir.resolve(),
        "label": args.label.strip() if args.label is not None else None,
        "commit": args.commit.strip() if args.commit is not None else None,
        "jobs": args.jobs,
        "timeout": args.timeout,
        "quick": args.quick,
        "baseline_arena": baseline_path,
        "budget": budget_path,
        "history": history_path,
        "doc": doc_path,
        "skip_hygiene": args.skip_hygiene,
    }


def skipped_stage(reason: str) -> tuple[dict, float]:
    """Build a uniform skipped stage record and zero timing."""
    return {"status": "skipped", "ok": None, "reason": reason}, 0.0


def mark_remaining_skipped(stages: dict, timings: dict, from_index: int, reason: str) -> None:
    """Populate remaining stages as skipped after an earlier hard gate failure."""
    for name in STAGE_ORDER[from_index:]:
        stages[name], timings[f"{name}_s"] = skipped_stage(reason)


def stage_hygiene(cfg: dict, out_path: Path) -> tuple[dict, float, str | None, bool]:
    """Run Stage 1 repository hygiene audit unless skipped."""
    if cfg["skip_hygiene"]:
        record, wall = skipped_stage("--skip-hygiene")
        return record, wall, None, False
    cmd = [
        sys.executable,
        str(SCRIPTS_DIR / "audit_repo_hygiene.py"),
        "--root",
        str(REPO_ROOT),
        "--strict",
        "--json",
    ]
    rc, out, err, wall = run_cmd(cmd)
    report = parse_json_text(out)
    saved = None
    if isinstance(report, dict):
        write_json(out_path, report)
        saved = str(out_path)
    passed = rc == 0 and isinstance(report, dict) and report.get("ok") is True
    record = {"status": "passed" if passed else "failed", "ok": passed, "exit_code": rc, "wall_s": wall, "path": saved}
    if not passed:
        record["error"] = first_err_line(err, out)
    return record, wall, saved, rc == 2


def stage_arena(cfg: dict, arena_json: Path) -> tuple[dict, float, str | None]:
    """Run Stage 2 Arena soundness gate; fails hard if unsound or rc != 0."""
    cmd = [
        sys.executable,
        str(SCRIPTS_DIR / "run_arena_bench.py"),
        "--bin",
        cfg["bin"],
        "--tests",
        str(cfg["tests"]),
        "--jobs",
        str(cfg["jobs"]),
        "--timeout",
        format_timeout(cfg["timeout"]),
        *(["--quick"] if cfg["quick"] else []),
        "--out-json",
        str(arena_json),
    ]
    rc, out, err, wall = run_cmd(cmd)
    arena_data = None
    saved = None
    if arena_json.is_file():
        try:
            parsed = read_json(arena_json)
            if isinstance(parsed, dict):
                arena_data = parsed
                saved = str(arena_json)
        except (OSError, ValueError):
            arena_data = None
    unsound = arena_data.get("unsound", []) if isinstance(arena_data, dict) else []
    summary_block = arena_data.get("summary", {}) if isinstance(arena_data, dict) else {}
    bad_counts = summary_block.get("bad", {}) if isinstance(summary_block, dict) else {}
    good_counts = summary_block.get("good", {}) if isinstance(summary_block, dict) else {}
    false_accepts = max(len(unsound), bad_counts.get("UNSOUND_FALSE_ACCEPT", 0))
    passed = rc == 0 and arena_data is not None and not unsound and false_accepts == 0
    record = {
        "status": "passed" if passed else "failed",
        "ok": passed,
        "exit_code": rc,
        "wall_s": wall,
        "path": saved,
        "total_tests": summary_block.get("total_tests"),
        "bad": bad_counts,
        "good": good_counts,
        "unsound": unsound if not passed else [],
    }
    if not passed:
        record["error"] = "unsound false accept detected" if false_accepts > 0 else first_err_line(err, out)
    return record, wall, saved


def stage_profile(cfg: dict, profile_json: Path) -> tuple[dict, float, str | None, bool, bool]:
    """Run Stage 3 latency profiling and save profile.json."""
    cmd = [
        sys.executable,
        str(SCRIPTS_DIR / "profile_slowest.py"),
        "--bin",
        cfg["bin"],
        "--tests",
        str(cfg["tests"]),
        "--jobs",
        str(cfg["jobs"]),
        "--timeout",
        format_timeout(cfg["timeout"]),
        "--top",
        "20",
        "--json",
    ]
    rc, out, err, wall = run_cmd(cmd)
    profile_data = parse_json_text(out)
    saved = None
    if isinstance(profile_data, dict) and isinstance(profile_data.get("cases"), list):
        write_json(profile_json, profile_data)
        saved = str(profile_json)
    else:
        profile_data = None
    passed = rc == 0 and profile_data is not None
    record: dict = {
        "status": "passed" if passed else "failed",
        "ok": passed,
        "exit_code": rc,
        "wall_s": wall,
        "path": saved,
    }
    if passed:
        record["total_tests"] = profile_data.get("total_tests")
        record["latency_s"] = profile_data.get("latency_s")
        record["status_counts"] = profile_data.get("status_counts")
        return record, wall, saved, False, False

    record["error"] = first_err_line(err, out)
    status_counts = profile_data.get("status_counts", {}) if profile_data else {}
    abort = profile_data is None or status_counts.get("UNSOUND_FALSE_ACCEPT", 0) > 0
    return record, wall, saved, rc == 2 and profile_data is None, abort


def stage_json_gate(
    cmd: list[str], out_path: Path, pass_check, extra_fields: tuple[str, ...]
) -> tuple[dict, float, str | None, bool]:
    """Run an optional JSON-emitting gate script and capture its verdict."""
    rc, out, err, wall = run_cmd(cmd)
    data = parse_json_text(out)
    saved = None
    if isinstance(data, dict):
        write_json(out_path, data)
        saved = str(out_path)
    passed = rc == 0 and isinstance(data, dict) and pass_check(data)
    record: dict = {
        "status": "passed" if passed else "failed",
        "ok": passed,
        "exit_code": rc,
        "wall_s": wall,
        "path": saved,
    }
    for key in extra_fields:
        if isinstance(data, dict) and key in data:
            record[key] = data[key]
    if not passed:
        record["error"] = first_err_line(err, out)
    return record, wall, saved, rc == 2


def stage_release_card(cfg: dict, arena_json: Path, profile_json: Path, card_md: Path) -> tuple[dict, float, str | None, bool]:
    """Run Stage 5 release card renderer and write release_card.md."""
    cmd = [
        sys.executable,
        str(SCRIPTS_DIR / "render_release_card.py"),
        "--arena",
        str(arena_json),
        "--profile",
        str(profile_json),
        *(["--title", cfg["label"]] if cfg["label"] is not None else []),
        *(["--commit", cfg["commit"]] if cfg["commit"] is not None else []),
    ]
    rc, out, err, wall = run_cmd(cmd)
    if rc == 0 and out.strip():
        write_text_file(card_md, out.rstrip("\n") + "\n")
        saved = str(card_md)
        return {"status": "passed", "ok": True, "exit_code": rc, "wall_s": wall, "path": saved}, wall, saved, False
    return {
        "status": "failed",
        "ok": False,
        "exit_code": rc,
        "wall_s": wall,
        "path": None,
        "error": first_err_line(err, out),
    }, wall, None, rc == 2


def stage_history(cfg: dict, arena_json: Path, profile_json: Path, ok: bool) -> tuple[dict, float]:
    """Run Stage 6 optional benchmark history append if script and paths exist."""
    history_script = SCRIPTS_DIR / "update_bench_history.py"
    if not ok:
        return skipped_stage("skipped due to prior stage failure")
    if cfg["history"] is None or cfg["doc"] is None:
        return skipped_stage("--history/--doc not provided")
    if not history_script.is_file():
        return skipped_stage("update_bench_history.py not found")
    label = cfg["label"] or "flywheel"
    commit = cfg["commit"] or resolve_git_commit()
    cmd = [
        sys.executable,
        str(history_script),
        "--arena",
        str(arena_json),
        "--profile",
        str(profile_json),
        "--history",
        str(cfg["history"]),
        "--doc",
        str(cfg["doc"]),
        "--label",
        label,
        "--commit",
        commit,
    ]
    rc, out, err, wall = run_cmd(cmd)
    if rc == 0:
        return {
            "status": "passed",
            "ok": True,
            "exit_code": rc,
            "wall_s": wall,
            "history": str(cfg["history"]),
            "doc": str(cfg["doc"]),
        }, wall
    return {
        "status": "failed",
        "ok": False,
        "exit_code": rc,
        "wall_s": wall,
        "error": first_err_line(err, out),
    }, wall


def run_pipeline(cfg: dict) -> tuple[dict, int]:
    """Execute the 6-stage Data Flywheel pipeline and write flywheel_summary.json."""
    total_started = time.perf_counter()
    out_dir = cfg["out_dir"]
    summary_path = (out_dir / "flywheel_summary.json").resolve()
    arena_json = (out_dir / "arena.json").resolve()
    profile_json = (out_dir / "profile.json").resolve()
    hygiene_json = (out_dir / "hygiene.json").resolve()
    diff_json = (out_dir / "bench_diff.json").resolve()
    budget_json = (out_dir / "budget_check.json").resolve()
    release_card_md = (out_dir / "release_card.md").resolve()

    paths: dict[str, str | None] = {
        "out_dir": str(out_dir),
        "summary": str(summary_path),
        "hygiene": None,
        "arena": None,
        "profile": None,
        "bench_diff": None,
        "budget_check": None,
        "release_card": None,
        "history": None,
        "doc": None,
    }
    stages: dict[str, dict] = {}
    timings: dict[str, float] = {}
    ok = True
    schema_error = False

    # Stage 1: Hygiene gate
    stages["hygiene"], timings["hygiene_s"], paths["hygiene"], hygiene_err = stage_hygiene(cfg, hygiene_json)
    if stages["hygiene"]["status"] == "failed":
        ok = False
        schema_error = schema_error or hygiene_err
        mark_remaining_skipped(stages, timings, 1, "aborted after hygiene gate failure")

    # Stage 2: Arena Soundness Gate
    if "arena" not in stages:
        stages["arena"], timings["arena_s"], paths["arena"] = stage_arena(cfg, arena_json)
        if stages["arena"]["status"] == "failed":
            ok = False
            mark_remaining_skipped(stages, timings, 2, "aborted after arena soundness gate failure")

    # Stage 3: Latency Profiling
    profile_abort = False
    if "profile" not in stages:
        stages["profile"], timings["profile_s"], paths["profile"], prof_err, profile_abort = stage_profile(
            cfg, profile_json
        )
        if stages["profile"]["status"] == "failed":
            ok = False
            schema_error = schema_error or prof_err
            if profile_abort:
                mark_remaining_skipped(stages, timings, 3, "aborted after profiling gate failure")

    # Stage 4a: Optional Baseline Diff
    if "bench_diff" not in stages:
        if cfg["baseline_arena"] is None:
            stages["bench_diff"], timings["bench_diff_s"] = skipped_stage("--baseline-arena not provided")
        else:
            cmd = [
                sys.executable,
                str(SCRIPTS_DIR / "bench_diff.py"),
                str(cfg["baseline_arena"]),
                str(arena_json),
                "--json",
            ]
            stages["bench_diff"], timings["bench_diff_s"], paths["bench_diff"], diff_err = stage_json_gate(
                cmd, diff_json, lambda _d: True, ("verdict", "comparable", "speedup")
            )
            if stages["bench_diff"]["status"] == "failed":
                ok = False
                schema_error = schema_error or diff_err

    # Stage 4b: Optional Budget Gate
    if "budget_check" not in stages:
        if cfg["budget"] is None:
            stages["budget_check"], timings["budget_check_s"] = skipped_stage("--budget not provided")
        else:
            cmd = [
                sys.executable,
                str(SCRIPTS_DIR / "check_perf_budget.py"),
                str(profile_json),
                str(cfg["budget"]),
                "--json",
            ]
            stages["budget_check"], timings["budget_check_s"], paths["budget_check"], bud_err = stage_json_gate(
                cmd, budget_json, lambda d: d.get("ok") is True, ("violations",)
            )
            if stages["budget_check"]["status"] == "failed":
                ok = False
                schema_error = schema_error or bud_err

    # Stage 5: Release Card
    if "release_card" not in stages and not profile_abort:
        stages["release_card"], timings["release_card_s"], paths["release_card"], card_err = stage_release_card(
            cfg, arena_json, profile_json, release_card_md
        )
        if stages["release_card"]["status"] == "failed":
            ok = False
            schema_error = schema_error or card_err

    # Stage 6: Optional History Append
    if "history" not in stages:
        stages["history"], timings["history_s"] = stage_history(cfg, arena_json, profile_json, ok)
        if stages["history"]["status"] == "passed":
            paths["history"] = str(cfg["history"])
            paths["doc"] = str(cfg["doc"])
        elif stages["history"]["status"] == "failed":
            ok = False

    total_wall = round(time.perf_counter() - total_started, 4)
    timings["total_wall_s"] = total_wall
    exit_code = 2 if schema_error else (0 if ok else 1)
    failed_stages = [name for name in STAGE_ORDER if stages.get(name, {}).get("status") == "failed"]

    summary = {
        "ok": ok,
        "exit_code": exit_code,
        "label": cfg["label"],
        "commit": cfg["commit"],
        "bin": cfg["bin"],
        "tests": str(cfg["tests"]),
        "out_dir": str(out_dir),
        "jobs": cfg["jobs"],
        "timeout_s": cfg["timeout"],
        "quick": cfg["quick"],
        "total_wall_s": total_wall,
        "failed_stages": failed_stages,
        "paths": paths,
        "timings": timings,
        "stages": stages,
    }
    write_json(summary_path, summary)
    return summary, exit_code


def render_text(summary: dict) -> str:
    """Render a concise human-readable flywheel summary."""
    verdict = "PASS" if summary["ok"] else "FAIL"
    lines = [
        f"=== Data Flywheel Run: {verdict} (exit {summary['exit_code']}, {summary['total_wall_s']:.3f}s) ===",
        f"out_dir: {summary['out_dir']}",
    ]
    for name in STAGE_ORDER:
        st = summary["stages"].get(name, {})
        status = st.get("status", "unknown").upper()
        wall = summary["timings"].get(f"{name}_s", 0.0)
        extra = ""
        if st.get("reason"):
            extra = f" ({st['reason']})"
        elif st.get("error"):
            extra = f" ({st['error']})"
        lines.append(f"- {name}: {status} [{wall:.3f}s]{extra}")
    lines.append(f"summary: {summary['paths']['summary']}")
    if summary["paths"].get("release_card"):
        lines.append(f"release_card: {summary['paths']['release_card']}")
    return "\n".join(lines)


def self_test() -> None:
    """Exercise passing, budget-gated, unsound hard-fail, and invalid-arg flows."""
    script_path = Path(__file__).resolve()

    def invoke(*argv: str) -> subprocess.CompletedProcess:
        return subprocess.run(
            [sys.executable, str(script_path), *argv],
            shell=False,
            capture_output=True,
            text=True,
            encoding="utf-8",
            errors="replace",
        )

    mock_source = (
        "import sys\n"
        "from pathlib import Path\n"
        "code = int(Path(sys.argv[1]).resolve().read_text(encoding='utf-8').strip())\n"
        "raise SystemExit(code)\n"
    )

    with TemporaryDirectory() as tmp:
        root = Path(tmp).resolve()
        mock_py = root / "mock_checker.py"
        write_text_file(mock_py, mock_source)

        if os.name == "nt":
            launcher = root / "mock_checker.cmd"
            write_text_file(launcher, f'@"{sys.executable}" "{mock_py}" %*\n')
        else:
            launcher = root / "mock_checker.sh"
            write_text_file(launcher, f'#!/bin/sh\nexec "{sys.executable}" "{mock_py}" "$@"\n')
            launcher.chmod(0o755)

        tests_dir = root / "tests"
        (tests_dir / "bad").mkdir(parents=True)
        (tests_dir / "good").mkdir(parents=True)
        bad_case = tests_dir / "bad" / "b1.ndjson"
        good_case = tests_dir / "good" / "g1.ndjson"
        write_text_file(bad_case, "1\n")
        write_text_file(good_case, "0\n")

        # 1. Passing run -> exit 0
        out_pass = root / "out_pass"
        res_pass = invoke(
            "--bin", str(launcher),
            "--tests", str(tests_dir),
            "--out-dir", str(out_pass),
            "--label", "SelfTest-Pass",
            "--commit", "abc1234",
            "--jobs", "2",
            "--timeout", "10",
            "--quick",
            "--skip-hygiene",
            "--json",
        )
        assert res_pass.returncode == 0, res_pass.stderr
        pass_summary = json.loads(res_pass.stdout)
        assert pass_summary["ok"] is True
        assert pass_summary["stages"]["hygiene"]["status"] == "skipped"
        assert pass_summary["stages"]["arena"]["status"] == "passed"
        assert pass_summary["stages"]["arena"]["unsound"] == []
        assert pass_summary["stages"]["profile"]["status"] == "passed"
        assert pass_summary["stages"]["release_card"]["status"] == "passed"
        for name in ("arena.json", "profile.json", "release_card.md", "flywheel_summary.json"):
            assert (out_pass / name).is_file(), f"missing {name}"
        card_text = (out_pass / "release_card.md").resolve().read_text(encoding="utf-8")
        assert "SelfTest-Pass" in card_text and "abc1234" in card_text and "all green" in card_text

        # 2. Optional diff + budget passing and failing runs
        ok_budget = root / "budget_ok.json"
        write_json(ok_budget, {"max_total_wall_s": 60.0})
        out_gate = root / "out_gate"
        res_gate = invoke(
            "--bin", str(launcher),
            "--tests", str(tests_dir),
            "--out-dir", str(out_gate),
            "--jobs", "2",
            "--timeout", "10",
            "--baseline-arena", str(out_pass / "arena.json"),
            "--budget", str(ok_budget),
            "--skip-hygiene",
            "--json",
        )
        assert res_gate.returncode == 0, res_gate.stderr
        gate_summary = json.loads(res_gate.stdout)
        assert gate_summary["ok"] is True
        assert gate_summary["stages"]["bench_diff"]["status"] == "passed"
        assert gate_summary["stages"]["budget_check"]["status"] == "passed"
        assert (out_gate / "bench_diff.json").is_file() and (out_gate / "budget_check.json").is_file()

        tight_budget = root / "budget_tight.json"
        write_json(tight_budget, {"max_case_ms": 0.0001})
        out_budget_fail = root / "out_budget_fail"
        res_bfail = invoke(
            "--bin", str(launcher),
            "--tests", str(tests_dir),
            "--out-dir", str(out_budget_fail),
            "--jobs", "2",
            "--timeout", "10",
            "--budget", str(tight_budget),
            "--skip-hygiene",
            "--json",
        )
        assert res_bfail.returncode == 1
        bfail_summary = json.loads(res_bfail.stdout)
        assert bfail_summary["ok"] is False
        assert bfail_summary["stages"]["budget_check"]["status"] == "failed"

        # 3. Unsound false-accept run -> HARD FAIL exit 1
        write_text_file(bad_case, "0\n")
        out_unsound = root / "out_unsound"
        res_unsound = invoke(
            "--bin", str(launcher),
            "--tests", str(tests_dir),
            "--out-dir", str(out_unsound),
            "--jobs", "2",
            "--timeout", "10",
            "--skip-hygiene",
            "--json",
        )
        assert res_unsound.returncode == 1
        unsound_summary = json.loads(res_unsound.stdout)
        assert unsound_summary["ok"] is False
        assert unsound_summary["stages"]["arena"]["status"] == "failed"
        assert len(unsound_summary["stages"]["arena"]["unsound"]) == 1
        assert unsound_summary["stages"]["profile"]["status"] == "skipped"
        assert unsound_summary["stages"]["release_card"]["status"] == "skipped"
        assert not (out_unsound / "profile.json").exists()
        assert not (out_unsound / "release_card.md").exists()
        assert (out_unsound / "flywheel_summary.json").is_file()

        # 4. Invalid args -> exit 2
        empty_tests = root / "empty_tests"
        empty_tests.mkdir()
        not_a_dir = root / "existing_file"
        write_text_file(not_a_dir, "x")
        bad_json = root / "bad.json"
        write_text_file(bad_json, "{")

        base = ("--bin", str(launcher), "--tests", str(tests_dir), "--out-dir", str(root / "out_unused"))
        invalid_cases = [
            (),
            ("--bin", str(launcher)),
            (*base[:4], "--out-dir", str(root / ".." / "escape")),
            (*base[:4], "--out-dir", "../escape"),
            (*base[:4], "--out-dir", str(not_a_dir)),
            ("--bin", str(root / "no_such_bin"), *base[2:]),
            ("--bin", str(launcher), "--tests", str(root / "missing_tests"), *base[4:]),
            ("--bin", str(launcher), "--tests", str(empty_tests), *base[4:]),
            (*base, "--jobs", "0"),
            (*base, "--timeout", "0"),
            (*base, "--timeout", "-1"),
            (*base, "--timeout", "nan"),
            (*base, "--timeout", "inf"),
            (*base, "--label", " "),
            (*base, "--commit", ""),
            (*base, "--history", str(root / "h.jsonl")),
            (*base, "--doc", str(root / "d.md")),
            (*base, "--history", "../h.jsonl", "--doc", str(root / "d.md")),
            (*base, "--baseline-arena", str(bad_json)),
            (*base, "--budget", str(bad_json)),
        ]
        for argv in invalid_cases:
            res = invoke(*argv)
            assert res.returncode == 2, f"expected exit 2 for {argv}, got {res.returncode}: {res.stderr}"

    print("self-test passed")


def build_parser() -> argparse.ArgumentParser:
    """Construct CLI argument parser."""
    parser = argparse.ArgumentParser(description=__doc__.splitlines()[0])
    parser.add_argument("--bin", help="path to checker executable")
    parser.add_argument("--tests", type=Path, help="directory containing bad/ and good/ .ndjson tests")
    parser.add_argument("--out-dir", type=Path, help="output directory (must not contain '..')")
    parser.add_argument("--label", help="milestone label / release card title")
    parser.add_argument("--commit", help="commit SHA recorded in release card and summary")
    parser.add_argument("--jobs", type=int, default=min(16, os.cpu_count() or 4), help="parallel worker count")
    parser.add_argument("--timeout", type=float, default=30.0, help="per-case timeout in seconds")
    parser.add_argument("--quick", action="store_true", help="pass --quick to run_arena_bench.py")
    parser.add_argument("--baseline-arena", type=Path, help="baseline run_arena_bench.py JSON for bench_diff.py")
    parser.add_argument("--budget", type=Path, help="performance budget JSON for check_perf_budget.py")
    parser.add_argument("--history", type=Path, help="history JSONL path (must be paired with --doc)")
    parser.add_argument("--doc", type=Path, help="history Markdown ledger path (must be paired with --history)")
    parser.add_argument("--skip-hygiene", action="store_true", help="skip Stage 1 audit_repo_hygiene.py")
    parser.add_argument("--json", action="store_true", help="print flywheel_summary JSON to stdout")
    parser.add_argument("--self-test", action="store_true", help="run isolated end-to-end self-tests")
    return parser


def main(argv: list[str] | None = None) -> int:
    parser = build_parser()
    args = parser.parse_args(argv)
    if args.self_test:
        self_test()
        return 0
    cfg = validate_args(parser, args)
    summary, exit_code = run_pipeline(cfg)
    if args.json:
        print(json.dumps(summary, indent=2, ensure_ascii=False))
    else:
        print(render_text(summary))
    return exit_code


if __name__ == "__main__":
    if hasattr(sys.stdout, "reconfigure"):
        sys.stdout.reconfigure(encoding="utf-8", errors="replace")
    if hasattr(sys.stderr, "reconfigure"):
        sys.stderr.reconfigure(encoding="utf-8", errors="replace")
    sys.exit(main())
