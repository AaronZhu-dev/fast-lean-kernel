#!/usr/bin/env python3
"""Enforce WEAK_MODEL_SOP.md Tier-B PR guardrails: ALLOWED_FILES, <=200 LOC, Tier-S ban."""
import argparse
import json
from pathlib import Path
import re
import subprocess
import sys
from tempfile import TemporaryDirectory

TIER_S_FORBIDDEN = {
    "Cargo.toml",
    "Cargo.lock",
    "src/types.rs",
    "src/kernel/inductive.rs",
    "src/kernel/defeq.rs",
    "src/kernel/whnf.rs",
    "src/kernel/infer.rs",
    "src/kernel/quot.rs",
    "src/kernel/decl.rs",
    "src/kernel/level.rs",
}
PATH_TOKEN = re.compile(r"`([A-Za-z0-9_./-]+\.[A-Za-z0-9_]+)`")


def parse_allowed_files(text):
    allowed = []
    in_section = False
    for line in text.splitlines():
        low = line.lower()
        if "allowed_files" in low:
            in_section = True
            allowed.extend(PATH_TOKEN.findall(line))
            continue
        if in_section:
            if line.strip().startswith("#") or "禁止修改" in line or "forbidden" in low:
                in_section = False
                continue
            hits = PATH_TOKEN.findall(line)
            if hits:
                allowed.extend(hits)
            elif line.strip() == "":
                continue
    return sorted(set(p.lstrip("./") for p in allowed))


def parse_numstat(text):
    rows = []
    for line in text.splitlines():
        if not line.strip():
            continue
        parts = line.split("\t")
        if len(parts) < 3:
            continue
        add_s, del_s, path = parts[0], parts[1], parts[-1].strip()
        added = 0 if add_s == "-" else int(add_s)
        deleted = 0 if del_s == "-" else int(del_s)
        rows.append((path, added, deleted))
    return rows


def check_diff(rows, allowed, max_loc):
    violations = []
    total_loc = 0
    allowed_set = set(allowed)
    for path, added, deleted in rows:
        total_loc += added + deleted
        if path in TIER_S_FORBIDDEN or path.startswith("src/kernel/"):
            violations.append(f"touches Tier-S forbidden file: {path}")
        if allowed_set and path not in allowed_set:
            violations.append(f"outside ALLOWED_FILES whitelist: {path}")
    if not rows:
        violations.append("empty diff")
    if total_loc > max_loc:
        violations.append(f"diff size {total_loc} exceeds max_loc {max_loc}")
    return {
        "ok": not violations,
        "files_changed": [r[0] for r in rows],
        "total_loc": total_loc,
        "max_loc": max_loc,
        "allowed_files": sorted(allowed_set),
        "violations": violations,
    }


def git_numstat(base_ref, head_ref, repo):
    proc = subprocess.run(
        ["git", "-C", str(repo), "diff", "--numstat", f"{base_ref}..{head_ref}"],
        shell=False, capture_output=True, text=True, errors="replace",
    )
    if proc.returncode != 0:
        raise RuntimeError(proc.stderr.strip() or "git diff failed")
    return proc.stdout


def self_test():
    with TemporaryDirectory() as tmp:
        root = Path(tmp)
        issue = root / "issue.md"
        issue.write_text(
            "## ALLOWED_FILES\n- `scripts/foo.py`\n- 禁止修改：`src/types.rs`\n",
            encoding="utf-8",
        )
        allowed = parse_allowed_files(issue.resolve().read_text(encoding="utf-8"))
        assert allowed == ["scripts/foo.py"], allowed
        ok_res = check_diff(parse_numstat("120\t10\tscripts/foo.py\n"), allowed, 200)
        assert ok_res["ok"] and ok_res["total_loc"] == 130
        bad_wl = check_diff(parse_numstat("5\t0\tscripts/bar.py\n"), allowed, 200)
        assert not bad_wl["ok"] and any("outside" in v for v in bad_wl["violations"])
        bad_ts = check_diff(parse_numstat("1\t0\tsrc/kernel/whnf.rs\n"), ["src/kernel/whnf.rs"], 200)
        assert not bad_ts["ok"] and any("Tier-S" in v for v in bad_ts["violations"])
        bad_loc = check_diff(parse_numstat("180\t30\tscripts/foo.py\n"), allowed, 200)
        assert not bad_loc["ok"] and any("exceeds" in v for v in bad_loc["violations"])
        diff_file = root / "diff.txt"
        diff_file.write_text("10\t2\tscripts/foo.py\n", encoding="utf-8")
        r = subprocess.run(
            [sys.executable, __file__, "--issue-md", str(issue), "--numstat-file", str(diff_file), "--json"],
            shell=False, capture_output=True, text=True,
        )
        assert r.returncode == 0 and json.loads(r.stdout)["ok"] is True
    print("Self-test passed")


def main():
    ap = argparse.ArgumentParser(description=__doc__)
    ap.add_argument("--base", help="git base ref")
    ap.add_argument("--head", default="HEAD", help="git head ref")
    ap.add_argument("--repo", type=Path, default=Path("."), help="git repo path")
    ap.add_argument("--numstat-file", type=Path, help="precomputed git diff --numstat file")
    ap.add_argument("--issue-md", type=Path, help="markdown file containing ALLOWED_FILES")
    ap.add_argument("--allowed", action="append", default=[], help="explicit allowed relative path")
    ap.add_argument("--max-loc", type=int, default=200, help="max added+deleted lines")
    ap.add_argument("--json", action="store_true", help="output JSON")
    ap.add_argument("--self-test", action="store_true", help="run built-in self-tests")
    args = ap.parse_args()
    if args.self_test:
        self_test()
        return 0
    if args.max_loc <= 0:
        ap.error("--max-loc must be positive")
    allowed = list(args.allowed)
    if args.issue_md:
        p = args.issue_md.resolve()
        if not p.is_file():
            ap.error("--issue-md file not found")
        allowed.extend(parse_allowed_files(p.read_text(encoding="utf-8")))
    if args.numstat_file:
        p = args.numstat_file.resolve()
        if not p.is_file():
            ap.error("--numstat-file not found")
        raw = p.read_text(encoding="utf-8")
    elif args.base:
        try:
            raw = git_numstat(args.base, args.head, args.repo.resolve())
        except RuntimeError as exc:
            print(f"error: {exc}", file=sys.stderr)
            return 2
    else:
        ap.error("provide either --base or --numstat-file")
    result = check_diff(parse_numstat(raw), allowed, args.max_loc)
    if args.json:
        print(json.dumps(result, ensure_ascii=False, indent=2))
    else:
        status = "PASS" if result["ok"] else "FAIL"
        print(f"Tier-B PR Guard: {status} (files={len(result['files_changed'])}, loc={result['total_loc']}/{result['max_loc']})")
        for v in result["violations"]:
            print(f"  - {v}")
    return 0 if result["ok"] else 1


if __name__ == "__main__":
    if hasattr(sys.stdout, "reconfigure"):
        sys.stdout.reconfigure(encoding="utf-8")
    sys.exit(main())
