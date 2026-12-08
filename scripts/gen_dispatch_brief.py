#!/usr/bin/env python3
"""Package a GitHub Issue (JSON or Markdown) into a self-contained dispatch brief."""

import argparse
import json
import re
import subprocess
import sys
from pathlib import Path
from tempfile import TemporaryDirectory

PATH_RE = re.compile(r"`([A-Za-z0-9_./-]+(?:/[A-Za-z0-9_./-]+|\.[A-Za-z0-9_]+))`")
INLINE_CMD_RE = re.compile(r"`([^`\n]+)`")
ISSUE_NUM_RE = re.compile(r"(?:#|Issue\s*#)(\d+)\b", re.IGNORECASE)


def load_issue(path: Path) -> tuple[int | None, str, list[str], str]:
    text = path.read_text(encoding="utf-8", errors="replace")
    if path.suffix.lower() == ".json" or text.lstrip().startswith("{"):
        data = json.loads(text)
        num = data.get("number")
        labels = [str(lb.get("name", "") if isinstance(lb, dict) else lb).strip() for lb in (data.get("labels") or [])]
        norm_num = int(num) if isinstance(num, int) or (isinstance(num, str) and num.isdigit()) else None
        return norm_num, str(data.get("title") or "").strip(), [x for x in labels if x], str(data.get("body") or "")
    lines = text.splitlines()
    title, body_lines = "", lines
    for i, line in enumerate(lines):
        if line.strip().startswith("#"):
            title, body_lines = line.strip().lstrip("#").strip(), lines[i + 1 :]
            break
    else:
        title, body_lines = (lines[0].strip(), lines[1:]) if lines else ("", [])
    m = ISSUE_NUM_RE.search(title)
    return (int(m.group(1)) if m else None, title, [], "\n".join(body_lines))


def detect_tier(tier_arg: str, title: str, labels: list[str]) -> str:
    if tier_arg != "auto":
        return tier_arg
    hay = " ".join([title, *labels]).lower()
    return "tier-b" if ("[junior]" in hay or "tier:b" in hay or "junior-pool" in hay) else "tier-a"


def parse_allowed_files(body: str) -> list[str]:
    found, in_sec = [], False
    for line in body.splitlines():
        s, low = line.strip(), line.strip().lower()
        if "allowed_files" in low:
            in_sec = True
        elif not in_sec:
            continue
        elif s.startswith("#") or "禁止修改" in s or "forbidden" in low or "verify_cmd" in low or "验收命令" in s:
            in_sec = False
            continue
        for p in PATH_RE.findall(line):
            norm = p.lstrip("./")
            if norm not in found:
                found.append(norm)
    return found


def parse_verify_cmds(body: str) -> list[str]:
    cmds: list[str] = []
    in_sec = in_fence = fence_ok = False
    for line in body.splitlines():
        s, low = line.strip(), line.strip().lower()
        if not in_fence and ("verify_cmd" in low or "验收命令" in s):
            in_sec = True
            if not s.startswith("#"):
                cmds.extend(c.strip() for c in INLINE_CMD_RE.findall(line) if c.strip() and c.strip() not in cmds)
            continue
        if not in_sec:
            continue
        if s.startswith("```"):
            lang = s[3:].strip().lower()
            in_fence, fence_ok = (True, lang in ("bash", "sh", "")) if not in_fence else (False, False)
        elif in_fence and fence_ok and s and not s.startswith("#") and s not in cmds:
            cmds.append(s)
        elif not in_fence and (s.startswith("#") or "allowed_files" in low):
            in_sec = False
    return cmds


def excerpt_docs(repo_root: Path) -> list[str]:
    specs = [
        ("docs/agents/WEAK_MODEL_SOP.md", lambda ln: bool(re.match(r"^\d+\.\s+\*\*", ln.strip())), 3, "核心条款"),
        ("docs/agents/TEAM_CHARTER.md", lambda ln: "铁律" in ln, 2, "铁律"),
    ]
    notes = []
    for rel, pred, limit, tag in specs:
        p = repo_root / rel
        if p.is_file():
            hits = [ln.strip().lstrip("> ") for ln in p.read_text(encoding="utf-8", errors="replace").splitlines() if pred(ln)]
            notes.append(f"- `{rel}`（存在，{tag}）：" + "；".join(hits[:limit]))
        else:
            notes.append(f"- `{rel}`（未找到）")
    return notes


def build_brief(num: int | None, title: str, tier: str, allowed: list[str], cmds: list[str], body: str, args: argparse.Namespace) -> str:
    header = f"# Dispatch Brief ({tier.upper()})" + (f" - Issue #{num}" if num is not None else "")
    allowed_args = " ".join(f"--allowed {p}" for p in allowed)
    pr_check = f"python3 scripts/check_tier_b_pr.py --base {args.base_rev or '<BASE_REV>'}" + (f" {allowed_args}" if allowed_args else "")
    tier_rules = {
        "tier-b": [
            "- 变更规模严格 `<= 200 LOC`（新增+删除），禁止顺手重构无关代码。",
            "- 零 `shell=True`、禁止 `os.system`，Python 仅限标准库。",
            "- 严格单文件/白名单修改，严禁触碰 `ALLOWED_FILES` 之外及 Tier-S 禁区文件。",
            f"- 提交前必须跑通 `{pr_check}` 与上述验收命令。",
            "- 连续 **3 次修不过立刻举手**（停止空烧 Token，报错贴 Issue 并标记 `status:blocked`）。",
        ],
        "tier-a": [
            "- 零新外部依赖（严禁私自向 `Cargo.toml` / 依赖文件添加第三方库）。",
            "- 零 `unsafe`（禁止引入未审计或越界 `unsafe` 代码）。",
            "- 严禁触碰 Wave-1 独占目录及锁定契约文件（`src/types.rs`、`Cargo.toml`、`Cargo.lock`）。",
        ],
    }
    lines = [header, "", f"**任务标题**: {title or '(untitled)'}", f"**执行等级**: `{tier}`"]
    if args.worktree:
        lines.append(f"**工作目录 (Worktree)**: `{args.worktree}`")
    if args.base_rev:
        lines.append(f"**基线提交 (Base Rev)**: `{args.base_rev}`")
    lines += ["", "## ALLOWED_FILES（严格白名单）", *([f"- `{p}`" for p in allowed] or ["- （未显式列出，执行前须先向总控确认范围）"])]
    lines += ["", "## 验收命令 (VERIFY_CMD)", "```bash", *(cmds or ["# （未提供 bash 验收命令，请先确认）"]), "```"]
    if args.base_rev or tier == "tier-b":
        lines += ["", "## PR 门禁自检命令", "```bash", pr_check, "```"]
    lines += ["", "## 强制红线（违者直接打回）", *tier_rules[tier], "", "## 仓库规范核验 (repo_root)", *excerpt_docs(args.repo_root), "", "## 原始 Issue 正文", body.strip() or "(empty)"]
    return "\n".join(lines).rstrip() + "\n"


def self_test() -> None:
    def run(*cli: str) -> subprocess.CompletedProcess[str]:
        return subprocess.run([sys.executable, __file__, *cli], shell=False, capture_output=True, text=True)

    with TemporaryDirectory() as tmp:
        root = Path(tmp)
        (root / "docs" / "agents").mkdir(parents=True)
        (root / "docs" / "agents" / "WEAK_MODEL_SOP.md").write_text("1. **严禁 Tier-S**\n2. **<=200行**\n", encoding="utf-8")
        (root / "docs" / "agents" / "TEAM_CHARTER.md").write_text("> **铁律 1（Soundness 零容忍）**\n", encoding="utf-8")
        j_issue, m_a, m_b, out_md = root / "issue.json", root / "a.md", root / "b.md", root / "brief.md"
        j_issue.write_text(json.dumps({
            "number": 155, "title": "测试派单", "labels": [{"name": "tier:B-junior-safe"}],
            "body": "## ALLOWED_FILES\n- `scripts/a.py`\n- `scripts/a.py`\n- `scripts/b.py`\n## 验收命令\n```bash\npython3 scripts/a.py --help\npython3 scripts/a.py --self-test\n```\n",
        }, ensure_ascii=False), encoding="utf-8")
        m_a.write_text("# [Role-1] 编写解析器\n\nALLOWED_FILES: `src/parse/foo.rs`\n\n## VERIFY_CMD\n```bash\ncargo test --lib parse\n```\n", encoding="utf-8")
        m_b.write_text("# [Junior][#12] 补充单测\n\n## ALLOWED_FILES\n- `tests/u.rs`\n", encoding="utf-8")
        r1 = run("--issue", str(j_issue), "--repo-root", str(root), "--worktree", "/tmp/wt", "--base-rev", "abc123", "--json")
        d1 = json.loads(r1.stdout)
        assert r1.returncode == 0 and d1["number"] == 155 and d1["tier"] == "tier-b"
        assert d1["allowed_files"] == ["scripts/a.py", "scripts/b.py"] and d1["verify_cmds"] == ["python3 scripts/a.py --help", "python3 scripts/a.py --self-test"]
        assert all(t in d1["brief"] for t in ("<= 200 LOC", "shell=True", "check_tier_b_pr.py --base abc123", "3 次修不过立刻举手", "/tmp/wt"))
        r2 = run("--issue", str(m_a), "--repo-root", str(root), "--out", str(out_md))
        assert r2.returncode == 0 and out_md.read_text(encoding="utf-8") == r2.stdout
        assert all(t in r2.stdout for t in ("TIER-A", "零新外部依赖", "零 `unsafe`", "Wave-1", "cargo test --lib parse", "src/parse/foo.rs"))
        r3 = run("--issue", str(m_b), "--json")
        assert r3.returncode == 0 and json.loads(r3.stdout)["tier"] == "tier-b"
        assert run("--issue", str(root / "missing.md")).returncode == 2
    print("Self-test passed")


def main() -> int:
    ap = argparse.ArgumentParser(description=__doc__)
    for name, kw in [("--issue", {"type": Path, "help": "GitHub Issue JSON or Markdown file"}), ("--tier", {"choices": ("auto", "tier-a", "tier-b"), "default": "auto"}), ("--worktree", {"type": Path, "help": "assigned git worktree path"}), ("--base-rev", {"help": "base git revision for check_tier_b_pr.py"}), ("--repo-root", {"type": Path, "default": Path("."), "help": "repo root to inspect docs/agents"}), ("--json", {"action": "store_true", "help": "output structured JSON"}), ("--out", {"type": Path, "help": "optional output file path"}), ("--self-test", {"action": "store_true", "help": "run built-in self-tests"})]:
        ap.add_argument(name, **kw)
    args = ap.parse_args()
    if args.self_test:
        self_test()
        return 0
    if not args.issue:
        ap.error("--issue is required unless --self-test is set")
    if not args.issue.resolve().is_file():
        print(f"error: issue file not found: {args.issue}", file=sys.stderr)
        return 2
    try:
        num, title, labels, body = load_issue(args.issue.resolve())
    except (OSError, json.JSONDecodeError) as exc:
        print(f"error: failed to read issue: {exc}", file=sys.stderr)
        return 2
    tier = detect_tier(args.tier, title, labels)
    allowed, cmds = parse_allowed_files(body), parse_verify_cmds(body)
    brief = build_brief(num, title, tier, allowed, cmds, body, args)
    out_text = json.dumps({"number": num, "title": title, "tier": tier, "allowed_files": allowed, "verify_cmds": cmds, "brief": brief}, ensure_ascii=False, indent=2) if args.json else brief
    if args.out:
        args.out.parent.mkdir(parents=True, exist_ok=True)
        args.out.write_text(out_text if out_text.endswith("\n") else out_text + "\n", encoding="utf-8")
    print(out_text, end="" if out_text.endswith("\n") else "\n")
    return 0


if __name__ == "__main__":
    if hasattr(sys.stdout, "reconfigure"):
        sys.stdout.reconfigure(encoding="utf-8")
    sys.exit(main())
