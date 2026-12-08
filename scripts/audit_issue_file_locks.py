#!/usr/bin/env python3
"""Static check for ALLOWED_FILES lock conflicts across parallel issue tasks."""

import argparse, json, posixpath, re, subprocess, sys
from functools import lru_cache
from pathlib import Path
from tempfile import TemporaryDirectory

BACKTICK_RE = re.compile(r"`([^`\n]+)`")
PATH_TOKEN_RE = re.compile(r"^[A-Za-z0-9_./*?\[\]-]+$")
ISSUE_NUM_RE = re.compile(r"(?:#|Issue\s*#)(\d+)\b", re.IGNORECASE)


def normalize_path(raw: str) -> str:
    if not raw.strip():
        return ""
    s = re.sub(r"/+", "/", raw.strip().replace("\\", "/")).lstrip("/")
    if not s or s == ".":
        return "**"
    norm = posixpath.normpath(s)
    if norm in (".", ""):
        return "**"
    return f"{norm}/" if s.endswith("/") and not norm.endswith(("/", "/**")) else norm


def _to_segments(norm: str) -> list[str]:
    parts = [p for p in (f"{norm}**" if norm.endswith("/") else norm).split("/") if p]
    return [p for i, p in enumerate(parts) if not (p == "**" and i > 0 and parts[i - 1] == "**")]


def _glob_match(sa, sb, wild_one, wild_any, elem_eq) -> bool:
    @lru_cache(maxsize=None)
    def dp(i: int, j: int) -> bool:
        if i == len(sa) and j == len(sb):
            return True
        if i < len(sa) and sa[i] == wild_any:
            return dp(i + 1, j) or (j < len(sb) and dp(i, j + 1))
        if j < len(sb) and sb[j] == wild_any:
            return dp(i, j + 1) or (i < len(sa) and dp(i + 1, j))
        if i == len(sa) or j == len(sb):
            return False
        if wild_one is not None and (sa[i] == wild_one or sb[j] == wild_one):
            return dp(i + 1, j + 1)
        return elem_eq(sa[i], sb[j]) and dp(i + 1, j + 1)
    return dp(0, 0)


def _seg_overlap(a: str, b: str) -> bool:
    if not any(c in a or c in b for c in "*?["):
        return a == b
    if "[" in a or "[" in b:
        return True
    return _glob_match(a, b, "?", "*", lambda x, y: x == y)


def paths_conflict(pa: str, pb: str) -> str | None:
    if pa == pb:
        return "exact"
    if not _glob_match(_to_segments(pa), _to_segments(pb), None, "**", _seg_overlap):
        return None
    return "prefix" if pa.endswith(("/", "/**")) or pb.endswith(("/", "/**")) else "glob"


def parse_allowed_files(text: str) -> list[str]:
    found: list[str] = []
    in_sec = False
    for line in text.splitlines():
        s, low = line.strip(), line.strip().lower()
        if "allowed_files" in low:
            in_sec = True
        elif not in_sec:
            continue
        elif s.startswith("#") or any(k in low for k in ("禁止修改", "forbidden", "verify_cmd", "验收命令")):
            in_sec = False
            continue
        for tok in BACKTICK_RE.findall(line):
            tok = tok.strip()
            if PATH_TOKEN_RE.match(tok) and any(c in tok for c in "/.*"):
                norm = normalize_path(tok)
                if norm and norm not in found:
                    found.append(norm)
    return found


def _task_from_dict(item: dict, fallback_id: str, source: str) -> dict:
    tid = item.get("id")
    if tid in (None, ""):
        num = item.get("number")
        tid = f"#{num}" if num not in (None, "") else fallback_id
    if "allowed_files" in item:
        raw_files = item["allowed_files"]
        if not isinstance(raw_files, list) or not all(isinstance(x, str) for x in raw_files):
            raise ValueError(f"invalid allowed_files in {source}")
        files = list(dict.fromkeys(p for p in (normalize_path(x) for x in raw_files) if p))
    else:
        files = parse_allowed_files(str(item.get("body") or ""))
    return {"id": str(tid), "source": source, "allowed_files": files}


def load_tasks(paths: list[Path]) -> list[dict]:
    tasks: list[dict] = []
    for raw_path in paths:
        p = raw_path.resolve()
        if not p.is_file():
            raise ValueError(f"issue file not found: {raw_path}")
        text = p.read_text(encoding="utf-8")
        if p.suffix.lower() == ".json" or text.lstrip().startswith(("{", "[")):
            data = json.loads(text)
            items = data if isinstance(data, list) else ([data] if isinstance(data, dict) else None)
            if items is None or not all(isinstance(x, dict) for x in items):
                raise ValueError(f"expected issue object(s) in {raw_path}")
            for idx, item in enumerate(items):
                tasks.append(_task_from_dict(item, f"{p.name}[{idx}]" if isinstance(data, list) else p.name, str(raw_path)))
        else:
            lines = text.splitlines()
            title = next((ln for ln in lines if ln.strip().startswith("#")), lines[0] if lines else "")
            m = ISSUE_NUM_RE.search(title)
            tasks.append({"id": f"#{m.group(1)}" if m else p.name, "source": str(raw_path), "allowed_files": parse_allowed_files(text)})
    return tasks


def audit_tasks(tasks: list[dict]) -> dict:
    conflicts = [
        {"task_a": tasks[i]["id"], "task_b": tasks[j]["id"], "path_a": pa, "path_b": pb, "kind": kind}
        for i in range(len(tasks))
        for j in range(i + 1, len(tasks))
        for pa in tasks[i]["allowed_files"]
        for pb in tasks[j]["allowed_files"]
        if (kind := paths_conflict(pa, pb))
    ]
    return {"ok": not conflicts, "tasks": tasks, "conflicts": conflicts}


def render_markdown(report: dict) -> str:
    esc = lambda v: str(v).replace("\n", " ").replace("|", "\\|")
    lines = [f"File Lock Audit: {'PASS' if report['ok'] else 'FAIL'} (tasks={len(report['tasks'])}, conflicts={len(report['conflicts'])})", ""]
    if report["conflicts"]:
        lines += ["| Task A | Task B | Path A | Path B | Kind |", "|---|---|---|---|---|"]
        lines += [f"| {esc(c['task_a'])} | {esc(c['task_b'])} | `{esc(c['path_a'])}` | `{esc(c['path_b'])}` | {esc(c['kind'])} |" for c in report["conflicts"]]
    else:
        lines += ["| Task | Allowed Files | Source |", "|---|---|---|"]
        lines += [f"| {esc(t['id'])} | {', '.join(f'`{esc(p)}`' for p in t['allowed_files']) or '-'} | {esc(t['source'])} |" for t in report["tasks"]]
    return "\n".join(lines)


def self_test() -> None:
    self_path = str(Path(__file__).resolve())
    run = lambda *a: subprocess.run([sys.executable, self_path, *a], shell=False, capture_output=True, text=True)
    with TemporaryDirectory() as tmp:
        d = Path(tmp).resolve()
        def w(name: str, txt: str) -> str:
            p = (d / name).resolve()
            p.write_text(txt, encoding="utf-8")
            return str(p)
        t1 = w("t1.md", "# [Junior][#101] A\n## ALLOWED_FILES\n- `./scripts/a.py`\n- 禁止修改：`src/types.rs`\n")
        t2 = w("t2.md", "# [Junior][#102] B\n## ALLOWED_FILES\n- `scripts/b.py`\n")
        t3 = w("t3.json", json.dumps({"number": 103, "allowed_files": ["docs/c.md"]}))
        r_ok = run(t1, t2, t3, "--json")
        assert r_ok.returncode == 0 and json.loads(r_ok.stdout)["ok"] is True
        r_md = run(t1, t2, t3)
        assert r_md.returncode == 0 and "| Task | Allowed Files | Source |" in r_md.stdout
        dup = w("dup.md", "# #104\nALLOWED_FILES: `scripts/a.py`\n")
        r_ex = run(t1, dup, "--json")
        assert r_ex.returncode == 1 and json.loads(r_ex.stdout)["conflicts"][0]["kind"] == "exact"
        arr = w("batch.json", json.dumps([{"id": "A", "allowed_files": ["src/kernel/**"]}, {"id": "B", "allowed_files": ["src/kernel/whnf.rs"]}, {"id": "C", "allowed_files": ["src/kernel_ext/x.rs"]}, {"id": "D", "allowed_files": ["src/parse/"]}]))
        r_pf = run(arr)
        assert r_pf.returncode == 1 and "src/kernel/**" in r_pf.stdout and "src/kernel/whnf.rs" in r_pf.stdout and "C" not in r_pf.stdout
        dc = w("dir_clash.md", "# #105\nALLOWED_FILES: `src/parse/foo.rs`\n")
        d_dir = json.loads(run(arr, dc, "--json").stdout)
        assert any(c["task_a"] == "D" and c["task_b"] == "#105" and c["kind"] == "prefix" for c in d_dir["conflicts"])
        bad = w("bad.json", "{bad")
        assert run(str(d / "missing.md")).returncode == 2 and run(bad).returncode == 2 and run().returncode == 2
    print("Self-test passed")


def main() -> int:
    ap = argparse.ArgumentParser(description=__doc__)
    ap.add_argument("paths", nargs="*", type=Path, help="Issue Markdown/JSON files")
    ap.add_argument("--json", action="store_true", help="output JSON report")
    ap.add_argument("--self-test", action="store_true", help="run built-in self-tests")
    args = ap.parse_args()
    if args.self_test:
        self_test()
        return 0
    if not args.paths:
        ap.error("provide at least one issue file path")
    try:
        report = audit_tasks(load_tasks(args.paths))
    except (OSError, UnicodeDecodeError, json.JSONDecodeError, ValueError) as exc:
        print(f"error: {exc}", file=sys.stderr)
        return 2
    print(json.dumps(report, ensure_ascii=False, indent=2) if args.json else render_markdown(report))
    return 0 if report["ok"] else 1


if __name__ == "__main__":
    if hasattr(sys.stdout, "reconfigure"):
        sys.stdout.reconfigure(encoding="utf-8")
    sys.exit(main())
