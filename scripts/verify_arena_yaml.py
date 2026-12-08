#!/usr/bin/env python3
"""Offline validator for Lean Kernel Arena checker.yaml files (pure stdlib)."""
from __future__ import annotations

import argparse, json, re, sys
from pathlib import Path
from tempfile import TemporaryDirectory

ALLOWED_KEYS = frozenset("version language description url ref rev dir build run timeout disable declines threads".split())
LANGUAGES = frozenset("aver cobol common-lisp cpp csharp fortran haskell java lean ocaml python rust solidity tex vow x86".split())
STR_KEYS = ("version", "language", "description", "url", "ref", "rev", "dir", "build", "run")
REV_RE = re.compile(r"^[a-fA-F0-9]{7,40}$")
KEY_RE = re.compile(r"^([A-Za-z_][A-Za-z0-9_-]*)\s*:(?:\s+(.*)|\s*)$")
BLOCK_RE = re.compile(r"^([|>])(?:([+-])(\d*)|(\d*)([+-]?))$")
CMT_RE = re.compile(r"""'(?:''|[^'])*'|"(?:\\.|[^"])*"|((?:^|\s)#.*)""")
ITEM_RE = re.compile(r"""(?:[^,"']|"(?:\\.|[^"])*"|'(?:''|[^'])*')+""")
ESC_MAP = {"n": "\n", "t": "\t", "r": "\r", "\\": "\\", '"': '"', "/": "/"}


def _strip_comment(line: str) -> str:
    for m in CMT_RE.finditer(line):
        if m.group(1) is not None:
            return line[:m.start(1)].rstrip()
    return line.rstrip()


def _parse_scalar(raw: str) -> object:
    s = raw.strip()
    if len(s) >= 2 and s[0] == '"' and s[-1] == '"':
        return re.sub(r"\\(.)", lambda m: ESC_MAP.get(m.group(1), m.group(0)), s[1:-1])
    if len(s) >= 2 and s[0] == "'" and s[-1] == "'":
        return s[1:-1].replace("''", "'")
    if s.lower() in ("true", "false"):
        return s.lower() == "true"
    return int(s) if re.fullmatch(r"[+-]?[0-9]+", s) else s


def _read_block(lines: list[str], i: int, bm: re.Match[str]) -> tuple[str, int]:
    style, chomp = bm.group(1), bm.group(2) or bm.group(5) or ""
    hint = bm.group(3) or bm.group(4) or ""
    base, block = (int(hint) if hint else None), []
    while i < len(lines):
        ln = lines[i]
        if not ln.strip():
            block.append("")
        else:
            ind = len(ln) - len(ln.lstrip(" "))
            if ind == 0 or (base is not None and ind < base):
                break
            base = ind if base is None else base
            block.append(ln[base:])
        i += 1
    while chomp != "+" and block and not block[-1]:
        block.pop()
    joined = "\n".join(block)
    if style == ">":
        joined = re.sub(r"(?<!\n)\n(?!\n)", " ", joined)
    return (joined + "\n" if joined and chomp != "-" else joined), i


def parse_top_level_yaml(text: str) -> dict[str, object]:
    lines, data, i = text.splitlines(), {}, 0
    while i < len(lines):
        raw_line, stripped = lines[i], _strip_comment(lines[i]).strip()
        if not stripped or stripped in ("---", "..."):
            i += 1
            continue
        if raw_line[0].isspace() or stripped.startswith("-"):
            raise ValueError(f"line {i + 1}: unexpected indentation or list item at top level")
        m = KEY_RE.match(stripped)
        if not m:
            raise ValueError(f"line {i + 1}: invalid top-level mapping entry: {stripped}")
        key, val_raw = m.group(1), (m.group(2) or "").strip()
        if key in data:
            raise ValueError(f"line {i + 1}: duplicate top-level key '{key}'")
        i += 1
        if bm := BLOCK_RE.match(val_raw):
            data[key], i = _read_block(lines, i, bm)
        elif val_raw == "":
            items: list[object] = []
            while i < len(lines):
                nxt = _strip_comment(lines[i]).strip()
                if not nxt:
                    i += 1
                elif lines[i][0].isspace() and (nxt == "-" or nxt.startswith("- ")):
                    items.append(_parse_scalar(nxt[1:].strip()))
                    i += 1
                else:
                    break
            data[key] = items or None
        elif val_raw.startswith("[") and val_raw.endswith("]"):
            inner = val_raw[1:-1].strip()
            data[key] = [_parse_scalar(mt.group(0)) for mt in ITEM_RE.finditer(inner)] if inner else []
        else:
            data[key] = _parse_scalar(val_raw)
    return data


def validate_checker(data: dict[str, object]) -> tuple[list[str], list[str]]:
    errors, warnings = [], []
    if unknown := sorted(k for k in data if k not in ALLOWED_KEYS):
        errors.append(f"unknown top-level key(s): {', '.join(unknown)}")
    for k in STR_KEYS:
        if k in data and not isinstance(data[k], str):
            errors.append(f"'{k}' must be a string")
    run_val, lang = data.get("run"), data.get("language")
    if not isinstance(run_val, str) or not run_val.strip():
        errors.append("missing or empty required key 'run'")
    elif "$IN" not in run_val:
        errors.append("'run' must contain '$IN' placeholder")
    if not isinstance(lang, str) or lang not in LANGUAGES:
        errors.append(f"missing or invalid 'language': {lang!r}")
    if data.get("dir") is not None and any(data.get(k) is not None for k in ("url", "ref", "rev")):
        errors.append("'dir' is mutually exclusive with 'url'/'ref'/'rev'")
    if ("ref" in data or "rev" in data) and not data.get("url"):
        errors.append("'ref'/'rev' requires 'url'")
    if "rev" in data and (not isinstance(data["rev"], str) or not REV_RE.fullmatch(data["rev"])):
        errors.append(f"invalid 'rev' git hash: {data['rev']!r}")
    for k in ("threads", "timeout"):
        if k in data and (isinstance(data[k], bool) or not isinstance(data[k], int) or data[k] < 1):
            errors.append(f"'{k}' must be an integer >= 1")
    if "disable" in data and not isinstance(data["disable"], bool):
        errors.append("'disable' must be a boolean")
    if data.get("disable") is True:
        warnings.append("checker is disabled (disable: true)")
    if "declines" in data:
        dec = data["declines"]
        ok_l = isinstance(dec, list) and all(isinstance(x, str) and x.strip() for x in dec) and len(set(dec)) == len(dec)
        if not ((isinstance(dec, str) and bool(dec.strip())) or ok_l):
            errors.append("'declines' must be a non-empty string or list of unique strings")
    return errors, warnings


def validate_file(path: Path) -> dict[str, object]:
    try:
        errors, warnings = validate_checker(parse_top_level_yaml(path.read_text(encoding="utf-8")))
    except (OSError, ValueError) as exc:
        errors, warnings = [str(exc)], []
    return {"path": str(path), "ok": not errors, "errors": errors, "warnings": warnings}


def self_test() -> None:
    valid_git = (
        "# header\ndescription: |\n  Line 1\n\n  Line 2\nlanguage: rust\n"
        "url: https://github.com/example/checker\nref: main\n"
        "rev: 13cd627417c91985ff593a705c3945602a09f19d\nthreads: 4\ntimeout: 60\n"
        "disable: false\ndeclines:\n  - init\n  - mathlib\nrun: ./checker \"$IN\"\n"
    )
    assert validate_checker(parse_top_level_yaml(valid_git)) == ([], [])
    assert not validate_checker(parse_top_level_yaml('language: lean\ndescription: >\n  a\n  b\ndeclines: [x, y]\nrun: "ok $IN —"\n'))[0]
    for txt, needle in [
        ("language: rust\nrun: ./c $IN\nextra: 1\n", "unknown"),
        ("language: brainfuck\nrun: ./c $IN\n", "language"),
        ("language: rust\nthreads: 0\nrun: ./c $IN\n", "threads"),
        ("language: rust\nthreads: true\nrun: ./c $IN\n", "threads"),
        ("language: rust\nrun: ./c\n", "$IN"),
        ("language: rust\nurl: https://x\nrev: zzz\nrun: ./c $IN\n", "rev"),
        ("language: rust\ndir: ./x\nurl: https://x\nrun: ./c $IN\n", "mutually exclusive"),
        ("language: rust\nref: main\nrun: ./c $IN\n", "requires 'url'"),
        ("language: rust\ndeclines: [a, a]\nrun: ./c $IN\n", "declines"),
    ]:
        assert any(needle in e for e in validate_checker(parse_top_level_yaml(txt))[0]), (txt, needle)
    with TemporaryDirectory() as tmp:
        p = Path(tmp) / "ok.yaml"
        p.write_text(valid_git, encoding="utf-8")
        assert validate_file(p)["ok"] is True
    print("Self-test passed")


def main() -> int:
    ap = argparse.ArgumentParser(description=__doc__)
    ap.add_argument("paths", nargs="*", type=Path, help="checker YAML file(s) to validate")
    ap.add_argument("--json", action="store_true", help="output JSON report")
    ap.add_argument("--self-test", action="store_true", help="run built-in self-tests")
    args = ap.parse_args()
    if args.self_test:
        self_test(); return 0
    if not args.paths:
        ap.error("provide at least one YAML path or --self-test")
    results = [validate_file(p) for p in args.paths]
    ok = all(r["ok"] for r in results)
    if args.json:
        print(json.dumps({"ok": ok, "results": results}, ensure_ascii=False, indent=2))
    else:
        for r in results:
            print(f"{'PASS' if r['ok'] else 'FAIL'}: {r['path']}")
            for msg in (*[f"  warning: {w}" for w in r["warnings"]], *[f"  error: {e}" for e in r["errors"]]):
                print(msg)
    return 0 if ok else 1


if __name__ == "__main__":
    if hasattr(sys.stdout, "reconfigure"): sys.stdout.reconfigure(encoding="utf-8")
    sys.exit(main())
