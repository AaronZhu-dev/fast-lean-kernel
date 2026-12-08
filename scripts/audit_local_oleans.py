#!/usr/bin/env python3
"""Read-only auditor for local Lean .olean headers and private/server companion files."""

import argparse
from collections import Counter
import heapq
from io import BytesIO
import json
import os
from pathlib import Path
import stat
import subprocess
import sys
from tempfile import TemporaryDirectory

from inspect_olean_header import HeaderError, LAYOUTS, inspect

HEADER_LIMIT = 6 + max(layout.size for layout in LAYOUTS.values())


def _walk_error(exc):
    raise exc


def audit_tree(root, top):
    versions = Counter()
    git_hashes = Counter()
    lean_versions = Counter()
    corrupt_headers = []
    sizes = []
    total_olean = with_private = with_server = total_bytes = 0

    for dirpath, dirnames, filenames in os.walk(root, onerror=_walk_error):
        dirnames.sort()
        base = Path(dirpath)
        for name in sorted(filenames):
            if not name.endswith(".olean"):
                continue
            path = base / name
            rel = path.relative_to(root).as_posix()
            try:
                info = path.stat()
            except OSError as exc:
                corrupt_headers.append({"path": rel, "error": str(exc)})
                continue
            if not stat.S_ISREG(info.st_mode):
                continue
            total_olean += 1
            total_bytes += info.st_size
            sizes.append((info.st_size, rel))
            if (base / f"{name}.private").is_file():
                with_private += 1
            if (base / f"{name}.server").is_file():
                with_server += 1
            try:
                with path.resolve().open("rb") as stream:
                    hdr = inspect(BytesIO(stream.read(HEADER_LIMIT)))
            except (HeaderError, OSError) as exc:
                err = f"{exc.code}: {exc}" if isinstance(exc, HeaderError) else str(exc)
                corrupt_headers.append({"path": rel, "error": err})
                continue
            versions[str(hdr["format_version"])] += 1
            git_hashes[hdr["git_hash"]] += 1
            lean_ver = hdr["lean_version"] if hdr["lean_version"] is not None else "v1"
            lean_versions[lean_ver] += 1

    corrupt_headers.sort(key=lambda item: item["path"])
    top_largest = [
        {"path": p, "bytes": sz}
        for sz, p in heapq.nsmallest(top, sizes, key=lambda pair: (-pair[0], pair[1]))
    ]
    ok = len(corrupt_headers) == 0 and len(git_hashes) <= 1
    return {
        "root": str(root),
        "ok": ok,
        "total_olean": total_olean,
        "with_private": with_private,
        "with_server": with_server,
        "total_bytes": total_bytes,
        "versions": dict(sorted(versions.items())),
        "git_hashes": dict(sorted(git_hashes.items())),
        "lean_versions": dict(sorted(lean_versions.items())),
        "corrupt_headers": corrupt_headers,
        "top_largest": top_largest,
    }


def render_text(report):
    lines = [
        "# Local .olean Audit",
        f"- root: `{report['root']}`",
        f"- ok: `{report['ok']}`",
        f"- total_olean: `{report['total_olean']}` "
        f"(with_private={report['with_private']}, with_server={report['with_server']})",
        f"- total_bytes: `{report['total_bytes']}`",
        f"- versions: `{report['versions']}`",
        f"- lean_versions: `{report['lean_versions']}`",
        f"- git_hashes: `{report['git_hashes']}`",
        f"- corrupt_headers: `{len(report['corrupt_headers'])}`",
    ]
    for item in report["corrupt_headers"][:20]:
        lines.append(f"  - {item['path']}: {item['error']}")
    if report["top_largest"]:
        lines.append("- top_largest:")
        for item in report["top_largest"]:
            lines.append(f"  - {item['path']}: {item['bytes']} bytes")
    return "\n".join(lines)


def _make_v2(lean_ver, git_hash, payload=b"data"):
    return (
        b"olean\x02\x01"
        + lean_ver.encode("utf-8").ljust(33, b"\0")
        + git_hash.encode("utf-8").ljust(40, b"\0")
        + bytes(8)
        + payload
    )


def _run_cli(*cli_args):
    return subprocess.run(
        [sys.executable, str(Path(__file__).resolve()), *cli_args],
        shell=False, capture_output=True, text=True,
    )


def self_test():
    with TemporaryDirectory() as tmp:
        root = Path(tmp).resolve()
        sub = root / "Init"
        sub.mkdir()
        (root / "A.olean").write_bytes(_make_v2("4.36.0", "a" * 40, b"1" * 16))
        (root / "A.olean.private").write_bytes(b"priv")
        (root / "A.olean.server").write_bytes(b"srv")
        (sub / "B.olean").write_bytes(_make_v2("4.36.0", "a" * 40, b"2" * 64))
        (sub / "B.olean.private").write_bytes(b"priv")
        (sub / "Fake.olean.private").write_bytes(b"not_primary")

        r_ok = _run_cli("--root", str(root), "--top", "1", "--strict", "--json")
        assert r_ok.returncode == 0, r_ok.stderr
        d_ok = json.loads(r_ok.stdout)
        assert d_ok["ok"] is True and d_ok["total_olean"] == 2
        assert d_ok["with_private"] == 2 and d_ok["with_server"] == 1
        assert d_ok["versions"] == {"2": 2} and d_ok["lean_versions"] == {"4.36.0": 2}
        assert len(d_ok["top_largest"]) == 1 and d_ok["top_largest"][0]["path"] == "Init/B.olean"

        (sub / "C.olean").write_bytes(_make_v2("4.36.0", "b" * 40, b"3" * 8))
        r_mix = _run_cli("--root", str(root), "--strict", "--json")
        assert r_mix.returncode == 1
        assert json.loads(r_mix.stdout)["ok"] is False

        (sub / "C.olean").unlink()
        (sub / "Bad.olean").write_bytes(b"badheader")
        r_bad = _run_cli("--root", str(root), "--strict", "--json")
        assert r_bad.returncode == 1
        d_bad = json.loads(r_bad.stdout)
        assert d_bad["ok"] is False and len(d_bad["corrupt_headers"]) == 1
        assert _run_cli("--root", str(root), "--json").returncode == 0

        assert _run_cli("--root", str(root / "missing")).returncode == 2
        assert _run_cli("--root", str(root / "A.olean")).returncode == 2
        assert _run_cli("--root", str(root), "--top", "0").returncode == 2
        assert _run_cli("--root", str(root), "--top", "-3").returncode == 2
    print("self-test passed")


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--root", type=Path, help="root directory containing .olean files")
    parser.add_argument("--top", type=int, default=10, help="number of largest files (default: 10)")
    parser.add_argument("--json", action="store_true", help="emit JSON report")
    parser.add_argument("--strict", action="store_true", help="exit 1 if audit is not ok")
    parser.add_argument("--self-test", action="store_true", help="run synthetic fixture tests")
    args = parser.parse_args()
    if args.self_test:
        self_test()
        return 0
    if args.root is None:
        parser.error("--root is required")
    if args.top <= 0:
        parser.error("--top must be > 0")
    root = args.root.resolve()
    if not root.is_dir():
        parser.error(f"--root must be an existing directory: {args.root}")
    try:
        report = audit_tree(root, args.top)
    except OSError as exc:
        print(f"error: {exc}", file=sys.stderr)
        return 2
    print(json.dumps(report, ensure_ascii=False, indent=2) if args.json else render_text(report))
    return 1 if (args.strict and not report["ok"]) else 0


if __name__ == "__main__":
    if hasattr(sys.stdout, "reconfigure"):
        sys.stdout.reconfigure(encoding="utf-8")
    raise SystemExit(main())
