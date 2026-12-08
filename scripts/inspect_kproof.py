#!/usr/bin/env python3
"""Audit Goldbach .kproof v1 headers (magic, LEB128 n_names, size, SHA-256)."""

import argparse
import hashlib
import json
from pathlib import Path
import subprocess
import sys
from tempfile import TemporaryDirectory

MAGIC = b"KPRF\x01"
MAX_NAMES = 2_000_000
CHUNK_SIZE = 1024 * 1024


def _decode_leb128_u64(buf: bytes) -> tuple[int | None, str | None]:
    acc = shift = 0
    for idx in range(10):
        if idx >= len(buf):
            return None, "truncated LEB128 n_names"
        b = buf[idx]
        low = b & 0x7F
        if idx == 9 and ((b & 0x80) != 0 or low > 1):
            return None, "LEB128 overflow for u64 n_names"
        acc |= low << shift
        if (b & 0x80) == 0:
            return acc, None
        shift += 7
    return None, "LEB128 exceeds 10-byte u64 limit"


def inspect_file(path: Path) -> dict:
    """Inspect a single .kproof file header without raising exceptions."""
    resolved = Path(path).resolve()
    res = {"path": str(resolved), "bytes": 0, "sha256": None, "ok": False,
           "error": None, "version": None, "n_names": None}
    try:
        hasher, head, total = hashlib.sha256(), bytearray(), 0
        with resolved.open("rb") as fh:
            while chunk := fh.read(CHUNK_SIZE):
                if len(head) < 15:
                    head.extend(chunk[: 15 - len(head)])
                hasher.update(chunk)
                total += len(chunk)
        res["bytes"], res["sha256"] = total, hasher.hexdigest()
    except OSError as exc:
        res["error"] = f"io error: {exc}"
        return res

    if len(head) < len(MAGIC):
        res["error"] = f"truncated header: expected {len(MAGIC)} bytes, got {len(head)}"
        return res
    if bytes(head[: len(MAGIC)]) != MAGIC:
        res["error"] = f"invalid magic: expected {MAGIC!r}, got {bytes(head[:len(MAGIC)])!r}"
        return res
    res["version"] = head[4]
    n_names, err = _decode_leb128_u64(bytes(head[len(MAGIC) :]))
    if err is not None:
        res["error"] = err
        return res
    res["n_names"] = n_names
    if n_names < 1 or n_names > MAX_NAMES:
        res["error"] = f"n_names {n_names} out of range [1, {MAX_NAMES}]"
        return res
    res["ok"] = True
    return res


def collect_paths(inputs: list[Path]) -> list[Path]:
    """Expand directories recursively for *.kproof, deduplicate, and sort."""
    unique: dict[str, Path] = {}
    for raw in inputs:
        rp = Path(raw).resolve()
        if rp.is_dir():
            for child in rp.rglob("*.kproof"):
                if child.is_file():
                    rc = child.resolve()
                    unique[str(rc)] = rc
        else:
            unique[str(rp)] = rp
    return [unique[k] for k in sorted(unique)]


def build_report(records: list[dict]) -> dict:
    ok_count = sum(1 for r in records if r["ok"])
    return {
        "summary": {
            "total": len(records),
            "ok": ok_count,
            "failed": len(records) - ok_count,
            "total_bytes": sum(r["bytes"] for r in records),
            "total_names": sum(r["n_names"] for r in records if r["ok"] and r["n_names"] is not None),
        },
        "files": records,
    }


def format_markdown(report: dict) -> str:
    s = report["summary"]
    lines = ["| Path | OK | Version | n_names | Bytes | SHA256 | Error |",
             "| --- | --- | --- | ---: | ---: | --- | --- |"]
    for r in report["files"]:
        sha = r["sha256"][:12] if r["sha256"] else "-"
        ver = "-" if r["version"] is None else str(r["version"])
        names = "-" if r["n_names"] is None else str(r["n_names"])
        err = (r["error"] or "-").replace("|", "\\|")
        lines.append(f"| {r['path']} | {r['ok']} | {ver} | {names} | {r['bytes']} | {sha} | {err} |")
    lines.append(f"\nSummary: total={s['total']}, ok={s['ok']}, failed={s['failed']}, "
                 f"total_bytes={s['total_bytes']}, total_names={s['total_names']}")
    return "\n".join(lines)


def _encode_leb128(n: int) -> bytes:
    out = bytearray()
    while True:
        b = n & 0x7F
        n >>= 7
        out.append(b | (0x80 if n else 0))
        if not n:
            return bytes(out)


def self_test() -> None:
    script = Path(__file__).resolve()
    with TemporaryDirectory() as tmp:
        root = Path(tmp).resolve()
        sub = root / "nested"
        sub.mkdir()
        good = root / "valid.kproof"
        good.write_bytes(MAGIC + _encode_leb128(42) + b"\x00\x01payload")
        bad_magic = sub / "bad_magic.kproof"
        bad_magic.write_bytes(b"NOPE\x01\x01")
        trunc = sub / "trunc.kproof"
        trunc.write_bytes(MAGIC + b"\x80")
        zero = sub / "zero.kproof"
        zero.write_bytes(MAGIC + b"\x00")
        too_big = root / "too_big.kproof"
        too_big.write_bytes(MAGIC + _encode_leb128(MAX_NAMES + 1))
        overflow = root / "overflow.kproof"
        overflow.write_bytes(MAGIC + b"\x80" * 9 + b"\x02")
        (sub / "ignore.txt").write_text("ignored", encoding="utf-8")
        (empty_dir := root / "empty").mkdir()

        r_good = inspect_file(good)
        assert r_good["ok"] and r_good["version"] == 1 and r_good["n_names"] == 42 and r_good["error"] is None
        assert r_good["bytes"] == len(good.read_bytes()) and len(r_good["sha256"]) == 64
        assert not inspect_file(bad_magic)["ok"] and "magic" in inspect_file(bad_magic)["error"]
        assert not inspect_file(trunc)["ok"] and "truncated" in inspect_file(trunc)["error"]
        assert not inspect_file(zero)["ok"] and "out of range" in inspect_file(zero)["error"]
        assert not inspect_file(too_big)["ok"] and "out of range" in inspect_file(too_big)["error"]
        assert not inspect_file(overflow)["ok"] and "overflow" in inspect_file(overflow)["error"]
        assert not inspect_file(root / "missing.kproof")["ok"]

        p1 = subprocess.run([sys.executable, str(script), "--strict", "--json", str(good)], capture_output=True, text=True)
        assert p1.returncode == 0 and json.loads(p1.stdout)["summary"]["total_names"] == 42
        p2 = subprocess.run([sys.executable, str(script), "--json", str(root), str(good)], capture_output=True, text=True)
        assert p2.returncode == 0
        d2 = json.loads(p2.stdout)
        assert d2["summary"]["total"] == 6 and d2["summary"]["ok"] == 1 and d2["summary"]["failed"] == 5
        p3 = subprocess.run([sys.executable, str(script), "--strict", str(root)], capture_output=True, text=True)
        assert p3.returncode == 1 and "| Path |" in p3.stdout
        p4 = subprocess.run([sys.executable, str(script), "--strict", str(empty_dir)], capture_output=True, text=True)
        assert p4.returncode == 1
    print("Self-test passed")


def main() -> int:
    ap = argparse.ArgumentParser(description=__doc__)
    ap.add_argument("paths", nargs="*", type=Path, help=".kproof files or directories")
    ap.add_argument("--json", action="store_true", help="output structured JSON")
    ap.add_argument("--strict", action="store_true", help="exit 1 if any file fails or none found")
    ap.add_argument("--self-test", action="store_true", help="run built-in self-tests")
    args = ap.parse_args()
    if args.self_test:
        self_test()
        return 0
    if not args.paths:
        ap.error("provide at least one file or directory, or use --self-test")
    records = [inspect_file(p) for p in collect_paths(args.paths)]
    report = build_report(records)
    print(json.dumps(report, ensure_ascii=False, indent=2) if args.json else format_markdown(report))
    if args.strict and (not records or report["summary"]["failed"] > 0):
        return 1
    return 0


if __name__ == "__main__":
    if hasattr(sys.stdout, "reconfigure"):
        sys.stdout.reconfigure(encoding="utf-8")
    sys.exit(main())
