#!/usr/bin/env python3
"""Scan a Lean .olean directory tree to emit a manifest and optional constants-map JSON."""

import argparse
import json
from pathlib import Path
import struct
import subprocess
import sys
from tempfile import TemporaryDirectory

_SCRIPTS_DIR = Path(__file__).resolve().parent
if str(_SCRIPTS_DIR) not in sys.path:
    sys.path.insert(0, str(_SCRIPTS_DIR))

import inspect_olean_header  # noqa: E402

try:
    import inspect_olean_region  # noqa: E402
except ImportError:
    inspect_olean_region = None


def read_constants_count(path: Path) -> int | None:
    """Read ModuleData.constants array length via inspect_olean_region, or None on fallback."""
    if inspect_olean_region is None:
        return None
    try:
        report, status = inspect_olean_region.run(path, 1)
    except Exception:
        return None
    if status != 0:
        return None
    root = report.get("root")
    fields = root.get("fields") if isinstance(root, dict) and root.get("kind") == "ctor" else None
    if not isinstance(fields, list) or len(fields) < 3:
        return None
    constants = fields[2]
    size = constants.get("size") if isinstance(constants, dict) and constants.get("kind") == "array" else None
    return size if type(size) is int and size >= 0 else None


def scan_manifest(root: Path) -> dict:
    """Walk root for primary *.olean files and collect header, sibling, and constant metadata."""
    resolved = root.resolve()
    olean_files = sorted(
        (p for p in resolved.rglob("*.olean")
         if p.is_file() and not p.name.endswith((".olean.private", ".olean.server"))),
        key=lambda p: p.relative_to(resolved).as_posix(),
    )
    modules = []
    for path in olean_files:
        module = ".".join(path.relative_to(resolved).with_suffix("").parts)
        has_private = path.with_name(path.name + ".private").is_file()
        has_server = path.with_name(path.name + ".server").is_file()
        file_bytes = path.stat().st_size
        version = lean_version = None
        try:
            with path.open("rb") as stream:
                header = inspect_olean_header.inspect(stream)
            version = header.get("format_version")
            lean_version = header.get("lean_version")
            file_bytes = header.get("file_bytes", file_bytes)
        except (inspect_olean_header.HeaderError, OSError):
            pass
        constants = read_constants_count(path) if version is not None else None
        modules.append({
            "module": module, "bytes": file_bytes, "version": version, "lean_version": lean_version,
            "has_private": has_private, "has_server": has_server, "constants": constants,
        })
    return {
        "root": str(resolved), "total_modules": len(modules),
        "total_bytes": sum(m["bytes"] for m in modules),
        "with_private": sum(1 for m in modules if m["has_private"]),
        "with_server": sum(1 for m in modules if m["has_server"]),
        "modules": modules,
    }


def format_markdown(manifest: dict) -> str:
    """Render a concise human-readable Markdown summary of the manifest."""
    lines = [
        f"# .olean Manifest ({manifest['root']})", "",
        f"- total_modules: {manifest['total_modules']}", f"- total_bytes: {manifest['total_bytes']}",
        f"- with_private: {manifest['with_private']}", f"- with_server: {manifest['with_server']}", "",
        "| Module | Bytes | Version | Lean | Private | Server | Constants |",
        "| --- | ---: | ---: | --- | --- | --- | ---: |",
    ]
    for m in manifest["modules"][:30]:
        ver = str(m["version"]) if m["version"] is not None else "—"
        consts = str(m["constants"]) if m["constants"] is not None else "—"
        lines.append(f"| {m['module']} | {m['bytes']} | {ver} | {m['lean_version'] or '—'} | "
                     f"{'yes' if m['has_private'] else 'no'} | {'yes' if m['has_server'] else 'no'} | {consts} |")
    if len(manifest["modules"]) > 30:
        lines.append(f"\n... and {len(manifest['modules']) - 30} more modules")
    return "\n".join(lines)


def _synthetic_region_bytes(base_addr: int, header_len: int, const_count: int) -> bytes:
    """Build a minimal valid ModuleData Compact Region with const_count constants."""
    region_base = base_addr + header_len
    obj = lambda tag, cs_sz, other: struct.pack("<iHBB", 0, cs_sz, other, tag)
    blob = b""

    def add(chunk: bytes) -> int:
        nonlocal blob
        ptr = region_base + 8 + len(blob)
        blob += chunk
        return ptr

    empty_arr = add(obj(246, 1, 0) + struct.pack("<QQ", 0, 0))
    const_arr = add(obj(246, 1, 0) + struct.pack("<QQ", const_count, const_count) + struct.pack(f"<{const_count}Q", *([1] * const_count)))
    root_ptr = add(obj(0, 56, 5) + struct.pack("<5Q", empty_arr, const_arr, const_arr, empty_arr, empty_arr) + b"\x00" * 8)
    return struct.pack("<Q", root_ptr) + blob


def self_test() -> None:
    """Exercise synthetic v2 fixtures, CLI flags, error exits, and Init toolchain corpus."""
    address = bytes.fromhex("00 00 11 22 33 44 00 00")
    base_addr = struct.unpack("<Q", address)[0]
    v2 = b"olean\x02\x01" + b"4.36.0".ljust(33, b"\0") + (b"abcde01234" * 4) + address
    payload, script = b"payload" * 16, str(Path(__file__).resolve())

    with TemporaryDirectory() as tmp:
        root = Path(tmp) / "corpus"
        (root / "Init").mkdir(parents=True)
        (root / "Init" / "Prelude.olean").write_bytes(v2 + payload)
        (root / "Init" / "Prelude.olean.private").write_bytes(b"priv")
        (root / "Init" / "Prelude.olean.server").write_bytes(b"srv")
        cmap1 = Path(tmp) / "cmap1.json"
        res1 = subprocess.run([sys.executable, script, "--root", str(root), "--constants-map", str(cmap1), "--json"], capture_output=True, text=True)
        assert res1.returncode == 0, res1.stderr
        m1 = json.loads(res1.stdout)
        assert (m1["total_modules"], m1["total_bytes"], m1["with_private"], m1["with_server"]) == (1, len(v2 + payload), 1, 1)
        assert m1["modules"][0] == {"module": "Init.Prelude", "bytes": len(v2 + payload), "version": 2,
                                    "lean_version": "4.36.0", "has_private": True, "has_server": True, "constants": None}
        assert json.loads(cmap1.read_text(encoding="utf-8")) == {}

        (root / "Sub").mkdir()
        (root / "Sub" / "WithConst.olean").write_bytes(v2 + _synthetic_region_bytes(base_addr, len(v2), 3))
        cmap2 = Path(tmp) / "cmap2.json"
        res2 = subprocess.run([sys.executable, script, "--root", str(root), "--constants-map", str(cmap2), "--json"], capture_output=True, text=True)
        assert res2.returncode == 0, res2.stderr
        m2 = json.loads(res2.stdout)
        assert [x["module"] for x in m2["modules"]] == ["Init.Prelude", "Sub.WithConst"]
        assert m2["modules"][1]["constants"] == 3 and not m2["modules"][1]["has_private"]
        assert json.loads(cmap2.read_text(encoding="utf-8")) == {"Sub.WithConst": 3}

        res_md = subprocess.run([sys.executable, script, "--root", str(root)], capture_output=True, text=True)
        assert res_md.returncode == 0 and "Init.Prelude" in res_md.stdout
        assert subprocess.run([sys.executable, script, "--root", str(Path(tmp) / "missing")], capture_output=True).returncode == 2
        assert subprocess.run([sys.executable, script, "--root", str(root), "--constants-map", "../bad.json"], capture_output=True).returncode == 2

        init_dir = Path("/root/AI4S/workspace/toolchain/lib/lean/Init")
        if init_dir.is_dir():
            init_cmap = Path(tmp) / "init_cmap.json"
            res_init = subprocess.run([sys.executable, script, "--root", str(init_dir), "--constants-map", str(init_cmap), "--json"], capture_output=True, text=True)
            assert res_init.returncode == 0, res_init.stderr
            init_m = json.loads(res_init.stdout)
            init_map = json.loads(init_cmap.read_text(encoding="utf-8"))
            assert init_m["total_modules"] > 0 and init_m["total_bytes"] > 0 and init_map.get("Prelude", 0) > 0
            print(f"Init summary: modules={init_m['total_modules']} bytes={init_m['total_bytes']} "
                  f"with_private={init_m['with_private']} with_server={init_m['with_server']} mapped={len(init_map)}")
    print("self-test passed")


def main(argv: list[str] | None = None) -> int:
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--root", type=Path, help="directory tree containing .olean files")
    parser.add_argument("--constants-map", type=Path, metavar="OUT.json", help="write {Module.Name: int} JSON")
    parser.add_argument("--json", action="store_true", help="emit manifest JSON")
    parser.add_argument("--self-test", action="store_true", help="run built-in self-tests")
    args = parser.parse_args(argv)
    if args.self_test:
        self_test()
        return 0
    if args.root is None:
        parser.error("--root is required")
    root = args.root.resolve()
    if not root.is_dir():
        parser.error(f"--root must be an existing directory: {args.root}")
    cmap_path = None
    if args.constants_map is not None:
        if ".." in args.constants_map.parts:
            parser.error("--constants-map must not contain '..'")
        cmap_path = args.constants_map.resolve()
    manifest = scan_manifest(root)
    if cmap_path is not None:
        cmap = {m["module"]: m["constants"] for m in manifest["modules"] if type(m["constants"]) is int and m["constants"] >= 0}
        cmap_path.parent.mkdir(parents=True, exist_ok=True)
        cmap_path.write_text(json.dumps(cmap, indent=2, ensure_ascii=False) + "\n", encoding="utf-8")
    print(json.dumps(manifest, indent=2, ensure_ascii=False) if args.json else format_markdown(manifest))
    return 0


if __name__ == "__main__":
    if hasattr(sys.stdout, "reconfigure"):
        sys.stdout.reconfigure(encoding="utf-8")
    raise SystemExit(main())
