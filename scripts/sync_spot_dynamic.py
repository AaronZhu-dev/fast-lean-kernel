#!/usr/bin/env python3
"""Sync local workspace with an active Spot VM read dynamically from spot_state.json."""

import argparse
import ipaddress
import json
from pathlib import Path
import re
import shlex
import subprocess
import sys
from tempfile import TemporaryDirectory

DEFAULT_STATE = Path.home() / ".config" / "fast-lean-kernel" / "spot_state.json"
DEFAULT_REMOTE = "~/fast-lean-kernel/"
DEFAULT_EXCLUDES = ("target/", ".git/", "__pycache__/")
USER_RE = re.compile(r"^[a-zA-Z0-9._-]+$")


class ConfigError(Exception):
    """Raised when CLI input or spot_state.json validation fails."""


def default_local_dir() -> Path:
    root = Path(__file__).resolve().parent.parent
    return root if (root / ".git").exists() else Path.cwd()


def validate_user(user: str) -> str:
    if not USER_RE.fullmatch(user) or user.startswith("-"):
        raise ConfigError(f"invalid --user value: {user!r}")
    return user


def load_spot_state(state_path: Path, dry_run: bool) -> dict[str, str]:
    resolved = state_path.expanduser()
    if not resolved.is_file():
        raise ConfigError(f"state file not found: {resolved}")
    try:
        data = json.loads(resolved.read_text(encoding="utf-8"))
    except (OSError, json.JSONDecodeError) as exc:
        raise ConfigError(f"failed to parse state file {resolved}: {exc}") from exc
    if not isinstance(data, dict):
        raise ConfigError("spot_state.json root must be a JSON object")

    raw_ip = data.get("public_ip")
    if not isinstance(raw_ip, str) or not raw_ip.strip():
        raise ConfigError("missing or empty public_ip in spot_state.json")
    try:
        ip_obj = ipaddress.ip_address(raw_ip.strip())
    except ValueError as exc:
        raise ConfigError(f"invalid public_ip in spot_state.json: {raw_ip!r}") from exc

    raw_key = data.get("key_path")
    if not isinstance(raw_key, str) or not raw_key.strip():
        raise ConfigError("missing or empty key_path in spot_state.json")
    key_path = Path(raw_key.strip()).expanduser()
    if not dry_run and not key_path.is_file():
        raise ConfigError(f"SSH key file not found: {key_path}")

    instance_id = data.get("instance_id", "")
    if not isinstance(instance_id, str):
        instance_id = str(instance_id)
    return {"public_ip": str(ip_obj), "ip_version": str(ip_obj.version), "key_path": str(key_path), "instance_id": instance_id}


def build_rsync_argv(
    direction: str, state: dict[str, str], user: str, local_dir: Path, remote_dir: str, extra_excludes: list[str]
) -> tuple[list[str], str]:
    host_ip = f"[{state['public_ip']}]" if state["ip_version"] == "6" else state["public_ip"]
    host = f"{user}@{host_ip}"
    local_spec = f"{str(local_dir.expanduser().resolve()).rstrip('/')}/"
    remote_spec = f"{host}:{remote_dir.rstrip('/')}/"
    ssh_cmd = shlex.join(["ssh", "-i", state["key_path"], "-o", "StrictHostKeyChecking=accept-new"])

    excludes = list(DEFAULT_EXCLUDES)
    for pat in extra_excludes:
        if pat and pat not in excludes:
            excludes.append(pat)

    argv = ["rsync", "-az"]
    for pat in excludes:
        argv.extend(["--exclude", pat])
    src, dst = (local_spec, remote_spec) if direction == "push" else (remote_spec, local_spec)
    argv.extend(["-e", ssh_cmd, src, dst])
    return argv, host


def run_sync(args: argparse.Namespace) -> int:
    user = validate_user(args.user)
    state = load_spot_state(args.state, dry_run=args.dry_run)
    argv, host = build_rsync_argv(args.direction, state, user, args.local, args.remote, args.exclude)

    executed = False
    rc = 0
    if not args.dry_run:
        rc = subprocess.run(argv, shell=False, check=False).returncode
        executed = True

    payload: dict[str, object] = {
        "direction": args.direction,
        "host": host,
        "instance_id": state["instance_id"],
        "key_path": state["key_path"],
        "argv": argv,
        "executed": executed,
    }
    if executed:
        payload["returncode"] = rc
    if args.json:
        print(json.dumps(payload, ensure_ascii=False, indent=2))
    else:
        tag = "DRY-RUN" if args.dry_run else "SYNC"
        print(f"[{tag}] direction={args.direction} host={host} instance={state['instance_id']} key={state['key_path']}")
        print(f"argv={argv}")
    return rc


def _run_cli(cli_args: list[str]) -> subprocess.CompletedProcess[str]:
    return subprocess.run([sys.executable, __file__, *cli_args], shell=False, capture_output=True, text=True, errors="replace")


def self_test() -> None:
    test_ip = ".".join(map(str, (198, 51, 100, 42)))
    with TemporaryDirectory() as tmp:
        root = Path(tmp)
        local_dir = root / "repo"
        local_dir.mkdir()
        key_file = root / "spot.pem"
        key_file.write_text("dummy-key", encoding="utf-8")
        state_file = root / "spot_state.json"
        state_file.write_text(
            json.dumps({"region": "ap-shanghai", "instance_id": "ins-selftest", "public_ip": test_ip, "key_path": str(key_file)}),
            encoding="utf-8",
        )

        r_push = _run_cli(["push", "--state", str(state_file), "--local", str(local_dir), "--dry-run", "--json"])
        assert r_push.returncode == 0, r_push.stderr
        d_push = json.loads(r_push.stdout)
        assert d_push["direction"] == "push" and d_push["host"] == f"ubuntu@{test_ip}"
        assert d_push["instance_id"] == "ins-selftest" and d_push["key_path"] == str(key_file) and d_push["executed"] is False
        assert d_push["argv"][:2] == ["rsync", "-az"] and all(x in d_push["argv"] for x in ("target/", ".git/", "__pycache__/"))
        assert d_push["argv"][-2] == f"{local_dir.resolve()}/" and d_push["argv"][-1] == f"ubuntu@{test_ip}:~/fast-lean-kernel/"

        r_pull = _run_cli(["pull", "--state", str(state_file), "--local", str(local_dir), "--exclude", "*.olean", "--dry-run", "--json"])
        assert r_pull.returncode == 0, r_pull.stderr
        d_pull = json.loads(r_pull.stdout)
        assert d_pull["direction"] == "pull" and "*.olean" in d_pull["argv"]
        assert d_pull["argv"][-2] == f"ubuntu@{test_ip}:~/fast-lean-kernel/" and d_pull["argv"][-1] == f"{local_dir.resolve()}/"

        r_txt = _run_cli(["push", "--state", str(state_file), "--local", str(local_dir), "--dry-run"])
        assert r_txt.returncode == 0 and "[DRY-RUN]" in r_txt.stdout

        bad_json = root / "bad.json"
        bad_json.write_text("{broken", encoding="utf-8")
        bad_ip = root / "bad_ip.json"
        bad_ip.write_text(json.dumps({"public_ip": "not-an-ip", "key_path": str(key_file)}), encoding="utf-8")
        missing_key = root / "missing_key.json"
        missing_key.write_text(json.dumps({"public_ip": test_ip, "key_path": str(root / "nope.pem")}), encoding="utf-8")
        for bad_args in (
            ["push", "--state", str(root / "missing.json"), "--dry-run"],
            ["push", "--state", str(bad_json), "--dry-run"],
            ["push", "--state", str(bad_ip), "--dry-run"],
            ["push", "--state", str(state_file), "--user", "bad;user", "--dry-run"],
            ["push", "--state", str(missing_key)],
        ):
            assert _run_cli(bad_args).returncode == 2, bad_args
    print("Self-test passed")


def build_parser() -> argparse.ArgumentParser:
    ap = argparse.ArgumentParser(description="Dynamically sync workspace with Spot VM via spot_state.json")
    ap.add_argument("direction", nargs="?", choices=("push", "pull"), default="push", help="sync direction (default: push)")
    ap.add_argument("--state", type=Path, default=DEFAULT_STATE, help="path to spot_state.json")
    ap.add_argument("--user", default="ubuntu", help="SSH user (default: ubuntu)")
    ap.add_argument("--local", type=Path, default=default_local_dir(), help="local workspace directory")
    ap.add_argument("--remote", default=DEFAULT_REMOTE, help="remote workspace directory")
    ap.add_argument("--exclude", action="append", default=[], help="extra rsync exclude pattern (repeatable)")
    ap.add_argument("--dry-run", action="store_true", help="print constructed rsync argv without executing")
    ap.add_argument("--json", action="store_true", help="output structured JSON")
    ap.add_argument("--self-test", action="store_true", help="run built-in self-tests")
    return ap


def main() -> int:
    args = build_parser().parse_args()
    if args.self_test:
        self_test()
        return 0
    try:
        return run_sync(args)
    except ConfigError as exc:
        print(f"ERROR: {exc}", file=sys.stderr)
        return 2


if __name__ == "__main__":
    sys.exit(main())
