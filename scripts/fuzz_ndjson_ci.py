#!/usr/bin/env python3
"""NDJSON v3.1.0 mutation differential fuzzing CI gate."""
import argparse, json, math, shutil, subprocess, sys
from pathlib import Path
from tempfile import TemporaryDirectory

OPS = ("bad_bvar", "dup_id", "swap_level_params", "corrupt_nat", "drop_decl", "bad_tag")


def resolve_bin(raw: str | None, label: str, parser: argparse.ArgumentParser) -> str | None:
    if raw is None:
        return None
    p = Path(raw)
    if p.is_file():
        return str(p.resolve())
    found = shutil.which(raw)
    if found:
        return str(Path(found).resolve())
    parser.error(f"{label} not found: {raw}")
    return None


def collect_corpus(corpus: Path, limit: int, parser: argparse.ArgumentParser) -> list[Path]:
    p = corpus.resolve()
    if p.is_file():
        files = [p]
    elif p.is_dir():
        files = sorted((f.resolve() for f in p.rglob("*.ndjson") if f.is_file()), key=str)
    else:
        parser.error(f"--corpus not found: {corpus}")
        return []
    if not files:
        parser.error(f"no .ndjson files found in {corpus}")
    return files[:limit]


def run_checker(cmd: str, ndjson_file: Path, timeout: float) -> tuple[int | None, bool]:
    try:
        proc = subprocess.run([cmd, str(ndjson_file.resolve())], shell=False,
                              stdout=subprocess.DEVNULL, stderr=subprocess.DEVNULL, timeout=timeout)
        return proc.returncode, False
    except subprocess.TimeoutExpired:
        return None, True
    except OSError:
        return -1, False


def run_fuzz(bin_cmd: str, corpus_files: list[Path], oracle_cmd: str | None, count: int,
             seed: int, timeout: float, strict: bool, allow_equivalent: bool) -> dict[str, object]:
    mutator = (Path(__file__).resolve().parent / "mutate_ndjson.py").resolve()
    mutants_run = rejected = accepted = crashes = timeouts = unsound_divergences = 0
    findings: list[dict[str, object]] = []
    with TemporaryDirectory() as tmp:
        tmp_root = Path(tmp).resolve()
        for f_idx, src in enumerate(corpus_files):
            generated, batch = 0, 0
            while generated < count:
                take = min(len(OPS), count - generated)
                ops_arg = "all" if take == len(OPS) else ",".join(OPS[:take])
                out_dir = (tmp_root / f"f{f_idx}_b{batch}").resolve()
                proc = subprocess.run(
                    [sys.executable, str(mutator), "--input", str(src.resolve()), "--out-dir",
                     str(out_dir), "--seed", str(seed + f_idx * 1000 + batch), "--ops", ops_arg, "--json"],
                    shell=False, capture_output=True, text=True, errors="replace", timeout=max(30.0, timeout),
                )
                if proc.returncode != 0:
                    raise RuntimeError(proc.stderr.strip() or f"mutator failed on {src}")
                manifest = json.loads(proc.stdout)
                for entry in manifest["entries"]:
                    mpath = Path(entry["file"]).resolve()
                    mutants_run += 1
                    crc, b_to = run_checker(bin_cmd, mpath, timeout)
                    orc, o_to = run_checker(oracle_cmd, mpath, timeout) if oracle_cmd else (None, False)
                    if (crc is not None and crc < 0) or (orc is not None and orc < 0):
                        crashes += 1
                        kind = "CRASH"
                    elif b_to or o_to:
                        timeouts += 1
                        kind = "TIMEOUT"
                    elif oracle_cmd and orc is not None and orc > 0 and crc == 0:
                        unsound_divergences += 1
                        accepted += 1
                        kind = "UNSOUND_DIVERGENCE"
                    elif crc == 0:
                        accepted += 1
                        kind = "ACCEPTED_MUTANT"
                    else:
                        rejected += 1
                        kind = None
                    if kind:
                        findings.append({"kind": kind, "source": str(src), "op": entry["op"], "bin_rc": crc, "oracle_rc": orc})
                generated += len(manifest["entries"])
                batch += 1
    anomalies = timeouts + (0 if allow_equivalent else accepted)
    ok = mutants_run > 0 and crashes == 0 and unsound_divergences == 0 and (not strict or anomalies == 0)
    return {
        "files_tested": len(corpus_files), "mutants_run": mutants_run, "rejected": rejected,
        "accepted": accepted, "crashes": crashes, "timeouts": timeouts,
        "unsound_divergences": unsound_divergences, "strict": strict,
        "allow_equivalent": allow_equivalent, "ok": ok, "findings": findings,
    }


def self_test() -> None:
    sample = "\n".join([
        '{"meta":{"format":{"version":"3.1.0"}}}', '{"in":1,"str":{"pre":0,"str":"T"}}',
        '{"in":2,"str":{"pre":0,"str":"f"}}', '{"in":3,"str":{"pre":0,"str":"u"}}',
        '{"il":1,"param":3}', '{"ie":0,"sort":0}', '{"ie":1,"bvar":0}', '{"ie":2,"natVal":"42"}',
        '{"ie":3,"const":{"name":2,"us":[]}}', '{"axiom":{"name":1,"type":0,"levelParams":[3],"isUnsafe":false}}',
        '{"def":{"name":2,"type":0,"value":2,"levelParams":[3],"all":[2],"hints":"opaque","safety":"safe"}}',
    ]) + "\n"
    self_path = str(Path(__file__).resolve())
    run_self = lambda *a: subprocess.run([sys.executable, self_path, *a], shell=False, capture_output=True, text=True)
    with TemporaryDirectory() as tmp:
        root = Path(tmp).resolve()
        seed_file = (root / "seed.ndjson").resolve()
        seed_file.write_text(sample, encoding="utf-8")
        good, bad_acc, bad_crash = (root / "good.py").resolve(), (root / "acc.py").resolve(), (root / "crash.py").resolve()
        good.write_text(f"#!{sys.executable}\nimport sys\nsys.exit(1)\n", encoding="utf-8")
        bad_acc.write_text(f"#!{sys.executable}\nimport sys\nsys.exit(0 if 'bad_tag' in sys.argv[1] else 1)\n", encoding="utf-8")
        bad_crash.write_text(f"#!{sys.executable}\nimport os, signal\nos.kill(os.getpid(), signal.SIGABRT)\n", encoding="utf-8")
        slow = (root / "slow.py").resolve()
        slow.write_text(f"#!{sys.executable}\nimport time\ntime.sleep(2)\n", encoding="utf-8")
        for p in (good, bad_acc, bad_crash, slow):
            p.chmod(0o755)
        r_pass = run_self("--bin", str(good), "--corpus", str(root), "--limit", "1", "--json")
        d_pass = json.loads(r_pass.stdout)
        assert r_pass.returncode == 0 and d_pass["ok"] is True and d_pass["rejected"] == 6 and d_pass["mutants_run"] == 6
        r_uns = run_self("--bin", str(bad_acc), "--oracle", str(good), "--corpus", str(seed_file), "--json")
        d_uns = json.loads(r_uns.stdout)
        assert r_uns.returncode == 1 and d_uns["ok"] is False and d_uns["unsound_divergences"] == 1
        r_strict = run_self("--bin", str(bad_acc), "--corpus", str(seed_file), "--strict", "--json")
        assert r_strict.returncode == 1 and json.loads(r_strict.stdout)["accepted"] == 1
        r_eq = run_self("--bin", str(bad_acc), "--corpus", str(seed_file), "--strict", "--allow-equivalent", "--json")
        assert r_eq.returncode == 0 and json.loads(r_eq.stdout)["ok"] is True
        r_to = run_self("--bin", str(slow), "--corpus", str(seed_file), "--count", "1", "--timeout", "0.1", "--strict", "--json")
        assert r_to.returncode == 1 and json.loads(r_to.stdout)["timeouts"] == 1
        r_cr = run_self("--bin", str(bad_crash), "--corpus", str(seed_file), "--json")
        d_cr = json.loads(r_cr.stdout)
        assert r_cr.returncode == 1 and d_cr["ok"] is False and d_cr["crashes"] == 6
        for bad_args in (["--bin", str(good)], ["--bin", str(root / "missing"), "--corpus", str(seed_file)],
                         ["--bin", str(good), "--corpus", str(root / "none.ndjson")],
                         ["--bin", str(good), "--corpus", str(seed_file), "--limit", "0"]):
            assert run_self(*bad_args).returncode == 2
    print("Self-test passed")


def main() -> int:
    p = argparse.ArgumentParser(description=__doc__)
    p.add_argument("--bin", help="candidate checker binary path")
    p.add_argument("--corpus", type=Path, help="valid NDJSON file or directory")
    p.add_argument("--oracle", help="optional oracle checker binary path")
    p.add_argument("--limit", type=int, default=10, help="max corpus files to test (default: 10)")
    p.add_argument("--seed", type=int, default=42, help="deterministic RNG seed (default: 42)")
    p.add_argument("--count", type=int, default=6, help="mutants generated per file (default: 6)")
    p.add_argument("--timeout", type=float, default=15.0, help="per-invocation timeout seconds (default: 15.0)")
    p.add_argument("--allow-equivalent", action="store_true", help="do not fail strict mode on ACCEPTED_MUTANT")
    p.add_argument("--strict", action="store_true", help="exit 1 on any timeout or unallowed accepted mutant")
    p.add_argument("--json", action="store_true", help="emit JSON report to stdout")
    p.add_argument("--self-test", action="store_true", help="run built-in self-test suite")
    args = p.parse_args()
    if args.self_test:
        self_test()
        return 0
    if not args.bin or not args.corpus or args.limit <= 0 or args.count <= 0 or not math.isfinite(args.timeout) or args.timeout <= 0:
        p.error("invalid or missing required arguments")
    bin_cmd = resolve_bin(args.bin, "--bin", p)
    oracle_cmd = resolve_bin(args.oracle, "--oracle", p)
    corpus_files = collect_corpus(args.corpus, args.limit, p)
    try:
        report = run_fuzz(bin_cmd, corpus_files, oracle_cmd, args.count, args.seed,
                          args.timeout, args.strict, args.allow_equivalent)
    except (RuntimeError, OSError, ValueError) as exc:
        print(f"error: {exc}", file=sys.stderr)
        return 2
    if args.json:
        print(json.dumps(report, ensure_ascii=False))
    else:
        print(f"Fuzz NDJSON CI: {'PASS' if report['ok'] else 'FAIL'} "
              f"(files={report['files_tested']}, mutants={report['mutants_run']}, rejected={report['rejected']}, "
              f"accepted={report['accepted']}, crashes={report['crashes']}, timeouts={report['timeouts']}, "
              f"unsound={report['unsound_divergences']})")
        for f in report["findings"]:
            print(f"  [{f['kind']}] {f['op']} {f['source']} (bin={f['bin_rc']}, oracle={f['oracle_rc']})")
    return 0 if report["ok"] else 1


if __name__ == "__main__":
    if hasattr(sys.stdout, "reconfigure"):
        sys.stdout.reconfigure(encoding="utf-8")
    sys.exit(main())
