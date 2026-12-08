# `lean-kernel-arena` 官方提交与合规检查清单 (`SUBMISSION_CHECKLIST.md`)

> **适用目标**：向 [`leanprover/lean-kernel-arena`](https://github.com/leanprover/lean-kernel-arena) 提交或更新 `checkers/fast-lean-kernel.yaml` PR 前的**强制 10 项机械门禁**。  
> **配置文件真源**：[`docs/arena/fast-lean-kernel.yaml`](./fast-lean-kernel.yaml)  
> **默认约定**：以下所有命令均在仓库根目录执行；`~/arena-assets`（或 `/root/fast-lean-kernel-assets`）为本地 Arena 语料库根目录，`$ARENA_REPO` 为本地 `leanprover/lean-kernel-arena` 克隆路径。

---

## 总览速查矩阵

| # | 检查域 | 核心工具 / 证据源 | 阻塞级通过标准 |
| :---: | :--- | :--- | :--- |
| 1 | Soundness 绝对红线 | `scripts/run_arena_bench.py`, `tests/redteam_soundness_m4.rs`, `scripts/audit_bad98_coverage.py` | `98/98 bad` = `0` 误放行 + `redteam_soundness_m4` `39/39 PASS` |
| 2 | Correctness 全覆盖与退出码契约 | `scripts/arena_manifest.py`, `tests/cli_e2e.rs`, Arena `lka` | `140/140 good` + 全量 266 `.ndjson` + `trustCompiler` 严格退出码 `2` |
| 3 | Schema 静态校验 | `schemas/checker.json` + Python/YAML 校验器 | `additionalProperties: false`、`oneOf` 命中 Git 检查器、40 位 `rev`、`threads == -j`、含 `"$IN"` |
| 4 | 干净环境可复现构建 | `Cargo.toml`, `Cargo.lock`, `cargo build --release --locked` | `Cargo.lock` 同步、`0` 外部非 Cargo 依赖、离线/在线均可通过 |
| 5 | 栈深度与防 OOM 边界 | 显式堆工作栈、`src/kernel/nat_fast.rs`, `panic = "abort"` | 深嵌套/超大 `pow`/`shl` DoS 无 `SIGSEGV`、无 OOM 误报 exit `1` |
| 6 | 性能基线与 Top-K 回归 | `scripts/flywheel_run.py`, `scripts/bench_diff.py`, `scripts/compare_arena_leaderboard.py` | 零退化（`bench_diff` exit `0`）、无超时/崩溃、预算达标 |
| 7 | `.olean` / `Init` / `Std` 一致性 | `scripts/bench_leck_baseline.py`, `scripts/bench_olean_suite.py`, `scripts/render_olean_vs_leck.py` | 与官方 `leanchecker --fresh` 判定一致且性能/RSS 达标 |
| 8 | PGO / LTO 构建与容器兼容性 | `Cargo.toml` (`lto = "fat"`), `scripts/pgo.sh`, Arena `flake.nix` | Arena `build` 不依赖 `rustup`/`llvm-profdata`/外网下载 |
| 9 | 文档与仓库卫生门禁 | `scripts/audit_repo_hygiene.py`, `scripts/check_repo_docs.py`, `scripts/run_scripts_selftest.py` | Hygiene `--strict` PASS；新增文档 `0` 缺失引用；脚本自检全绿 |
| 10 | 官方 PR 模板与版本更新流程 | `docs/arena/fast-lean-kernel.yaml`, `docs/BENCHMARK_HISTORY.md` | `rev` 与 `git rev-parse HEAD` 对齐、PR 附实测成绩单 |

---

## 1. Soundness 绝对红线（P0 零容忍）

**目的**：确保 `fast-lean-kernel` 在默认和与 Arena 一致的 `--threads 4` / `--strict-arena` 配置下，对所有非法证明和已知 CVE 攻击面保持 `0` 误放行（`UNSOUND_FALSE_ACCEPT == 0`）。

### 执行命令
```bash
cargo build --release --locked
cargo test --release --locked --test redteam_soundness_m4

# 注：保持 jobs * threads <= CPU 核数（如 48C 上 --threads 4 --jobs 8），避免与 Arena 槽位约定冲突导致超时
python3 scripts/run_arena_bench.py \
  --bin ./target/release/fast-lean-kernel \
  --tests ~/arena-assets \
  --threads 4 \
  --jobs 8 \
  --timeout 120 \
  --out-json /tmp/arena_4t.json

python3 scripts/audit_bad98_coverage.py \
  --tests ~/arena-assets \
  --bench-json /tmp/arena_4t.json
```

### 通过标准
- `tests/redteam_soundness_m4.rs`：**`39 passed; 0 failed`**（覆盖 DefEq 非传递防线、`.proj` 矩阵、1+14 原生 `Nat` DoS 防线、1/2/4/8 线程并行隔离、归纳块/嵌套归纳/正性/注解伪造）。
- `scripts/run_arena_bench.py`：`summary.bad.PASS == 98`，`summary.bad.UNSOUND_FALSE_ACCEPT` 不存在（`0`），`unsound == []`，`CRASH == 0`，`TIMEOUT == 0`。
- `scripts/audit_bad98_coverage.py`：退出码 `0`，A–I 九大攻击域 `98/98` 全拦截（对照 `docs/audits/BAD_98_TAXONOMY.md`）。

---

## 2. Correctness 全覆盖与 Exit Code 契约

**目的**：验证 `140/140 good`、全量 266 个 `.ndjson`（含 `lean-kernel-arena/tests/` 内 28 个静态导出的 `bugs/`/`corner-cases/`/`other/`），以及 `lean-kernel-arena` 的退出码契约（`0` = accept、`1` = reject、`2` = decline、`>=3` or signal = error）。

### 执行命令
```bash
# 1) 校验 98 bad + 140 good = 238 语料完整性与 SHA-256 指纹
python3 scripts/arena_manifest.py ~/arena-assets

# 2) 验证 `140/140 good`（基于上一步生成的 /tmp/arena_4t.json）
python3 -c '
import json
d = json.load(open("/tmp/arena_4t.json"))
assert d["summary"]["bad"] == {"PASS": 98}, d["summary"]
assert d["summary"]["good"] == {"PASS": 140}, d["summary"]
print("Arena 238 PASS: 98/98 bad, 140/140 good")
'

# 3) 验证 CLI E2E 与 Lean.trustCompiler 严格退出码 2 契约
cargo test --release --locked --test cli_e2e -- ndjson_trust_compiler_strict_arena_exits_two
cargo test --release --locked --test cli_e2e

# 4) 验证全量 266 .ndjson（140 good + 98 bad + 28 lean-kernel-arena/tests 静态用例）及官方 lka 联调
find "$ARENA_REPO/tests" -name '*.ndjson' | sort | while read -r f; do
  IN="$f" /bin/sh -c './target/release/fast-lean-kernel --strict-arena -j 4 "$IN"' >/dev/null 2>&1
  rc=$?
  echo "rc=$rc $f"
  test "$rc" -le 2
done
```

若本机已安装 `lean-kernel-arena` 依赖（`uv` 或 Nix `devShell`），在 `$ARENA_REPO` 中执行真实检查器端到端验收：
```bash
cp docs/arena/fast-lean-kernel.yaml "$ARENA_REPO/checkers/fast-lean-kernel.yaml"
(
  cd "$ARENA_REPO"
  ./lka.py build-checker fast-lean-kernel
  ./lka.py build-test
  ./lka.py run --checker fast-lean-kernel
)
```

### 通过标准
- `scripts/arena_manifest.py` 退出码 `0`（`bad=98 good=140 total=238 [OK]`）。
- `summary.good.PASS == 140`（`FALSE_REJECT == 0`，`DECLINED == 0`）。
- `tests/cli_e2e.rs` 全绿：在 `--strict-arena` 下 `Lean.trustCompiler` / `Lean.ofReduceBool` / `Lean.ofReduceNat` 严格返回退出码 **`2`**（`DECLINED:`），`unsafe`/`partial` 严格返回退出码 **`1`**（`REJECTED:`）。
- 266 个 `.ndjson` 全量遍历无任何非 `{0, 1, 2}` 异常退出或超时；在 `$ARENA_REPO` 联调中 `good`/`bad`/`perf` 及目标大型语料符合预期。

---

## 3. Schema 静态校验（`schemas/checker.json`）

**目的**：确保 `docs/arena/fast-lean-kernel.yaml` 100% 满足 `lean-kernel-arena` 的 `schemas/checker.json`（Draft-07 Schema、`additionalProperties: false`、`oneOf`、`rev` 格式、`threads` 槽位与 `$IN` 变量）。

### 执行命令
```bash
python3 - "$ARENA_REPO/schemas/checker.json" docs/arena/fast-lean-kernel.yaml <<'PY'
import json, re, sys, yaml
from pathlib import Path

schema_path = Path(sys.argv[1])
cfg_path = Path(sys.argv[2])
cfg = yaml.safe_load(cfg_path.read_text(encoding="utf-8"))
assert isinstance(cfg, dict), "YAML root must be a mapping"

allowed = {
    "version", "language", "description", "url", "ref", "rev",
    "dir", "build", "run", "timeout", "disable", "declines", "threads",
}
extra = set(cfg) - allowed
assert not extra, f"disallowed top-level keys: {sorted(extra)}"
assert {"run", "language"} <= set(cfg), "missing required key(s)"
assert {"url", "run"} <= set(cfg) and "dir" not in cfg, "must match Git repository checker oneOf branch"
assert cfg["language"] == "rust", f"unexpected language: {cfg['language']}"
assert re.fullmatch(r"[a-fA-F0-9]{40}", cfg["rev"]), f"rev must be 40-char hex SHA: {cfg['rev']}"
assert type(cfg.get("threads")) is int and cfg["threads"] >= 1, "threads must be integer >= 1"
assert "--strict-arena" in cfg["run"], "run must pass --strict-arena"
assert "$IN" in cfg["run"], "run must reference $IN"
m = re.search(r"(?:-j|--threads)(?:=|\s+)(\d+)", cfg["run"])
assert m and int(m.group(1)) == cfg["threads"], f"-j/--threads ({m and m.group(1)}) != threads ({cfg['threads']})"

if schema_path.is_file():
    import jsonschema
    schema = json.loads(schema_path.read_text(encoding="utf-8"))
    jsonschema.validate(cfg, schema)
    print("jsonschema validation PASS")
else:
    print("structural validation PASS (upstream checker.json not provided)")
PY
```

### 通过标准
- 退出码 `0`；打印 `jsonschema validation PASS`（或提供 `$ARENA_REPO/schemas/checker.json` 后的完整 Draft-07 校验通过）。
- 顶层无任何额外键，严格匹配 `Git repository checker` 分支，`rev` 为 40 位 hex，`threads` 与 `run` 中的 `-j 4` 完全一致，且包含 `--strict-arena` 与 `"$IN"`。

---

## 4. 干净环境离线/在线可复现构建

**目的**：确保 Arena 构建机克隆指定 `rev` 后仅依靠标准 `rustc` + `cargo` 即可一步编出稳定二进制，不依赖外部 C 库、Python 生成器或未锁定的依赖版本。

### 执行命令
```bash
# 验证 Cargo.lock 与 Cargo.toml 完全同步（离线 & 在线模式）
cargo build --release --locked --offline
cargo clippy --all-targets --locked --offline
cargo test --release --locked --offline

# 模拟 Arena `lka.py` 干净目录克隆构建（单 commit fetch + /bin/sh 执行）
TMP_ARENA_SRC="$(mktemp -d)"
git init --quiet "$TMP_ARENA_SRC"
git -C "$TMP_ARENA_SRC" remote add origin "file://$(pwd)"
git -C "$TMP_ARENA_SRC" fetch --depth 1 origin "$(git rev-parse HEAD)"
git -C "$TMP_ARENA_SRC" checkout --quiet FETCH_HEAD
(cd "$TMP_ARENA_SRC" && /bin/sh -c 'cargo build --release --locked')
"$TMP_ARENA_SRC/target/release/fast-lean-kernel" --help
rm -rf "$TMP_ARENA_SRC"
```

### 通过标准
- `Cargo.toml` 仅声明 6 个纯 Rust/系统绑定依赖（`memmap2`、`memchr`、`rustc-hash`、`num-bigint`、`num-traits`、`crossbeam-deque`），`0` 外部非 Cargo 工具链依赖，不含 `serde` / `serde_json`。
- `cargo build --release --locked` 在干净浅克隆目录中退出码 `0`，不修改 `Cargo.lock`。

---

## 5. 栈深度与防 OOM 边界（DoS 防护）

**目的**：Arena 测试集包含深度嵌套表达树、`Nat.pow` / `Nat.shiftLeft` 巨指数攻击与大体积 `.ndjson` / `.olean`。提交前必须核实不会因系统栈溢出触发 `SIGSEGV` 或因无界分配触发 OOM 并被误记为拒收（exit `1`）。

### 架构不变量核对
- **显式堆工作栈（零内核 OS 栈递归）**：`src/kernel/{whnf,infer,defeq,inductive,level,expr_pool}.rs` 全程使用 `Vec` 显式栈迭代；`src/parse/ndjson.rs` 跳过未知字段强制受限于 `MAX_SKIP_DEPTH = 1024`。
- **算术与内存 DoS 防护**：`NatVal::checked_pow` 与 `NatVal::checked_shift_left`（`src/kernel/nat_fast.rs`）对指数/移位超过 `u32::MAX` 的非平凡输入拒绝展开防爆内存；`TcState::shrink_if_bloated()`（`src/kernel/mod.rs`）在大声明后回收超阈值工作区缓冲。
- **OOM 安全退出契约**：`Cargo.toml` 设置 `[profile.release]` `panic = "abort"`，任何不可恢复 Panic 或 OOM 中止均走 `SIGABRT`（非 exit `0/1/2`），绝不会伪装成 `exit 1`（误拒收合法证明）。

### 执行命令
```bash
# 1) Nat 巨指数/移位 DoS 防护单测与红队集成测试
cargo test --release --locked --test redteam_soundness_m4 m4_nat_dos_guard
cargo test --release --locked --lib

# 2) 在受限 OS 栈（8 MiB）下运行全量 238 Arena 基准验证零 SIGSEGV / 零 OOM
(
  ulimit -s 8192
  python3 scripts/run_arena_bench.py \
    --bin ./target/release/fast-lean-kernel \
    --tests ~/arena-assets \
    --threads 4 \
    --jobs 8 \
    --timeout 120
)
```

### 通过标准
- `m4_nat_dos_guard_huge_pow_and_shift_left_no_oom_or_panic` 与全量 `--lib` 单测全绿。
- 8 MiB OS 栈限制下跑完 Arena 238 语料，`CRASH == 0`、`TIMEOUT == 0`。

---

## 6. 性能基线与 Top-K 回归核验

**目的**：通过端到端数据飞轮对拍延迟分布（`p50` / `p90` / `p99` / Top-20 慢用例）及与全球 Arena Top-10 检查器的相对速度，确认无回退。

### 执行命令
```bash
python3 scripts/flywheel_run.py \
  --bin ./target/release/fast-lean-kernel \
  --tests ~/arena-assets \
  --out-dir /tmp/arena_flywheel \
  --label "Arena-PreSubmit-$(git rev-parse --short HEAD)" \
  --commit "$(git rev-parse --short HEAD)" \
  --jobs 16 \
  --timeout 60 \
  --baseline-arena bench_data/baselines/m3_demo2_48c_arena238.json \
  --budget bench_data/budgets/m4_48c_default.json

python3 scripts/bench_diff.py \
  bench_data/baselines/m3_demo2_48c_arena238.json \
  /tmp/arena_flywheel/arena.json

python3 scripts/compare_arena_leaderboard.py \
  --ours /tmp/arena_flywheel/profile.json \
  --ref bench_data/baselines/arena_leaderboard_ref.json \
  --strict
```

### 已冻结实测基线（来自 `bench_data/history.jsonl` 与 `docs/BENCHMARK_HISTORY.md`）
- **Arena 238 (`M4-Infra-Flywheel-48c` @ `cedc9a1`)**：`98/98 bad`（`0` unsound）、`140/140 good`、`wall = 62.53s`（`scripts/flywheel_run.py` 飞轮）；独立延迟剖析（`bench_data/baselines/m4_infra_48c_profile238.json`）：`238/238 PASS`、`total_wall = 58.68s`、`p50 = 4.89 ms`、`p90 = 1222.03 ms`、`p99 = 44023.90 ms`。
- **4 路本地 NDJSON 对拍（`bench_data/baselines/m4_infra_48c_4way_pk.json`）**：`good/init-prelude.ndjson` 上 `fast-lean-kernel` 4T **`0.076s`**（1T `0.205s`）vs `con-ron` 4T `0.793s` / `con-leche` 4T `0.676s`；`good/perf/short-circuit-and.ndjson` 上 4T **`0.228s`** vs `con-ron` / `con-leche` 双双 `TIMEOUT (15.3s)`。

### 通过标准
- `scripts/flywheel_run.py` 退出码 `0`（`hygiene` / `arena` / `profile` / `bench_diff` / `budget_check` / `release_card` 全绿）。
- `scripts/bench_diff.py` 退出码 `0`（`verdict: OK`，`regressions: []`，`false_accept: false`）。
- `scripts/compare_arena_leaderboard.py --strict` 退出码 `0`（共同对拍用例 100% `PASS`）。

---

## 7. `.olean` / `Init` / `Std` 实盘一致性核验

**目的**：在真实 Lean 4.36.0 `.olean` + `.olean.private` 传递闭包上与官方 `leanchecker --fresh` 同口径核对正确性、吞吐与峰值 RSS，确保与 Arena 之外的实盘库验证一致。

### 执行命令
```bash
# 1) 审计本地 Lean .olean 头与 .olean.private 伴随文件完整性
python3 scripts/audit_local_oleans.py --root "$LEAN_INIT_LIB" --strict

# 2) 运行 fast-lean-kernel 多线程 .olean 套件（1T / 4T / 8T）
python3 scripts/bench_olean_suite.py \
  --bin ./target/release/fast-lean-kernel \
  --lean-path "$LEAN_INIT_LIB" \
  --modules Init.Prelude,Init.Core,Init.Data.Nat.Basic,Init.Data.List.Basic \
  --threads 1,4,8 \
  --repeat 2 \
  --strict \
  -o /tmp/flk_olean.json

# 3) 采集官方 leanchecker --fresh 同口径基线
python3 scripts/bench_leck_baseline.py \
  --cmd leanchecker \
  --fresh \
  --lean-path "$LEAN_INIT_LIB" \
  --modules Init.Prelude,Init.Core,Init.Data.Nat.Basic,Init.Data.List.Basic \
  --repeat 2 \
  --strict \
  -o /tmp/leck_fresh.json

# 4) 生成同口径对比表
python3 scripts/render_olean_vs_leck.py \
  --ours /tmp/flk_olean.json \
  --leck /tmp/leck_fresh.json \
  --strict
```

### 已冻结实测基线（`bench_data/baselines/m4_infra_48c_olean_suite.json` vs `m4_infra_48c_leck_fresh.json`）

| 模块 | 常量数 | `fast-lean-kernel` 4T | `fast-lean-kernel` 8T | 官方 `leanchecker --fresh` |
| :--- | ---: | ---: | ---: | ---: |
| `Init.Prelude` | 2,352 | `0.097s` / `12.87 MiB` | `0.090s` / `14.79 MiB` | `0.715s` / `101.52 MiB` |
| `Init.Core` | 4,487 | `0.241s` / `21.12 MiB` | `0.137s` / `24.72 MiB` | `1.064s` / `108.23 MiB` |
| `Init.Data.Nat.Basic` | 5,349 | `0.219s` / `24.25 MiB` | `0.175s` / `25.69 MiB` | `1.303s` / `111.34 MiB` |
| `Init.Data.List.Basic` | 6,102 | `0.300s` / `29.22 MiB` | `0.206s` / `32.20 MiB` | `1.576s` / `113.76 MiB` |

### 通过标准
- 上述 4 条命令全部退出码 `0`；所有模块 `ok == true`。
- 全量 `Init` / `Std` 实盘扩展验证可通过 `--olean Init --lean-path "$LEAN_INIT_LIB" --threads 4 --stats` 验证退出码 `0`。

---

## 8. PGO / LTO 生产构建说明与 Arena 容器兼容边界

**目的**：明确区分 **Arena CI 容器构建** 与 **本地 PGO 极限优化构建**，防止把本机路径/工具链耦合进官方 YAML。

### 关键边界核对
1. **Arena 构建命令固定为 `cargo build --release --locked`**：
   - `Cargo.toml` 已内置 `[profile.release]`：`opt-level = 3`、`lto = "fat"`、`codegen-units = 1`、`panic = "abort"`。
   - 上游 Arena `flake.nix` 仅提供 `rustc`、`cargo`、`llvmPackages_21.libllvm`，**不包含 `rustup`**，且 CI 构建容器需要可移植、无额外外部资源拉取。
   - **禁止**在 `docs/arena/fast-lean-kernel.yaml` 中直接调用 `scripts/pgo.sh`（该脚本依赖 `rustup` 的 `llvm-tools` / `llvm-profdata` 与本地 `.ndjson` 语料路径，且 Stage 3 使用 `-C target-cpu=native` 仅适合同机压测）。
2. **Runner 执行契约兼容性**：
   - Arena 的 lka.py 在克隆目录 `src/` 下以 `/bin/sh -c` 执行 `build` 与 `run`，并通过环境变量 `IN` 传入 `.ndjson` 路径；`run` 必须双引号包裹 `"$IN"`。
   - `run` 不附加 `--stats` 或 `--json`（避免额外统计打印与 `BoundedOutput` 8 KiB / 100 行截断干扰，且 Arena 通过 `GNU time` + `perf stat` 外置采集墙钟、CPU、指令数与峰值 RSS）。
3. **本地 PGO 自测命令（仅限本地/发版压测参考，不写入 Arena YAML）**：
```bash
bash scripts/pgo.sh --tests ~/arena-assets --offline
```

### 通过标准
- 确认 `docs/arena/fast-lean-kernel.yaml` 的 `build` 仅使用 POSIX `/bin/sh` 兼容的 `cargo build --release --locked`，无 `rustup`、`curl`、硬编码绝对路径或 `-C target-cpu=native`。

---

## 9. 文档与仓库卫生检查

**目的**：确保向本仓库提交 Arena 配置与文档后，不引入任何 `unsafe` 违规、禁用依赖（`serde`/`serde_json`）、敏感凭据、Python 语法问题或文档断链。

### 执行命令
```bash
python3 scripts/audit_repo_hygiene.py --strict
python3 scripts/check_repo_docs.py
python3 scripts/run_scripts_selftest.py --strict
```

### 通过标准
- `scripts/audit_repo_hygiene.py --strict` 退出码 `0`（四项全部 `PASS` / `0` findings）。
- `scripts/check_repo_docs.py`：`0 syntax errors`，且 `docs/arena/SUBMISSION_CHECKLIST.md` 与 `docs/arena/fast-lean-kernel.yaml` **产生 `0` 条 `missing` 引用**（注：若存量历史文档尚有既知遗留条目，核实 `missing` 列表中绝不包含本次新增文件）。
- `scripts/run_scripts_selftest.py --strict` 退出码 `0`（全量脚本 `--self-test` 通过）。

---

## 10. 提交官方 PR 模板与版本号更新步骤

### 10.1 同步 `rev` SHA 与推送前准备
```bash
# 1) 确保 fast-lean-kernel 目标分支已合入并推送到 GitHub origin/main（或发布 tag）
RELEASE_REV="$(git rev-parse HEAD)"
echo "Target 40-char SHA: $RELEASE_REV"

# 2) 更新 docs/arena/fast-lean-kernel.yaml 中的 rev 字段（如打 tag 则同步更新 ref）
#    验证该 commit 在 GitHub 远端可达：git ls-remote origin main
# 3) 复制到 lean-kernel-arena fork 仓库的 checkers/fast-lean-kernel.yaml 并重跑第 3 项 Schema 校验
cp docs/arena/fast-lean-kernel.yaml "$ARENA_REPO/checkers/fast-lean-kernel.yaml"
```

### 10.2 上游 `leanprover/lean-kernel-arena` PR 描述模板

```markdown
## Summary

Add `fast-lean-kernel` (`checkers/fast-lean-kernel.yaml`), an independent Lean 4 kernel proof checker written in pure Rust (`zero unsafe` in the typechecking kernel; only a single read-only `Mmap::map` at the file loader boundary).

- **Checking architecture**: lazy explicit-stack NbE (`whnf`, `infer_type`, `is_def_eq`), structural hash-consing (`GlobalArena` + worker-local pools), and a dependency-aware declaration DAG work-stealing scheduler (`--threads 4`, matching `threads: 4`).
- **Frontend & exit contract**: zero-copy `mmap` parser for `lean4export` v3.1.0 NDJSON (no `serde`, no preprocessor). Under `--strict-arena`, exits `0` on accept, `1` on reject (including `unsafe` and `partial` declarations), and `2` on decline (`Lean.trustCompiler`, `Lean.ofReduceBool`, `Lean.ofReduceNat`). Release profile uses `panic = "abort"` so OOM/abort exits via `SIGABRT` instead of colliding with exit `1`.
- **Self-contained build**: `cargo build --release --locked` with `Cargo.lock` pinned (6 direct pure-Rust/mmap crates, 0 external non-Cargo dependencies).

## Verification (Measured on `fast-lean-kernel` before PR pin)

> Replace commit SHA & re-run checklist items 1–3 on the final pinned `rev` before merging upstream.

- **Arena 238 corpus (`run_arena_bench.py`, `M4-Infra-Flywheel-48c` @ `cedc9a1`)**:
  - `bad/`: **98 / 98 rejected** (`0` unsound false accepts, `0` crashes/timeouts)
  - `good/`: **140 / 140 accepted** (`0` false rejects/crashes/timeouts)
  - Wall / Latency (`profile_slowest.py`, 238 cases): `58.68s` total wall, `p50 = 4.89 ms`, `p90 = 1.222 s`, `p99 = 44.024 s`
- **RedTeam & CLI suites**: `tests/redteam_soundness_m4.rs` (`39 / 39 PASS`), `tests/cli_e2e.rs` (`10 / 10 PASS`, including `Lean.trustCompiler` -> exit `2`)
- **4-way local NDJSON comparison (`m4_infra_48c_4way_pk.json`)**:
  - `good/init-prelude.ndjson`: `0.076s` (4T) / `0.205s` (1T) vs `con-ron` 4T (`0.793s`) / `con-leche` 4T (`0.676s`)
  - `good/perf/short-circuit-and.ndjson`: `0.228s` (4T) vs `con-ron` / `con-leche` (`TIMEOUT` at `15.3s`)
- **Lean 4.36.0 `.olean` + `.olean.private` vs `leanchecker --fresh`**:
  - `Init.Prelude` (2,352 consts): `0.090s` / `14.8 MiB` (8T) vs `0.715s` / `101.5 MiB`
  - `Init.Core` (4,487 consts): `0.137s` / `24.7 MiB` (8T) vs `1.064s` / `108.2 MiB`

## Schema & Checklist

- [x] Validated `checkers/fast-lean-kernel.yaml` against `schemas/checker.json` (`additionalProperties: false`, `oneOf` Git repository checker).
- [x] `threads: 4` matches `-j 4` in `run` and passes `"$IN"` under `--strict-arena`.
- [x] Verified clean shallow-clone build with `cargo build --release --locked`.
```
