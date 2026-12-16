# `fast-lean-kernel`

> **Rust 极速并行 Lean 4 独立校验内核（v2 统一值域 `Val` 引擎 + 7-Crate 生产级工作区）**
>
> - **核心架构**：统一值域 `Val` 单域校验器（16B 缓存行对齐 `Memo[v]`、零拷贝 `Heap::args`、8B `SrcExpr` 热表 + `GlobalArena` 冷表、双队列 LPT 并发调度、混合栈 + `force-iter` 递归/迭代差分门禁、消费式 `.olean`/NDJSON 零双份驻留、真流式 `FLKSNAP\x01` 快照、持久化 `V2Transaction` 增量查询引擎）。
> - **双轨目标**：
>   1. **轨道 A（Arena）**：在 [`arena.lean-lang.org`](https://arena.lean-lang.org/) 保持 `0` 误放行（`98/98 bad`）+ `0` 误拒收（`140/140 good`）+ 完整 266 语料契约与严格退出码契约（`0/1/2`）；
>   2. **轨道 B（Goldbach / ProofMesh / AI4S 生产引擎）**：`.olean`/`.olean.private`/`.olean.server` 全量/两阶段 `--lazy-proofs` 流式校验 + 真流式 `.flksnap` 预烘焙 + `--serve-kproof` 常驻守护（Linux 单线程断言 + Landlock ABI v1–v6 + `seccomp(TSYNC)` + 禁 `PROT_EXEC`）+ 独立非 TCB `flk-builtins-audit` + Receipt v1 + `flk-wasm` / `flk-ffi` 外部集成底座。

## 当前主干实况快照（v2 统一值域内核 · 7-Crate Workspace）

- **7-Crate 最小 TCB 架构**：
  - `crates/flk-ir`（16B 哈希合并 `GlobalArena`、不可变 IR、`nat_fast`，`#![forbid(unsafe_code)]`）
  - `crates/flk-kernel`（核心类型检查/归约/DefEq/归纳/商类型/`V2Session`/`V2Transaction`，生产非测试代码 **~26.1k LOC**，`#![forbid(unsafe_code)]`，通过 `wasm32-unknown-unknown --no-default-features` 零 I/O 门禁与 `--features force-iter` `NATIVE_DEPTH_LIMIT=0` 递归/迭代差分门禁）
  - `crates/flk-builtins-audit`（从核心抽离的非 TCB 44 原语符号锁固器 `--verify-builtins`，`#![forbid(unsafe_code)]`）
  - `crates/flk-frontend`（零 `mmap` NDJSON / `.olean` / `.kproof` 前端、真流式 `FLKSNAP\x01`、Receipt v1、守护协议，`#![forbid(unsafe_code)]`）
  - `crates/flk-cli`（CLI 与受控 Linux Landlock v1–v6 / `seccomp(TSYNC)` 自沙箱 `crates/flk-cli/src/sandbox_linux.rs`，禁枚举通配）
  - `crates/flk-wasm`（纯零 I/O WebAssembly 绑定，`#![forbid(unsafe_code)]`）
  - `crates/flk-ffi`（最小 C ABI 绑定与 `crates/flk-ffi/include/flk.h`）
- **门禁全绿**：`cargo fmt --all -- --check`、`cargo clippy --workspace --all-targets --locked -- -D warnings`、`wasm32-unknown-unknown --no-default-features -D warnings`、`--features force-iter` 差分门禁、`audit_repo_hygiene.py --strict`（5/5 PASS）、`check_repo_docs.py`（0 缺失）、`run_scripts_selftest.py --strict`、`check_guard_mutation.py --strict`（**63/63 KILLED**）、Arena-238（**238/238 PASS**，`98/98 bad` `0` 误放行 + `140/140 good`）。
- **48C 生产实测（`goldbach-ci-xupt`，Lean 4.36.0，详见 [`docs/HANDOFF_ROADMAP.md`](./docs/HANDOFF_ROADMAP.md) 与 [`docs/BENCHMARK_HISTORY.md`](./docs/BENCHMARK_HISTORY.md)）**：
  - `Init` eager `-j 16`：**`0.86s / 1,391 MiB`**（`-j 4`：**`1.87s / 552 MiB`**）
  - `Batteries` eager `-j 16`（`#310` 彻底根治）：**`1.37s / 1,523 MiB`**（零卡死）
  - `Mathlib`（11,125 模块）eager `-j 16`：**`11.94s / 5,135 MiB`**（`check 7.01s`，`-j 4`：`31.27s / 4,706 MiB`）；`--lazy-proofs -j 16`：**`41.93s / 3,143 MiB`**（较基线 `88.47s` 提速 **`2.1×`**）
  - `Goldbach Main`（11,928 模块）eager `-j 16`：**`21.12s / 7,021 MiB`**（较基线 `10,277 MiB` 省 **`-3.26 GiB`**）；`--lazy-proofs -j 16`：**`61.43s / 3,514 MiB`**（峰值内存较基线 eager 降 **`3.0×`**）
  - `Mathlib .flksnap`（922 MB 真流式快照）：SAVE **`45.1s / 3,167 MiB`**、LOAD **`4.91s / 1,693 MiB`**、VERIFY **`7.61s / 1,707 MiB`**（彻底消除原 3× OOM 峰值）。

## 快速导航

### 核心文档（单一事实源）
- **续跑 / 唤醒总账本（SSOT）**：[`docs/HANDOFF_ROADMAP.md`](./docs/HANDOFF_ROADMAP.md)
- **架构全景、14 维遥测与巨石文件拆分路线**：[`docs/ARCHITECTURE_AND_METHODS.md`](./docs/ARCHITECTURE_AND_METHODS.md)
- **Arena 提交 10 项门禁、实测 PGO 记录与 Checker YAML**：[`docs/arena/SUBMISSION_CHECKLIST.md`](./docs/arena/SUBMISSION_CHECKLIST.md) | [`docs/arena/fast-lean-kernel.yaml`](./docs/arena/fast-lean-kernel.yaml)
- **Goldbach `KProof` 与 `--serve-kproof` 接入指南**：[`docs/GOLDBACH_INTEGRATION_GUIDE.md`](./docs/GOLDBACH_INTEGRATION_GUIDE.md)
- **基准演进账本与数据飞轮**：[`docs/BENCHMARK_HISTORY.md`](./docs/BENCHMARK_HISTORY.md) | [`docs/DATA_FLYWHEEL.md`](./docs/DATA_FLYWHEEL.md) | [`bench_data/README.md`](./bench_data/README.md)

### 多 Agent 治理与角色书
- **战队总章程与文件独占表**：[`docs/agents/TEAM_CHARTER.md`](./docs/agents/TEAM_CHARTER.md)
- **总控职责与反形式主义红线**：[`docs/agents/ROLE_0_LEAD.md`](./docs/agents/ROLE_0_LEAD.md)
- **弱模型防翻车 SOP**：[`docs/agents/WEAK_MODEL_SOP.md`](./docs/agents/WEAK_MODEL_SOP.md)
- **各角色书**：[0 号 总控](./docs/agents/ROLE_0_LEAD.md) | [1 号 底座与双前端](./docs/agents/ROLE_1_FRONTEND_ARENA.md) | [2 号 Lazy NbE & DefEq](./docs/agents/ROLE_2_NBE_DEFEQ.md) | [3 号 归纳类型攻坚](./docs/agents/ROLE_3_INDUCTIVE_SPEC.md) | [4 号 红队与考古](./docs/agents/ROLE_4_REDTEAM_AUDITOR.md) | [5 号 并发与赛马](./docs/agents/ROLE_5_PERF_RACER.md) | [J 号 弱模型池](./docs/agents/ROLE_JUNIOR_POOL.md)
- **历史归档（已结项）**：[`docs/agents/TASK_M0_M1_PLAN.md`](./docs/agents/TASK_M0_M1_PLAN.md)（M0+M1 初期批次任务书，仅作历史追溯）

## 常用构建、校验与门禁命令

```bash
# 1. 锁定依赖发布构建、格式检查、Clippy 零告警、WASM 零 I/O、force-iter 差分与全量测试
cargo fmt --all -- --check
cargo build --release --locked
cargo clippy --workspace --all-targets --locked -- -D warnings
cargo test --workspace --release --locked
cargo test --release --locked --features force-iter -p flk-kernel --lib

# 2. 仓库卫生、文档链接、Arena YAML、基线 Schema、脚本自检与发布就绪度门禁
python3 scripts/audit_repo_hygiene.py --strict
python3 scripts/check_repo_docs.py
python3 scripts/verify_arena_yaml.py docs/arena/fast-lean-kernel.yaml
python3 scripts/validate_baselines_schema.py --root bench_data --strict
python3 scripts/run_scripts_selftest.py --strict
python3 scripts/check_release_readiness.py --arena bench_data/baselines/m5_head_32c_arena238.json --profile bench_data/baselines/m5_head_32c_profile238_4t.json --yaml docs/arena/fast-lean-kernel.yaml --lazy-rss bench_data/baselines/m5_head_32c_olean_lazy_rss.json

# 3. 本地 Arena 238/266 健全性与延迟基准
python3 scripts/run_arena_bench.py --bin ./target/release/fast-lean-kernel --tests ~/arena-assets --threads 4 --jobs 8 --timeout 120

# 4. Lean .olean + 两阶段 --lazy-proofs 流式全量校验
./target/release/fast-lean-kernel --olean Init --lean-path "$LEAN_INIT_LIB" --lazy-proofs --threads 4 --json

# 5. 随时喊停一键留档与备份
bash scripts/checkpoint_backup.sh "checkpoint reason"
```
