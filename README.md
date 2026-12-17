# `Sieve`

> **Rust 独立 Lean 4 校验内核（原 `fast-lean-kernel` · 仓库 [`goldbach-proofs-resources/sieve`](https://github.com/goldbach-proofs-resources/sieve)）**
>
> *说明：项目对外名称与仓库名已统一为 **Sieve**（对应 [`arena.lean-lang.org`](https://arena.lean-lang.org/) 的 `checkers/sieve.yaml`）。Cargo package 与 CLI 二进制名在独立改名 PR（`IND-302`）完成前暂保持 `fast-lean-kernel`。*

> [!WARNING]
> **当前状态（`2026-12-17` · v2 工业化收口 Phase 0，暂不可作为可信 TCB 直接用于对抗环境或升级上游 Arena）**
> - 基线 `origin/main @ 738c305` 的 GitHub Actions CI 在 `Cargo test (workspace release, locked)` 失败（4 个 Guard-Mutation shard 通过）；`scripts/check_release_readiness.py` 为 **`NO-GO`**（`docs/arena/sieve.yaml` `rev` 滞后且 `bench_data/` 尚未落盘 v2 JSON 基线）。
> - `2026-12-17` 静态源码审计确认了若干待修复的 P0 缺陷（`compute.rs` 自增 `dite`/`List.brecOn` 快捷路径在对抗性自定义导出下可推 `False`、`self.s.closed` 漏检 `OPEN_LEVELS`、`V2Session`/`V2Transaction` `failed` 解毒、`infer.rs` `Val::Let` 剥离绕过深度守卫、`sandbox_linux.rs` 单线程竞态 / `TSYNC` 正数返回 / 尾斜杠符号链接）。
> - 全部修复计划与准出标准见 **[`docs/INDUSTRIALIZATION_DISPATCH.md`](./docs/INDUSTRIALIZATION_DISPATCH.md)**；在 Phase 0 清零前，**冻结新增内核特性、非必要脚本与 Tier-B 派单**。

---

## 定位与差异化

- **核心定位（生产验证底座）**：脱离 Lean 进程的纯安全 Rust `.olean`/`.olean.private`/`.olean.server` 校验闭环、默认 OS 小栈与 `wasm32` 兼容、`--lazy-proofs` 两阶段证明剥离、`KPRF\x01`（`.kproof`）增量与 `--serve-kproof` 常驻守护、Linux Landlock/seccomp 自沙箱、确定性 `ReceiptV1` 污点跟踪与独立非 TCB `flk-builtins-audit` 原语校验。
- **公开 Arena（`arena.lean-lang.org` / `sieve`）**：严格遵守 `0` 误放行、`0` 误拒收与退出码契约（`0` accept / `1` reject / `2` decline），基于同机同口径 `instructions:u` 与 Peak RSS 实测证据稳步迭代。
- **来源与致谢（Apache-2.0）**：`crates/flk-kernel` 的 v2 统一值域 `Val` 核心内核派生并改编自 **[`Goldbach-Proofs/leck`](https://github.com/Goldbach-Proofs/leck)（`leck-kernel`）**（Apache-2.0）。完整归属与修改说明见根级 [`NOTICE`](./NOTICE) 与 [`docs/ARCHITECTURE_AND_METHODS.md`](./docs/ARCHITECTURE_AND_METHODS.md)。本项目在人工监督下结合 AI 辅助开发。

---

## 工作区结构（7-Crate Workspace · v2）

- `crates/flk-ir`（16B `ExprHot`、`GlobalArena`、`nat_fast`，`#![forbid(unsafe_code)]`）
- `crates/flk-kernel`（统一值域 `Val` 类型检查、归约、DefEq、归纳/商类型、`compute.rs`、`V2Session`/`V2Transaction`，~29.3k LOC [~26.3k 生产 / ~3.1k 内联测试]，`#![forbid(unsafe_code)]`，通过 `wasm32-unknown-unknown --no-default-features` 零 I/O 检查与 `--features force-iter` 门禁）
- `crates/flk-builtins-audit`（独立非 TCB 符号原语校验器 `--verify-builtins`，覆盖 44 个原语，`#![forbid(unsafe_code)]`）
- `crates/flk-frontend`（零 `mmap`/零 `serde` NDJSON、`.olean`、`.kproof` 前端、流式 `FLKSNAP\x01` 快照〔*仅无密钥完整性校验，非加密认证*〕、`ReceiptV1`、守护协议，`#![forbid(unsafe_code)]`）
- `crates/flk-cli`（CLI 与受控 Linux Landlock v1–v6 / `seccomp(TSYNC)` 自沙箱 `crates/flk-cli/src/sandbox_linux.rs`，`#![deny(unsafe_code)]` + 白名单审计）
- `crates/flk-wasm`（**实验性**零 I/O `wasm32` `rlib` 封装；当前无 `cdylib` / `wasm-bindgen` / `extern "C"` 导出，`#![forbid(unsafe_code)]`）
- `crates/flk-ffi`（**实验性**最小 C ABI 绑定与 `crates/flk-ffi/include/flk.h`；`IND-203` 待收口 `err_buf` 未初始化切片与 abort 契约）

全仓依赖（`Cargo.lock`）共 **19 个包**（含 8 个工作区 crate），核心 `--no-default-features` 构建仅依赖 `memchr`、`rustc-hash`、`num-bigint`、`num-traits`（无 `serde`、`memmap2`、`libc` 传递依赖；native CLI 可选启用 `mimalloc`）。

---

## 实测状态速览（严格区分口径）

### 1. 上游 `arena.lean-lang.org` 实时成绩（`checkers/sieve.yaml` · 仍锁定 v1 `41d90a1`，2026-12-10）
- **总分**：`bad` **`98/0/0`**（0 误放行），`good` **`145 ✅ / 1 ❌ / 4 🚫`**，`🤷` **`28 ✅ / 2 ⌛`**。
- **未通过的 5 个大库**（v2 升级上游前必过项，见 `IND-102`）：`navier-stokes-euler`（`✋` 误拒收）、`cedar`（`💥` 崩溃/OOM）、`mathlib`（`💥` 崩溃/OOM）、`con-leche`（`⌛` 超时）、`cslib`（`⌛` 超时）。
- **已跑通代表项（虚拟时间 `instructions / 6e9`）**：`init` `31.5s`、`std` `82.1s`、`reachability` `11.4s`、`magma-list-deep-n36` `2.08s`、`magma-list-pair-n21` `2.89s`、`magma-string-pair-n9` `2.78s`、`shared-subterm` `6.33 ms`。

### 2. v2 本地 `.olean` 实测（`48c-goldbach-ci-xupt`，Lean 4.36.0，`c0d8b88`）
> **口径提示**：以下为 **二进制 `.olean` 格式**（非 6.33 GB 文本 NDJSON）且在 `-j 16` 下采集的墙钟/RSS，**不能**与 Arena 榜单的 NDJSON `-j 4` 虚拟时间直接横比；此外对应数据目前仅记录在 Markdown，**尚未**以结构化 JSON 落盘 `bench_data/`（见 `IND-101`–`IND-103`）。

- `Init` eager `-j 16`：`0.86s / 1,391 MiB`（`-j 4`：`1.87s / 552 MiB`）
- `Batteries` eager `-j 16`：`1.37s / 1,523 MiB`
- `Mathlib`（11,125 模块）eager `-j 16`：`11.94s / 5,135 MiB`（`user 141.0s`）；`--lazy-proofs -j 16`：`41.93s / 3,143 MiB`
- `Goldbach Main`（11,928 模块）eager `-j 16`：`21.12s / 7,021 MiB`；`--lazy-proofs -j 16`：`61.43s / 3,514 MiB`

详细历史对照与 2026-12-17 榜单数据见 [`docs/BENCHMARK_HISTORY.md`](./docs/BENCHMARK_HISTORY.md)。

---

## 文档导航

### 活跃核心文档
- **工业化收口任务分配书（唯一任务源）**：[`docs/INDUSTRIALIZATION_DISPATCH.md`](./docs/INDUSTRIALIZATION_DISPATCH.md)
- **主干现状与交接账本（SSOT）**：[`docs/HANDOFF_ROADMAP.md`](./docs/HANDOFF_ROADMAP.md)
- **v2 架构、依赖、归属与信任边界**：[`docs/ARCHITECTURE_AND_METHODS.md`](./docs/ARCHITECTURE_AND_METHODS.md)
- **基准演进账本与上游榜单实况**：[`docs/BENCHMARK_HISTORY.md`](./docs/BENCHMARK_HISTORY.md) | [`bench_data/README.md`](./bench_data/README.md)
- **Arena 提交清单与 Checker YAML**：[`docs/arena/SUBMISSION_CHECKLIST.md`](./docs/arena/SUBMISSION_CHECKLIST.md) | [`docs/arena/sieve.yaml`](./docs/arena/sieve.yaml)
- **开源归属与许可证**：[`NOTICE`](./NOTICE) | [`LICENSE`](./LICENSE)

### 工程协作规范（4 赛道工业化编制）
- **协作总章程与安全分级**：[`docs/agents/TEAM_CHARTER.md`](./docs/agents/TEAM_CHARTER.md)
- **赛道指南**：[Track D · 主维护者](./docs/agents/ROLE_0_LEAD.md) | [Track D · 红队审计](./docs/agents/ROLE_4_REDTEAM_AUDITOR.md) | [Track A · 求值/DefEq](./docs/agents/ROLE_2_NBE_DEFEQ.md) | [Track A · 归纳/声明](./docs/agents/ROLE_3_INDUCTIVE_SPEC.md) | [Track B · 前端/沙箱](./docs/agents/ROLE_1_FRONTEND_ARENA.md) | [Track C · 基准/TCB](./docs/agents/ROLE_5_PERF_RACER.md) | [Tier-B 受限池（暂停）](./docs/agents/ROLE_JUNIOR_POOL.md) | [Tier-B SOP](./docs/agents/WEAK_MODEL_SOP.md)

### 待同步 / 历史归档
- **Goldbach 接入指南（v1 `75558fd` 基线，待 `IND-207` 对齐 v2）**：[`docs/GOLDBACH_INTEGRATION_GUIDE.md`](./docs/GOLDBACH_INTEGRATION_GUIDE.md)
- **数据飞轮规范**：[`docs/DATA_FLYWHEEL.md`](./docs/DATA_FLYWHEEL.md)
- **已归档历史文档**：[`docs/M4_TO_M6_DISPATCH_BLUEPRINT.md`](./docs/M4_TO_M6_DISPATCH_BLUEPRINT.md) | [`docs/agents/TASK_M0_M1_PLAN.md`](./docs/agents/TASK_M0_M1_PLAN.md) | [`docs/CHECKPOINT_LOG.md`](./docs/CHECKPOINT_LOG.md)

---

## 常用构建与门禁命令

```bash
# 如本机 cargo 未加入默认 PATH，先执行：
# export PATH="$HOME/.cargo/bin:$PATH"

# 1. 格式、Clippy 零告警、WASM32 零 I/O、全量测试与 force-iter 差分门禁
cargo fmt --all -- --check
cargo clippy --workspace --all-targets --locked -- -D warnings
cargo check -p flk-kernel --no-default-features --target wasm32-unknown-unknown --locked
cargo test --workspace --release --locked
cargo test --release --locked --features force-iter -p flk-kernel --lib

# 2. 仓库卫生、文档链接、Arena YAML、基线 Schema 与脚本自检
python3 scripts/audit_repo_hygiene.py --strict
python3 scripts/check_repo_docs.py
python3 scripts/verify_arena_yaml.py docs/arena/sieve.yaml
python3 scripts/validate_baselines_schema.py --root bench_data --strict
python3 scripts/run_scripts_selftest.py --strict

# 3. 守卫变异门禁（63 guards）与发布就绪度检查
python3 scripts/check_guard_mutation.py --jobs 4 --strict
python3 scripts/check_release_readiness.py \
  --arena bench_data/baselines/m5_head_32c_arena238.json \
  --profile bench_data/baselines/m5_head_32c_profile238_4t.json \
  --yaml docs/arena/sieve.yaml \
  --lazy-rss bench_data/baselines/m5_head_32c_olean_lazy_rss.json
```
