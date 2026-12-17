# Sieve 主干现状与交接账本 (`HANDOFF_ROADMAP.md`)

> **用途**：本文件是 `Sieve`（原 `fast-lean-kernel`，`https://github.com/goldbach-proofs-resources/sieve`）的**单一状态事实源（SSOT）与跨会话交接入口**。  
> **任务分配**：全部待办任务、文件锁与验收标准统一维护于 **[`docs/INDUSTRIALIZATION_DISPATCH.md`](./INDUSTRIALIZATION_DISPATCH.md)**。  
> **快照时间**：`2026-12-17`（对照 `origin/main @ 738c305`；本 PR `docs/industrialization-plan` 为纯文档/合规/YAML 路径对齐）。  
> **当前阶段**：**Phase 0 — 工业化止血与合规**（已结束早期多路并发冲刺期，冻结非必要特性与脚本派单）。

---

## 一、主干实况盘点（`origin/main @ 738c305`）

| 维度 | 实测数值 | 状态与说明 |
| :--- | :--- | :--- |
| **Rust 总代码量** | **128,818 LOC**（66 个 `.rs` 文件） | `crates/` **73,931** + `src/` **23** + `tests/` **54,864**（详见 [`ARCHITECTURE_AND_METHODS.md`](./ARCHITECTURE_AND_METHODS.md)） |
| **核心内核（`flk-kernel`）** | **29,344 LOC**（~26,271 生产 / 3,073 内联测试） | `#![forbid(unsafe_code)]`；`flk-ir` 另计 9,073 LOC；`flk-builtins-audit` 5,678 LOC |
| **Rust `#[test]` 计数** | **556 条**（`crates/` 160 + `tests/` 396，含 28 `#[ignore]`） | v1 时期文档曾记 706 条，v2 替换后已更新为实测值 |
| **直接/锁定依赖** | `Cargo.lock` **19 个包**（含 8 个 workspace crate） | 核心 `--no-default-features` 仅 `memchr`、`rustc-hash`、`num-bigint`、`num-traits`（无 `serde`/`memmap2`/`libc`） |
| **`scripts/` 工具池** | **60 个文件**（55 `.py` + 5 `.sh`，**19,259 LOC**） | 冻结新建脚本（仅允许修复既有脚本或删重） |
| **GitHub Actions CI** | **FAIL**（`738c305`） | `Cargo test (workspace release, locked)` 失败（4/4 Guard-Mutation shard PASS；`3a77b05` 为最近一次全绿）；见 `IND-005` |
| **Release Readiness** | **NO-GO** | `docs/arena/sieve.yaml` `rev` 滞后于 `HEAD`（`e8b76ea` vs `738c305`），且 `bench_data/` 尚未落盘 v2 JSON |
| **GitHub 开放看板** | **10 Open Issues / 7 Open PRs** | 见第四节；待 `IND-301` 集中清理 |
| **开源归属（`NOTICE`）** | **已补齐（本分支）** | 根级 [`NOTICE`](../NOTICE) 与 `README.md` / `docs/arena/sieve.yaml` 已写明派生自 `Goldbach-Proofs/leck`（Apache-2.0） |
| **上游 Arena（`sieve`）** | **锁定 v1 `41d90a1`**（`2026-12-10`） | `bad 98/0/0`，`good 145 ✅ / 1 ❌ / 4 🚫`，`🤷 28 ✅ / 2 ⌛`（5 个大库未过） |

---

## 二、当前阻塞项（Phase 0 · P0，必须先清零）

详细复现线索、行号与验收命令见 [`docs/INDUSTRIALIZATION_DISPATCH.md`](./INDUSTRIALIZATION_DISPATCH.md)：

1. **`IND-005`（最高紧急 · Track B）**：复现并修复 `738c305` `Cargo test` CI 失败；修复 `crates/flk-cli/src/sandbox_linux.rs` 的 `verify_single_threaded()` 竞态、`seccomp(TSYNC)` 正数 TID 误当 `Ok(())` 与尾斜杠符号链接绕过。
2. **`IND-001`（Track A）**：移除/关闭 `crates/flk-kernel/src/compute.rs` 存在零公理 `False` 漏洞的 `dite` 与 `List.brecOn`/`List.length`/`List.get*` 快捷路径（先瘦身 TCB，待 `IND-103` A/B 评估后再决策），并补红队负向测试。
3. **`IND-002`（Track A）**：修复 `compute.rs` `self.s.closed` 忽略 `OPEN_LEVELS` 导致的 `Eq.rec` K-归约宇宙实例混淆。
4. **`IND-003`（Track A）**：修复 `V2Session`/`V2Transaction` `failed` 解毒漏洞（`verify_wave_durable` 失败未回滚 `self.owned`，`rollback_delta` 与 `Drop` 无条件清 `failed = false`，`begin_tx`/`try_commit` 不查 `failed`）及 `arena_mut()`/`ComputeScratch` 隔离。
5. **`IND-004`（Track A）**：修复 `infer.rs` / `check_inner` `Val::Let` 剥离在 `with_native_frame` 之前调用 `sort(d)`/`check(x, d)` 导致的默认构建爆栈（`force-iter` 掩盖了该路径）。
6. **`IND-006`（Track A）**：修复 `level.rs` 8,192 层 `Max` 原生递归与无预算 `2^512` `IMax` 分支；拆分 `self.budget` 与 `in_speculate` 语义。
7. **`IND-007`（Track D）**：补齐 `scripts/check_tier_b_pr.py` 漏配的 `crates/flk-{builtins-audit,ffi,wasm}/` 与 `NOTICE`/`LICENSE` 禁区。
8. **`IND-008`（Track D / 人工）**：在 GitHub 网页将 `goldbach-proofs-resources/fast-lean-kernel` Rename 为 `goldbach-proofs-resources/sieve` 并确认 301 重定向。

---

## 三、性能与基准现状（严格诚实披露）

- **证据断层**：`bench_data/history.jsonl` 与 `bench_data/baselines/*.json` **最后更新于 `2026-12-09`（v1 `174fbb2`）**。v2（`#315`–`#329`）尚无结构化 JSON 基线落盘（`IND-101`–`IND-103` 负责补齐）。
- **上游 `arena.lean-lang.org`（`sieve @ 41d90a1`，v1，2026-12-17 实时读取）**：
  - 未通过 5 个大库：`navier-stokes-euler`（`✋` 误拒收）、`cedar`（`💥`）、`mathlib`（`💥`）、`con-leche`（`⌛`）、`cslib`（`⌛`），以及 2 例 `🤷` 超时（`eta-struct-major-no-whnf`、`eta-struct-major-and-no-whnf`）。
  - 对比 2026-12-17 榜首区间（`mathlib` NDJSON 虚拟时间）：`lean-jl` `48.8s`、`leck-kernel` `51.2s`（墙钟 `24.0s` / `1.6 GB`）、`alien` `52.3s`、`nano-lean` `53.6s`、`rpylean` `65.9s`、`slean` `70.6s`、`gruszka` `74.9s`（`1.8 GB`）。
- **v2 `.olean` 实测（`48c-goldbach-ci-xupt`，`c0d8b88`，仅 Markdown 记录，不可与 Arena NDJSON 直比）**：
  - `Init` `-j 16`：`0.86s / 1,391 MiB`；`Batteries` `-j 16`：`1.37s / 1,523 MiB`；
  - `Mathlib` `-j 16` eager：`11.94s / 5,135 MiB`（`user 141.0s`）；`--lazy-proofs`：`41.93s / 3,143 MiB`；
  - `Goldbach Main` `-j 16` eager：`21.12s / 7,021 MiB`；`--lazy-proofs`：`61.43s / 3,514 MiB`。
- 完整数字见 [`docs/BENCHMARK_HISTORY.md`](./BENCHMARK_HISTORY.md)。

---

## 四、开放 GitHub 看板（截至 `2026-12-17`，待 `IND-301` 清理）

- **Open Issues（10 条）**：`#329`、`#328`、`#327`、`#326`、`#325`、`#324`、`#323`（对应代码已基本合入，待核尾关闭并把新发现转 `IND-*`）、`#310`（外部 `Batteries`/`Mathlib` 复现）、`#294`（v1 `shared-subterm` 追踪）、`#123`（12-08 历史战报）。
- **Open PRs（7 条）**：`#319`（已在 `583bdca` 移植，待核关闭）、`#244`/`#255`/`#260`/`#263`（基于已退役 v1 的探索 PR，待关闭归档）、`#314`/`#318`（待 Phase 1 基线稳定后决定是否变基评测）。

---

## 五、下次会话唤醒步骤

1. 阅读本文件与 [`docs/INDUSTRIALIZATION_DISPATCH.md`](./INDUSTRIALIZATION_DISPATCH.md)，确认当前所处阶段与活跃任务卡。
2. 检查 `git fetch origin && git status`，确认无人在同一核心文件上并发开单。
3. **当前推荐首单**：
   - `Track B` 优先认领 **`IND-005`**（先拉绿 `main` CI）；
   - `Track A` 串行认领 **`IND-001` → `IND-002`**，并行认领 **`IND-003`**（`lib.rs`）与 **`IND-004`**（`infer.rs`）；
   - `Track D` 认领 **`IND-007`** 与 **`IND-301`**，并在 GitHub 网页执行 **`IND-008`** Rename。
4. 每次改动在独立 `git worktree` 进行，遵循“一卡一 PR、负向测试、同口径 JSON、文档同步”原则。

---

## 附录：历史里程碑摘要（v1 → v2）

- **M0–M5（2026-12-07 → 2026-12-09，v1 止于 `174fbb2`）**：建成双世界 `ExprPool` ↔ `NbeArena` 引擎、显式栈 Lazy NbE、`.olean`/`.olean.private` 两阶段 `--lazy-proofs`、`KPRF\x01` 守护、`ReceiptV1`、Guard-Mutation CI 与 32C 同机 Arena-238 基线（`174fbb2` 4T 并发 `3.311s`，4T 串行 `9.367s` / `441.4 MiB` / `108.35B` instr，`238/238 PASS`）。详表见 [`docs/BENCHMARK_HISTORY.md`](./BENCHMARK_HISTORY.md)。
- **v1 上游冻结（2026-12-10，`41d90a1`）**：以 `checkers/sieve.yaml` 接入 `leanprover/lean-kernel-arena`（PR `#443`/`#448`）。
- **v2 切换（2026-12-16，`d49dff7` → PR `#315` `e8b76ea` → `738c305`）**：引入派生自 `Goldbach-Proofs/leck` 的单值域统一 `Val` 内核并退役 v1 与 `src/sched`；拆分 7-Crate 工作区；加入流式 `.flksnap`、`V2Transaction`、抽离 `flk-builtins-audit`、加固 Linux 沙箱、新增 `flk-ffi`/`flk-wasm` 与 `rustfmt` 门禁。
