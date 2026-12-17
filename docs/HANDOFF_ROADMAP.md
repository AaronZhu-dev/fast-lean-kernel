# Sieve 主干现状与交接账本 (`HANDOFF_ROADMAP.md`)

> **用途**：本文件是 `Sieve`（原 `fast-lean-kernel`，`https://github.com/goldbach-proofs-resources/sieve`）的**单一状态事实源（SSOT）与跨会话交接入口**。  
> **任务分配**：全部待办任务、文件锁与验收标准统一维护于 **[`docs/INDUSTRIALIZATION_DISPATCH.md`](./INDUSTRIALIZATION_DISPATCH.md)**。  
> **快照时间**：`2026-12-17`（对照 `origin/main @ 3edc106`，已合入 PR `#333` 与 Phase 0 全部 7 个核心修复 PR `#348`–`#354`）。  
> **当前阶段**：**Phase 0 尾声 → 准备进入 Phase 1（实测基准）**（`IND-001`–`IND-006` 与 `IND-008` 均已闭环；Phase 0 仅剩低风险脚本护栏 `IND-007` / `#335`）。

---

## 一、主干实况盘点（`origin/main @ 3edc106`）

| 维度 | 实测数值 | 状态与说明 |
| :--- | :--- | :--- |
| **Rust 总代码量** | **131,735 LOC**（68 个 `.rs` 文件） | `crates/` **73,892** + `src/` **23** + `tests/` **57,820**（新增 `redteam_compute_levels.rs` 与 `unit_budget_speculate.rs`） |
| **核心内核（`flk-kernel`）** | **29,006 LOC**（15 个 `.rs` 文件） | 较 `738c305`（`29,344 LOC`）净减 **338 LOC**（`IND-001` 删减 `compute.rs` 净 1,303 行）；`#![forbid(unsafe_code)]`；`flk-ir` 9,073 LOC；`flk-builtins-audit` 5,678 LOC |
| **Rust `#[test]` 计数** | **580 条**（`crates/` 168 + `tests/` 412，含 24 `#[ignore]`） | `goldbach-ci-xupt` `release-fast` 全量 **556 passed / 0 failed / 24 ignored**；`force-iter` 差分门禁 **139 passed / 0 failed** |
| **Guard-Mutation 守卫** | **65 条**（`tests/guard_mutation/guards.toml`） | `IND-002` 新增 2 条 `OPEN_LEVELS` 守卫；全量 **65/65 KILLED** |
| **直接/锁定依赖** | `Cargo.lock` **19 个包**（含 8 个 workspace crate） | 核心 `--no-default-features` 仅 `memchr`、`rustc-hash`、`num-bigint`、`num-traits`（无 `serde`/`memmap2`/`libc`） |
| **`scripts/` 工具池** | **60 个文件**（55 `.py` + 5 `.sh`） | 冻结新建脚本（仅允许修复既有脚本或删重） |
| **GitHub Actions CI** | **PASS**（`3edc106` / 见 `main` push run `49989915282`） | `#348` 合入后既有 Landlock 抖动已消除；`#348`–`#354` 全部 `CLEAN` 全绿，`f09dce4`（`49988432766`）与 `3edc106` 均全绿 |
| **Release Readiness** | **NO-GO** | `docs/arena/sieve.yaml` `rev` 仍刻意保持 `e8b76ea`（待 Phase 1 补齐 v2 结构化 JSON 基线后再升级） |
| **GitHub 开放看板** | **10 Open Issues / 7 Open PRs** | 见第四节；`#342`–`#347` 已全部关闭，剩余存量 PR 待 `IND-301`（`#337`）集中清理 |
| **开源归属（`NOTICE`）** | **已补齐（PR `#333` 已合入）** | 根级 [`NOTICE`](../NOTICE) 与 `README.md` / `docs/arena/sieve.yaml` 已写明派生自 `Goldbach-Proofs/leck`（Apache-2.0） |
| **上游 Arena（`sieve`）** | **锁定 v1 `41d90a1`**（`2026-12-10`） | `bad 98/0/0`，`good 145 ✅ / 1 ❌ / 4 🚫`，`🤷 28 ✅ / 2 ⌛`（5 个大库未过） |

---

## 二、Phase 0 状态（P0 止血与合规）

详细验收标准与后续 Phase 1–3 任务见 [`docs/INDUSTRIALIZATION_DISPATCH.md`](./INDUSTRIALIZATION_DISPATCH.md)：

1. **`IND-005`（Track B · `#346`）✅ 已合入（PR `#348`）**：修复 `crates/flk-cli/src/sandbox_linux.rs` 单线程竞态（300 ms fail-closed 退避）、`seccomp(TSYNC)` 严格 `ret == 0`、`openat` 逐段无跟随打开防尾斜杠/中间软链绕过，以及 `olean_fast::discover` 单元素免起线程；Linux 7.0 `taskset -c 0,1` 压测 **0/100 失败**（基线 **7/30**）。
2. **`IND-001`（Track A · `#342`）✅ 已合入（PR `#349`）**：移除 `crates/flk-kernel/src/compute.rs` 的 `dite`/`ite`/`List.*` 捷径及死代码（净减 1,303 行），为 `make_thunk` 擦除补 `!SYMBOLIC &&` 守卫，补齐 2 条 0 公理 `StrictArena` 红队 PoC（修复前均 `Accepted`）。
3. **`IND-002`（Track A · `#343`）✅ 已合入（PR `#350`）**：`compute.rs` `self.s.closed` 两处补齐 `OPEN_LEVELS` 守卫，新增 `tests/redteam_compute_levels.rs`（6 条用例，修复前 5/5 负例 `Accepted`）与 2 条变异守卫。
4. **`IND-003`（Track A · `#344`）✅ 已合入（PR `#351`）**：`V2Session::verify_wave_durable` 失败/`Declined` 原子回滚，`restore_checkpoint` 以 `self.failed |= ckpt.failed` 保证毒化严格单调，`TxQueryCache` 失效清空 `compute`，`V2Transaction` 增加 O(1) `arena_mut()` 校验与 `extra_theorems`/`inductive_blocks` 检查。
5. **`IND-004`（Track A · `#345`）✅ 已合入（PR `#352`）**：`infer`/`check_inner` `Val::Let` 与 `reduce::core` 补齐 `with_native_frame`（修复前 1 MiB 栈触发 `SIGABRT`），`reduce_app` `ABS` lambda 补 `charge_step()`。
6. **`IND-006`（Track A · `#347`）✅ 已合入（PR `#353` + `#354`）**：`#353` 为 `level.rs` 补齐迭代深度与 `imax` 分支预算上限；`#354` 解耦 `in_speculate: bool` 与 `budget: u64`、补齐 `delta` 计步与 `has_compute_budget()`（`>= 2_000_000_000`）。*注：将剩余预算直接透传至 `compute.rs` `Machine::fuel` 留作后续可选改进，未在 `#354` 顺手改动。*
7. **`IND-007`（Track D · `#335`）⬜ 待办**：补齐 `scripts/check_tier_b_pr.py` 漏配的 `crates/flk-{builtins-audit,ffi,wasm}/`、`NOTICE`/`LICENSE` 禁区前缀与前导点文件匹配。
8. **`IND-008`（Track D）✅ 已完成**：GitHub 仓库已由 `fast-lean-kernel` Rename 为 `goldbach-proofs-resources/sieve`（确认 301 重定向与 200 访问；Cargo 包/二进制改名留作独立原子单 `IND-302` / `#341`）。

---

## 三、性能与基准现状（严格诚实披露）

- **证据断层**：`bench_data/history.jsonl` 与 `bench_data/baselines/*.json` **最后更新于 `2026-12-09`（v1 `174fbb2`）**。v2（`#315`–`#329`）尚无结构化 JSON 基线落盘（`IND-101`–`IND-103` 负责补齐）。
- **上游 `arena.lean-lang.org`（`sieve @ 41d90a1`，v1，2026-12-17 实时读取）**：
  - 未通过 5 个大库：`navier-stokes-euler`（`✋` 误拒收）、`cedar`（`💥`）、`mathlib`（`💥`）、`con-leche`（`⌛`）、`cslib`（`⌛`），以及 2 例 `🤷` 超时（`eta-struct-major-no-whnf`、`eta-struct-major-and-no-whnf`）。
  - 对比 2026-12-17 榜首区间（`mathlib` NDJSON 虚拟时间）：`lean-jl` `48.8s`、`leck-kernel` `51.2s`（墙钟 `24.0s` / `1.6 GB`）、`alien` `52.3s`、`nano-lean` `53.6s`、`rpylean` `65.9s`、`slean` `70.6s`、`gruszka` `74.9s`（`1.8 GB`）。
- **v2 `.olean` 与 `Arena-238` 实测（`48c-goldbach-ci-xupt`，`--release`，单次冒烟，不可与 Arena NDJSON 虚拟时间直比）**：
  - 历史参考（`c0d8b88`）：`Init` `-j 16` `0.86s / 1,391 MiB`；`Batteries` `1.37s / 1,523 MiB`；`Mathlib` eager `11.94s / 5,135 MiB`（`user 141.0s`）、`--lazy-proofs` `41.93s / 3,143 MiB`；`Goldbach Main` eager `21.12s / 7,021 MiB`、`--lazy-proofs` `61.43s / 3,514 MiB`。
  - **最新（`3edc106`，Phase 0 合入后，`exit=0`）**：
    - `Init` `-j 16 --allow-unsafe`：`0.86s / 1,415 MiB`（`user 9.40s`）；
    - `Batteries` `-j 16 --allow-unsafe`：`1.36s / 1,519 MiB`（`user 14.18s`）；
    - `Mathlib` `-j 16 --allow-unsafe` eager：`11.87s / 5,134 MiB`（`user 143.98s`）；`--lazy-proofs`：`41.74s / 3,096 MiB`（`user 231.30s`）；
    - `Goldbach Main` `-j 16 --allow-unsafe` eager：`20.73s / 7,043 MiB`（`user 228.13s`）；
    - `Arena-238`（`--release`, 4T, `jobs=8`）：**238/238 PASS**（`98/98 bad`, `140/140 good`），`12.38s`（同机 `release-fast` 基线 `863df71` 为 `12.14s`、合体为 `12.53s`，1T/4T 严格一致性矩阵 0 分歧）。
- 完整数字见 [`docs/BENCHMARK_HISTORY.md`](./BENCHMARK_HISTORY.md)。

---

## 四、开放 GitHub 看板（截至 `2026-12-17`）

- **Open Issues（10 条）**：`#310`（外部 `Batteries`/`Mathlib` 复现）、`#326`（NDJSON 直写与多核解析，未落地）、`#334`（3 份规格文档旧称谓）、`#335`（`IND-007` `check_tier_b_pr.py` 禁区补齐）、`#336`（`.gitignore` Python 缓存）、`#337`（`IND-301` 看板清理）、`#338`（`IND-207` Goldbach 接入指南对齐 v2）、`#339`（`ndjson.rs`/`receipt.rs` 边角修复）、`#340`（`IND-203` `flk-ffi`/`flk-wasm` 收口）、`#341`（`IND-302` Cargo 包/二进制改名 `sieve`）。*注：`#123`、`#294`、`#323`–`#325`、`#327`–`#329` 与 Phase 0 `#342`–`#347` 均已关闭。*
- **Open PRs（7 条，待 `IND-301` / `#337` 清理）**：`#319`（已在 `583bdca` 移植，待核关闭）、`#244`/`#255`/`#260`/`#263`（基于已退役 v1 的探索 PR，待关闭归档）、`#314`/`#318`（待 Phase 1 基线稳定后决定是否变基评测）。

---

## 五、下次会话唤醒步骤

1. 阅读本文件与 [`docs/INDUSTRIALIZATION_DISPATCH.md`](./INDUSTRIALIZATION_DISPATCH.md)，确认当前所处阶段与活跃任务卡。
2. 检查 `git fetch origin && git status`，确认无人在同一核心文件上并发开单。
3. **当前推荐首单**：
   - `Track D` 收尾 **`IND-007`**（`#335`）与 **`IND-301`**（`#337`），正式关闭 Phase 0；
   - **进入 Phase 1（`IND-101`–`IND-104`）**：在 `goldbach-ci-xupt` 采集 `3edc106` 之后的 v2 结构化 JSON 基线落盘至 `bench_data/`，补齐大库 NDJSON 导出与 `leck-kernel` 同机对拍，评估 `IND-004` `core()` 栈帧守卫热路径开销与是否更新 `docs/arena/sieve.yaml` `rev`；
   - `Track B` 推进 **`IND-203`**（`#340`）与 **`IND-207`**（`#338`）。
4. 每次改动在独立 `git worktree` 进行，遵循“一卡一 PR、负向测试、同口径 JSON、文档同步”原则。

---

## 附录：历史里程碑摘要（v1 → v2）

- **M0–M5（2026-12-07 → 2026-12-09，v1 止于 `174fbb2`）**：建成双世界 `ExprPool` ↔ `NbeArena` 引擎、显式栈 Lazy NbE、`.olean`/`.olean.private` 两阶段 `--lazy-proofs`、`KPRF\x01` 守护、`ReceiptV1`、Guard-Mutation CI 与 32C 同机 Arena-238 基线（`174fbb2` 4T 并发 `3.311s`，4T 串行 `9.367s` / `441.4 MiB` / `108.35B` instr，`238/238 PASS`）。详表见 [`docs/BENCHMARK_HISTORY.md`](./BENCHMARK_HISTORY.md)。
- **v1 上游冻结（2026-12-10，`41d90a1`）**：以 `checkers/sieve.yaml` 接入 `leanprover/lean-kernel-arena`（PR `#443`/`#448`）。
- **v2 切换（2026-12-16，`d49dff7` → PR `#315` `e8b76ea` → `738c305`）**：引入派生自 `Goldbach-Proofs/leck` 的单值域统一 `Val` 内核并退役 v1 与 `src/sched`；拆分 7-Crate 工作区；加入流式 `.flksnap`、`V2Transaction`、抽离 `flk-builtins-audit`、加固 Linux 沙箱、新增 `flk-ffi`/`flk-wasm` 与 `rustfmt` 门禁。
- **Phase 0 工业化止血（2026-12-17，PR `#333` `863df71` → `#348`–`#354` `3edc106`）**：补齐 `NOTICE` 与 `INDUSTRIALIZATION_DISPATCH.md`，仓库改名为 `sieve`；合入 7 个原子 PR 清零 `IND-001`–`IND-006`（关闭 `#342`–`#347`），Guard-Mutation 增至 `65/65 KILLED`，消除 `main` CI 的 Landlock 抖动，完成 `Init`/`Batteries`/`Mathlib`/`Goldbach Main` `--release` `.olean` 冒烟。
