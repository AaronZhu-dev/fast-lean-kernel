# Sieve 工业化收口任务分配书 (`INDUSTRIALIZATION_DISPATCH.md`)

> **适用范围**：`Sieve`（原 `fast-lean-kernel`，仓库 `https://github.com/goldbach-proofs-resources/sieve`）v2 统一值域内核收口与生产化阶段。  
> **审计基线**：`origin/main @ 738c305`（`2026-12-17`）；上游 Arena `checkers/sieve.yaml` 当前锁定 v1 `41d90a1`（`2026-12-10`）。  
> **取代文档**：本文件取代已归档的 [`docs/M4_TO_M6_DISPATCH_BLUEPRINT.md`](./M4_TO_M6_DISPATCH_BLUEPRINT.md) 与 [`docs/agents/TASK_M0_M1_PLAN.md`](./agents/TASK_M0_M1_PLAN.md)，作为当前**唯一任务分配事实源**。

---

## 一、阶段切换声明与核心定位

本项目已结束“10 天高速原型冲刺 / 多路并发堆特性”阶段，正式进入**工业化收口期**。

### 1.1 真实差异化定位
- **不要在“极简 Arena 刷榜”上盲目卷特判**：`crates/flk-kernel` 源自 [`Goldbach-Proofs/leck`](https://github.com/Goldbach-Proofs/leck)（Apache-2.0，2026-12-17 稳居 `arena.lean-lang.org` #2，核心 `15.6k` LOC，`mathlib` NDJSON `51.2s` 虚拟 / `24.0s` 墙钟 / `1.6 GB`）。盲目往 `compute.rs` 堆特判只会扩大 TCB 并引入健全性漏洞。
- **Sieve 的真正护城河（主战场）**：**脱离 Lean 进程的纯安全 Rust `.olean` 校验闭环 + 默认小栈 / WASM32 兼容 + `--lazy-proofs` 两阶段证明剥离 + `KPRF\x01`（`.kproof`）常驻守护 + 沙箱 + `ReceiptV1` + `flk-builtins-audit`**（服务 Goldbach / AI4S 生产验证）。
- **Arena 目标**：在保证 `0` 误放行、`0` 误拒收、合规归属完整的前提下，以**同口径实测证据**升级上游 `checkers/sieve.yaml`，优先解决当前 v1 `41d90a1` 上 `navier-stokes-euler` 误拒收与 4 个大型语料崩溃/超时。

### 1.2 工业化四阶段冻结规则

| 阶段 | 名称 | 核心目标 | 准出硬门槛 |
| :---: | :--- | :--- | :--- |
| **Phase 0** | **止血与合规** | 清零已确认的健全性漏洞、栈溢出、CI 红灯与沙箱 P0 缺陷 | `IND-001`–`IND-008` 全部合入；`main` CI 全绿；每条健全性/栈洞附最小负向回归测试 |
| **Phase 1** | **真实基线与 TCB 决策** | 补齐 v2 Arena-238 + 10 大型 NDJSON 与 `leck-kernel` 同机 A/B | `bench_data/` 落盘 v2 结构化 JSON；`mathlib`/`cedar`/`con-leche`/`cslib`/`navier-stokes-euler` 结论明确；完成 `compute.rs` 收益评审 |
| **Phase 2** | **生产外围收口** | 补齐 `.flksnap`、`olean_lazy`、`flk-ffi`、`flk-wasm`、核内完备性与治理缺口 | `IND-201`–`IND-209` 闭环；所有公开 API 与 CLI 契约文档对齐 |
| **Phase 3** | **发布与上游同步** | 清理存量看板、可选二进制改名、bump 上游 `checkers/sieve.yaml` | `scripts/check_release_readiness.py` 全项 `GO`；外部 PR 含完整实测与 `NOTICE` 致谢 |

> **冻结令**：在 **Phase 0 全部清零且 `main` CI 连续转绿**之前：
> 1. 冻结一切新增内核性能优化特性（除非直接属于 Phase 0 修复）；
> 2. 冻结一切新建 `scripts/*.py` 与渲染器/仪表盘派单；
> 3. **暂停 Junior Pool（Tier-B）接单**（待 Phase 0 清零且 `scripts/check_tier_b_pr.py` 补全新 crate 禁区后再恢复，且仅限明确的单测/语料/文档单）。

---

## 二、四条专职赛道与文件独占边界

收口期由原 7 角色混战收敛为 **4 条专职赛道**（与历史角色书的映射见 [`docs/agents/TEAM_CHARTER.md`](./agents/TEAM_CHARTER.md)）：

| 赛道 | 职责域 | 安全级别 | 独占可写范围 | 严禁直接修改 | 对应旧角色 |
| :--- | :--- | :---: | :--- | :--- | :---: |
| **Track A · Core** | 内核健全性、栈安全、会话事务、完备性 | **Tier-S** | `crates/flk-kernel/**`、`crates/flk-ir/**`、内核相关 `tests/**`、`tests/guard_mutation/guards.toml` | `crates/flk-frontend/**`、`crates/flk-cli/**`、`scripts/**` | Role-2 / Role-3 |
| **Track B · Security & Surface** | Linux 沙箱、快照/收据、`.olean` 惰性加载、CLI、FFI/WASM | **Tier-A** | `crates/flk-cli/**`、`crates/flk-frontend/**`、`crates/flk-ffi/**`、`crates/flk-wasm/**`、`tests/redteam_daemon_m6.rs`、`tests/unit_olean*`、`tests/cli_e2e.rs` | `crates/flk-kernel/**`、`crates/flk-ir/**` | Role-1 / Role-4 |
| **Track C · Perf & TCB** | 同机基准、Arena 10 大库验证、`compute.rs` 收益审计、`flk-builtins-audit` | **Tier-A** | `bench_data/**`、`crates/flk-builtins-audit/**`、`docs/BENCHMARK_HISTORY.md`、既有基准 `scripts/**` | `crates/flk-kernel/**`（仅提报告与删减建议，改动由 Track A 落地） | Role-5 |
| **Track D · Maintainer & QA** | 主干集成、CI/门禁、合规 `NOTICE`、SSOT 文档、看板清理、发布与改名 | **Tier-S/A** | `.github/workflows/**`、`Cargo.toml`、`Cargo.lock`、`NOTICE`、`LICENSE`、`README.md`、`docs/**`、门禁 `scripts/**` | 非协调情况下不直接修改内核逻辑 | Role-0 / Role-4 |

---

## 三、通用工业化合入红线（每笔 PR 必检）

1. **一单一点，禁止巨型打包 PR**：单笔 PR 只解决一张任务卡；**禁止**在健全性修复 PR 中混入无关格式调整或投机优化（如 `#323`–`#329` 式的跨模块大合包不再允许）。
2. **文件独占与串行集成**：`crates/flk-kernel/src/lib.rs`、`compute.rs`、`equality.rs`、`infer.rs` 同一时刻只允许 **1 张**活跃 PR；后续 PR 必须等前序合入 `main` 后再变基。
3. **缺陷必带负向回归测试**：所有健全性、栈溢出、沙箱、TOCTOU、完备性修复 PR，必须附**修复前必挂 / 修复后必过**的最小测试；健全性守卫同步登记到 `tests/guard_mutation/guards.toml`。
4. **性能必带同口径 JSON 落盘**：任何宣称提速/降 RSS 的改动（或评估 `compute.rs` 快捷路径留存），必须提供**同机、同线程、同验证范围**的 `instructions:u` + 墙钟 + Peak RSS A/B，并将 JSON 落盘 `bench_data/`；严禁把 `.olean` 16T 墙钟与 Arena NDJSON 4T 虚拟时间直接相除对比。
5. **CI 与门禁真绿**：本地通过后再推送，远端 CI 禁止跳过或忽略失败；任何环境依赖测试必须显式标注 `#[ignore = "..."]`。
6. **文档同步**：改动涉及架构、策略、CLI 契约、基线或发版 `rev` 时，同一 PR 内同步更新 [`docs/HANDOFF_ROADMAP.md`](./HANDOFF_ROADMAP.md) 及对应文档。
7. **归属保护**：严禁删除或弱化根级 `NOTICE` 中对 `Goldbach-Proofs/leck` 的 Apache-2.0 归属声明。

---

## 四、原子任务卡清单

### Phase 0 — 止血与合规（P0，全部阻塞发布与上游 bump）

#### `IND-001` 移除或默认关闭 `compute.rs` 存在漏洞的 `dite` / `List.*` 快捷路径
- **优先级 / 赛道**：`P0` · `Track A`
- **前置依赖**：无
- **问题描述**（静态审计 @ `738c305`，`Sieve` 自增代码，不在 `leck` 中；对抗性自定义导出下可零公理推 `False`，标准 `Init` 下不触发）：
  1. `dite`（`crates/flk-kernel/src/compute.rs:869-886, 3462-3479, 3557-3658`）：`check_single_ctor_decidable` 未校验字段类型；`is_erased_const` 在 `SYMBOLIC` 探针中也会擦除任意类型 `Opaque` 为 `0`；`verify_dite_proof_proj_ast` 仅检查尾参数为 `Proj(Decidable, 1, BVar(2))`，未检查 `app_h.a()` 是否实际转发 `h.1`。且 `Decidable`/`dite` 不在 `--verify-builtins` 直接校验清单中。
  2. `List.brecOn`（`crates/flk-kernel/src/compute.rs:3403-3424, 3724-3924`）：Probe 2 直接调 `minor_cons`，从未核验 `List.rec` 规则 RHS 或 `cons` 字段序；运行时 `Need::Length`/`Need::Index` 写死沿字段 1 递归。反转 `cons (tl : List α) (h : α)` 可令 `List.length`/`List.get*` 与 `whnf` 矛盾。
- **默认处置策略（已确认）**：**先直接移除/关闭 `dite` 与 `List.brecOn`/`List.length`/`List.get*`（同步评估 `ite`）投机快捷路径以瘦身 TCB**；待 Phase 1 同口径 A/B 证明收益显著后，才允许在严格字段类型 + `List.rec` 规则校验 + `SYMBOLIC` 模式禁 `Opaque` 擦除的前提下重新评审引入。
- **独占文件 (`ALLOWED_FILES`)**：`crates/flk-kernel/src/compute.rs`、`tests/redteam_soundness_m4.rs`、`tests/guard_mutation/guards.toml`
- **验收标准**：
  - 新增 2 条最小 `StrictArena` 红队测试（自定义 `Decidable`/`dite` + `opaque secret`；反转字段序 `List.cons` + `List.length`）：修复前均能复现错误结果/误放行，修复后均返回 `Rejected`（exit 1）。
  - 跑通 `cargo test --release --locked -p flk-kernel`、`--test redteam_soundness_m4`、`--features force-iter` 与 `scripts/check_guard_mutation.py --strict`。

#### `IND-002` 修复 `compute.rs` `self.s.closed` 忽略 `OPEN_LEVELS` 的宇宙擦除缺陷
- **优先级 / 赛道**：`P0` · `Track A`
- **前置依赖**：`IND-001`（串行共享 `compute.rs`）
- **问题描述**：`crates/flk-kernel/src/compute.rs:2829-2840` 与 `3014-3024` 仅检查 `BVAR_MASK | HIGH_USE` 就以 `rhs` 为键写入 `self.s.closed`，忽略 `OPEN_LEVELS`。不同宇宙实例（如 `k.{1,0}` 与 `k.{0,1}`）命中同一 `Cell::Lam`，导致 `same_endpoint_one` 误判 defeq 并触发 `Eq.rec` K-归约（违背 Lean 4 defeq 与 subject reduction）。
- **独占文件 (`ALLOWED_FILES`)**：`crates/flk-kernel/src/compute.rs`、`tests/redteam_soundness_m4.rs`、`tests/guard_mutation/guards.toml`
- **验收标准**：
  - 在 `dispatch_const` / `make_thunk` 缓存守卫补齐 `OPEN_LEVELS`（对齐 `resolve_binary` 第 2592 行），并核查 `same_endpoint_one` 对含宇宙多态 `Cell` 的处理。
  - 新增 `k.{1,0}` vs `k.{0,1}` `Eq.rec` 负向回归测试，确认 `StrictArena` 拒收。

#### `IND-003` 修复 `V2Session` / `V2Transaction` `failed` 解毒漏洞与 `verify_wave_durable` 回滚
- **优先级 / 赛道**：`P0` · `Track A`
- **前置依赖**：无
- **问题描述**：`crates/flk-kernel/src/lib.rs:3812-3816, 3910-3968, 3714-3748, 5532-5560, 5606`：
  1. `verify_wave_durable` 先 `sync_decls` 修改 `self.owned`，失败或 `first_decline` 时不回滚，仅设 `self.failed = true`；
  2. `rollback_delta()` 在检查 `pending_delta.take()` 前无条件清 `self.failed = false`；
  3. `begin_tx`/`try_begin_tx`/`try_commit` 不检查 `self.failed`，且 `Drop for V2Transaction` 无条件清 `self.session.failed = false`；
  4. `arena_mut()` 暴露 `&mut GlobalArena` 而 `try_commit` 只检查 `arena.decls.len()`，同时 `TxQueryCache::invalidate` / `invalidate_heap_and_ctx` 未清理 `ComputeScratch`。
- **修复要求**：
  - `verify_wave_durable` 失败/decline 时原子回滚 `self.owned`（含 `by_name`/`upgrade`）与 `stats`；
  - `rollback_delta()` 仅在存在 `pending_delta` 并完整回滚后才恢复 `failed` 到进入 delta 前状态；
  - `begin_tx`/`try_begin_tx`/`try_commit` 拒绝 `self.failed == true`；`Drop for V2Transaction` 恢复 `v2_ckpt` 记录的 `failed` 状态而非硬写 `false`；
  - 收缩或显式标记 `arena_mut()` 的信任边界（仅允许 append-only 构造或改为只读借用 + 受控 intern 辅助方法），并在 `invalidate*` 中同步重置 `ComputeScratch`；
  - 检查 `V2Session::from_verified_snapshot` 文档与命名，避免与“已类型校验”混淆。
- **独占文件 (`ALLOWED_FILES`)**：`crates/flk-kernel/src/lib.rs`、`tests/unit_session_incremental.rs`、`tests/unit_kernel_v2.rs`
- **验收标准**：新增红队单测覆盖 `verify_wave_durable` 失败 → `rollback_delta()` / `begin_tx()` + drop → 后续查询/提交，确认被拒声明绝不泄漏。

#### `IND-004` 修复 `infer.rs` / `check_inner` `Val::Let` 剥离绕过深度守卫（以及 `force-iter` 盲区）
- **优先级 / 赛道**：`P0` · `Track A`
- **前置依赖**：无
- **问题描述**：`crates/flk-kernel/src/infer.rs:469-508` 在 `with_native_frame` 之前于 `while let Val::Let(d, x, b)` 内直接调 `self.sort(d)?` 与 `self.check(x, d)?`（`check_inner:338-340` 同理）。在类型标注 `d` 中深嵌套 `let` 会以 `depth == 0` 无限原生递归爆栈；而 `--features force-iter` 将 `NATIVE_DEPTH_LIMIT` 置 `0`，完全掩盖该路径。
- **修复要求**：对 `Val::Let` 剥离中的 `sort(d)` / `check(x, d)` 纳入 `with_native_frame`（或深度保护），并核查 `reduce.rs:139-150, 291-324` 的 `core -> reduce_app -> core` 递归边界。
- **独占文件 (`ALLOWED_FILES`)**：`crates/flk-kernel/src/infer.rs`、`crates/flk-kernel/src/reduce.rs`、`tests/unit_kernel_v2.rs`
- **验收标准**：在 **默认特性（非 `force-iter`）+ 1 MiB 线程栈** 下，新增深嵌套 `let _ : (let _ : ...)`（如深度 2,000）回归测试，不发生 `SIGSEGV`/栈溢出；同步确保 `--features force-iter` 与默认构建结果一致。

#### `IND-005` 拉绿 `main` CI：修复 `sandbox_linux.rs` 单线程竞态、`seccomp(TSYNC)` 与尾斜杠绕过
- **优先级 / 赛道**：`P0` · `Track B`
- **前置依赖**：无（**最高紧急度，优先拉绿 `main` CI**）
- **问题描述**：`738c305` 上 `CI & Soundness Gate` 在 `Cargo test (workspace release, locked)` 失败（须先在本机复现并确认失败用例，**禁止猜测结案**）。已知 `crates/flk-cli/src/sandbox_linux.rs` 存在 3 处缺陷：
  1. `verify_single_threaded()`（`445-456`）仅读一次 `/proc/self/status` `Threads:`，易撞上 `pthread_join` 与内核 `signal->nr_threads` 递减的竞态（`redteam_issue250_linux_sandbox_dir_landlock_and_seccomp_enforced` 中 `olean_fast::discover` 会拉起 `-j 4` 工作线程）；
  2. `apply_seccomp_filter()`（`747-759`）对 `SECCOMP_FILTER_FLAG_TSYNC` 失败时返回的**正数 TID** 误当作 `Ok(())` 吞掉；
  3. `pin_sandbox_dir_inner`（`458-488`）未拦截带尾斜杠的符号链接（如 `/bin/`）及中间目录符号链接。
- **修复要求**：
  - 在 `verify_single_threaded()` 中增加有界短退避等待（如最多等待数百 ms 轮询 `Threads: == 1` 并最终 fail-closed），同时避免在 `olean_fast::discover` 仅 1 个条目时无谓创建多线程；
  - `seccomp(TSYNC)` 要求返回值**严格等于 `0`**，非零正数返回明确错误（含 TID）；
  - 剥离尾斜杠后（必要时逐级 `O_NOFOLLOW` / `openat2(RESOLVE_NO_SYMLINKS)`）拒绝符号链接与中间路径符号链接，并注明非 Linux 限制。
- **独占文件 (`ALLOWED_FILES`)**：`crates/flk-cli/src/sandbox_linux.rs`、`crates/flk-frontend/src/parse/olean_fast.rs`（仅限 `entries.len() == 1` 线程数裁剪）、`tests/redteam_daemon_m6.rs`
- **验收标准**：
  - 复现并贴出 `738c305` 原失败测试日志；修复后连跑 `redteam_daemon_m6` ≥ 20 次全绿；
  - 新增单测覆盖：`/path/to/symlink/`（尾斜杠）、`TSYNC` 正数返回值拒绝逻辑；
  - `cargo test --workspace --release --locked` 与 GitHub Actions 全绿。

#### `IND-006` 修复 `level.rs` 无界原生递归 / `2^512` `IMax` 分支与 `self.budget` 语义复用
- **优先级 / 赛道**：`P0` · `Track A`
- **前置依赖**：无（与 `IND-001`–`IND-004` 文件无交集；注意 `self.budget` 若改 `equality.rs`/`lib.rs` 需排在 `IND-003` 之后）
- **问题描述**：
  1. `crates/flk-kernel/src/level.rs:425-430` `leq` 允许 8,192 层 `Max` 原生递归；`447-467` `decide` 允许最多 `2^512` 无预算 `IMax` 分支；`243` 硬编码 `depth >= 256` 未接入 `NATIVE_DEPTH_LIMIT`；`732` `flatten` 找到 `guard` 后未立即返回。
  2. `self.budget != u64::MAX` 同时表达“用户设了 `step_budget`”与“处于 `speculate()` 中”，且 `compare`/`eq_iter_compare` 的 `delta` 循环不计步、`nat.rs:642, 1035` 调 `compute` 不查 `budget`。
- **修复要求**：`level.rs` 补迭代/深度与分支预算上限（超限返回 `Declined` 而非 `Rejected`/爆栈）；将 `in_speculate: bool` 与 `step_budget: u64` 彻底拆分为独立字段（拆为独立子提交或在 `IND-003` 后执行）。
- **独占文件 (`ALLOWED_FILES`)**：`crates/flk-kernel/src/level.rs`、`crates/flk-kernel/src/equality.rs`、`crates/flk-kernel/src/lib.rs`（仅 `in_speculate` 字段）、`tests/level_nat_boundary.rs`
- **验收标准**：1 MiB 栈下 8,192 层左嵌套 `Max` 与多变量 `IMax` 均不爆栈、不挂死；设置 `tx.set_step_budget(u64::MAX - 1)` 不改变 `speculate()` 语义。

#### `IND-007` 修复 `check_tier_b_pr.py` 禁区漏配与 `audit_repo_hygiene.py` 对齐
- **优先级 / 赛道**：`P0` · `Track D`
- **前置依赖**：无
- **问题描述**：`scripts/check_tier_b_pr.py:28-37` 的 `TIER_S_FORBIDDEN_PREFIXES` 漏掉了 7-crate 拆分后新增的 `crates/flk-builtins-audit/`、`crates/flk-ffi/`、`crates/flk-wasm/`，以及 `NOTICE`、`LICENSE`、`scripts/check_tier_b_pr.py`、`scripts/audit_repo_hygiene.py`。
- **独占文件 (`ALLOWED_FILES`)**：`scripts/check_tier_b_pr.py`
- **验收标准**：补齐禁区前缀与自测用例，`python3 scripts/check_tier_b_pr.py --self-test` 与 `python3 scripts/run_scripts_selftest.py --strict` 通过。

#### `IND-008` 确认 `Goldbach-Proofs/leck` Apache-2.0 归属与 GitHub 仓库改名落地
- **优先级 / 赛道**：`P0` · `Track D`
- **前置依赖**：本 PR（`docs/industrialization-plan`）已新增根级 `NOTICE` 并在 `README.md` / `docs/arena/sieve.yaml` 写明归属。
- **人工待办与校验**：
  - 仓库管理员在 GitHub 网页将 `goldbach-proofs-resources/fast-lean-kernel` Rename 为 `goldbach-proofs-resources/sieve`（确认旧 URL 自动 301 重定向至新 URL）；
  - 核对 `NOTICE`、`LICENSE` 与 `Goldbach-Proofs/leck` 实际复用文件列表（确保无遗漏文件或多余宣称）；
  - 待 Phase 0/1 全部完成后，上游 `leanprover/lean-kernel-arena` `checkers/sieve.yaml` PR 中显式说明与 `leck-kernel` 的派生关系及差异。
- **独占文件 (`ALLOWED_FILES`)**：`NOTICE`、`LICENSE`、`docs/arena/sieve.yaml`、`README.md`

---

### Phase 1 — 真实同口径基线与 TCB 决策（P1）

#### `IND-101` 补齐 v2 Arena-238 + 266 全量 NDJSON 基线（落盘 `bench_data/`）
- **优先级 / 赛道**：`P1` · `Track C`
- **前置依赖**：`IND-001`–`IND-006`
- **目标**：消除 `bench_data/` 停留在 12-09 v1（`174fbb2`）的证据断层。在 Linux 测机上跑 `--strict-arena -j 1` 与 `-j 4` 的 Arena-238（含 `perf stat instructions:u` 虚拟时间）与 Arena-266 对拍，同时记录 `98/98 bad`、`140/140 good`、`28 static` 退出码。
- **独占文件 (`ALLOWED_FILES`)**：`bench_data/baselines/**`、`bench_data/history.jsonl`、`bench_data/budgets/**`、`docs/BENCHMARK_HISTORY.md`
- **验收标准**：`scripts/validate_baselines_schema.py --root bench_data --strict` 全绿；`docs/BENCHMARK_HISTORY.md` 同步登记并附二进制 SHA-256 与机型。

#### `IND-102` 验证上游 `sieve @ 41d90a1` 5 个未通过大库与全量 10 个外部大型 NDJSON
- **优先级 / 赛道**：`P1` · `Track C`
- **前置依赖**：`IND-101`
- **目标**：逐一导出并实测上游 `bench_data/manifests/issue238-3efc637b/sources.json` 中的 10 个大型 NDJSON（重点核查 v1 失败项）：
  - `navier-stokes-euler`（v1 `✋` 误拒收 — 必须确认 v2 是否 `accept`；若仍拒收，立即转 Track A 开 P0 单）
  - `cedar`（v1 `💥`）
  - `mathlib`（v1 `💥`）
  - `con-leche`（v1 `⌛`）
  - `cslib`（v1 `⌛`）
  - 以及 `init`、`std`、`reachability`、`magma-string-n4`、`magma-string-pair-n9` 和 2 例 `🤷` 超时用例（`eta-struct-major-no-whnf`、`eta-struct-major-and-no-whnf`）。
- **验收标准**：全部 10 题同机记录 `outcome`、`exit_code`、`wall_s`、`user_s`、`instructions:u`（虚拟时间）、`peak_rss_mib`；**负向结果（OOM/超时/误拒）如实落盘**。

#### `IND-103` 与 `leck-kernel`（及 `official`）同机同口径 A/B + `compute.rs` 收益评审
- **优先级 / 赛道**：`P1` · `Track C`（评审后由 `Track A` 执行代码裁剪）
- **前置依赖**：`IND-102`
- **目标**：
  - 在同一台机器上，用相同 NDJSON 与 `-j 4`（含 `-j 1`）对 `Sieve v2` vs `leck-kernel`（当前 `main` / v0.5.5）做全量 A/B，重点对比 `mathlib`/`init`/`std`/`cedar` 的 `instructions:u` 与 Peak RSS（查清 `Sieve` 相对 `leck-kernel` `1.6 GB` 多出的内存去向）；
  - 对比 **关闭 `dite`/`List.*`（`IND-001` 后）** 与 **历史开启版本** 的差异，以及 `compute.rs`（4.7k prod LOC）与 `nat_fast.rs`（3.5k prod LOC）在全量 `Mathlib` / `Goldbach Main` / `magma-*` 上的真实收益，形成书面留存/裁剪决议（写入 `docs/BENCHMARK_HISTORY.md`）。
- **额外注意**：在 `docs/BENCHMARK_HISTORY.md` 同步对比 `.olean` 模式下 `Sieve`（eager & `--lazy-proofs`）与 `leanchecker --fresh` 的同线程成绩，明确区分 `leanchecker`（官方 C++）与 `leck-kernel`（Rust 独立内核）命名。

#### `IND-104` 核查并闭环 `flk-builtins-audit` 对 `compute.rs` 依赖原语的覆盖范围
- **优先级 / 赛道**：`P1` · `Track C`
- **前置依赖**：`IND-001`
- **目标**：确认 `crates/flk-builtins-audit/src/lib.rs` 中 `WATCHED_STATIC_PATHS` 与 `CANONICAL_BUILTIN_NAMES` 的差异（当前 `Decidable`/`dite` 仅在 watchlist 而未直接校验）；若后续决定保留任何 `compute.rs` 快捷路径，必须将其前置原语纳入 `--verify-builtins`。同时评估 `docs/GOLDBACH_INTEGRATION_GUIDE.md` 是否应将 `--verify-builtins` 设为生产推荐默认参数。
- **独占文件 (`ALLOWED_FILES`)**：`crates/flk-builtins-audit/src/lib.rs`、`tests/cli_e2e.rs`

---

### Phase 2 — 生产外围安全收口与核内完备性（P1/P2）

#### `IND-201` `.flksnap` 安全与信任边界收口
- **优先级 / 赛道**：`P1` · `Track B`
- **前置依赖**：`IND-005`
- **问题描述**（`crates/flk-frontend/src/snapshot.rs`、`crates/flk-cli/src/lib.rs`）：
  1. `compute_merkle_root`（`212-225`）实为单层**无密钥** SHA-256，注释/文档多处误称“Authenticate / Merkle root”，伪造快照可重算校验和绕过校验；`verify_snapshot_inputs` 在 `provenance.is_empty()` 时直接返回 `Ok(0)`。
  2. `load_snapshot_file`（`2226-2311`）先校验再二次读取，存在同长覆写 TOCTOU。
  3. `stripe_size = 1` 在大文件上可诱发 GiB 级无界分配（`1395, 1759, 2201, 2212`）。
  4. `compute_stripe_digests` / `verify_file_stripes_bounded` / `verify_snapshot_inputs`（`186, 2115, 2512`）吞掉 worker panic。
  5. CLI 缺陷：`--snapshot-in` 对 `--lazy-proofs` 快照做公理审计会把降级定理误报为公理且丢失原证明依赖（`2524-2599`）；`--snapshot-in` 遗漏 `receipt.inputs`（`2495-2560`）；`--snapshot-in` + `--kproof` + `--snapshot-out` 丢失 `provenance` 与 `extra_theorems`（`2983-3258`）；`--serve-kproof --snapshot-in` 忽略 `SNAPSHOT_FLAG_PUBLIC_ONLY` 且响应不含 `taint`（`4207-4247`）；`--snapshot-in X --snapshot-out X` 先删输入文件（`4606-4611`）。
- **验收标准**：明确“`.flksnap` 仅提供完整性防损坏，不提供抗恶意伪造（若需跨主机信任需外部签名/HMAC，单列需求）”；改为单次读入边读边算 SHA-256 消除 TOCTOU；给 `stripe_size` 设合理下限与 `try_reserve`；传播 worker panic；逐条修完上述 5 个 CLI 缺陷并补集成测试。

#### `IND-202` `olean_lazy.rs` 补齐 `FileIdentity` 跨波 TOCTOU 检查与 `ndjson.rs` 内存护栏
- **优先级 / 赛道**：`P1` · `Track B`
- **前置依赖**：`IND-005`
- **问题描述**：`crates/flk-frontend/src/parse/olean_lazy.rs:68-81, 718-784` 未记录/校验 `dev/ino/ctime/mtime`（`olean_private.rs` 已有实现）；`ndjson.rs:943-956, 2579-2712` 无独立单行长度上限且按 `byte_len / 59` 做不可失败 `Vec::with_capacity`；`parse_ndjson` 注释仍误称全局 hash-consed；`cli/lib.rs:2463, 3103-3223` 独立 `--kproof --allow-unsafe` 漏调 `enforce_kproof_compiler_axiom_gate`。
- **独占文件 (`ALLOWED_FILES`)**：`crates/flk-frontend/src/parse/olean_lazy.rs`、`crates/flk-frontend/src/parse/ndjson.rs`、`crates/flk-cli/src/lib.rs`、`tests/unit_olean_lazy.rs`、`tests/unit_ndjson_fast.rs`
- **验收标准**：复用 `FileIdentity` 校验；为 NDJSON 增加单行上限与 `try_reserve`；补齐独立 `--kproof` 编译器公理门禁与回归测试。

#### `IND-203` `flk-ffi` 内存安全修复与 `flk-wasm` 定位对齐
- **优先级 / 赛道**：`P1` · `Track B`
- **前置依赖**：无
- **问题描述**：
  1. `crates/flk-ffi/src/lib.rs:84, 131, 185` 对未初始化 `err_buf` 建 `&mut [u8]` 属 UB；未文档化 `data` 与 `err_buf` 不可重叠及 `isize::MAX` 上限；`write_err`（`28-40`）按字节截断会劈裂 UTF-8；`panic = "abort"` 下会直接终止宿主进程且 `flk.h` 未说明；`flk_verify_snapshot` 误称 Authenticate 且无类型校验。
  2. `crates/flk-wasm` 无 `cdylib` / `wasm-bindgen` / `extern "C"` 导出，仅是能过 `wasm32` 编译的 `rlib`；`verify_snapshot_bytes` 返回 `safe_checked = arena.decls.len()` 易误导。
- **独占文件 (`ALLOWED_FILES`)**：`crates/flk-ffi/**`、`crates/flk-wasm/**`
- **验收标准**：改用 `MaybeUninit<u8>` 或原始指针写入 `err_buf`；按 UTF-8 字符边界截断；在 `flk.h` 写明非重叠与 abort 契约；修正 snapshot 返回口径；明确 `flk-wasm` 保持纯 `rlib` 并在文档标注（若要对外提供 JS/Wasmtime 导出另开 `cdylib` 需求单）。

#### `IND-204` 修复 `same_syntax` 潜伏变量捕获与 `replace_scope` 过期类型不变量
- **优先级 / 赛道**：`P1` · `Track A`
- **前置依赖**：`IND-006`
- **问题描述**：`crates/flk-kernel/src/equality.rs:73-88` 复用 `ABS` 绑定变量时未检查对侧自由变量（虽当前调用链未触发，但 `audit_support` 或未来调用方可触发）；`lib.rs:1749, 2140-2156` `replace_scope` 未在 `Val::Local` 类型内替换，导致 `type(y) == domain` 不变量失效。
- **验收标准**：`same_syntax` 改用 `self.eigen(d, merge(self.scope_top(s), self.scope_top(t)))`（或 `self.local(d)`），补负向单测；评估并修复/显式断言 `replace_scope` 类型不变量。

#### `IND-205` 修复核内完备性与边界错误（`Nat.succ`、`MAX_BITS`、`is_reflexive`、`Const` 28 位、`validate_string`）
- **优先级 / 赛道**：`P2` · `Track A`
- **前置依赖**：`IND-006`
- **包含项**：
  1. `equality.rs:596-610, 1146-1159` `Nat.succ` 剥离增加 `self.prim.nat_canonical` 检查；
  2. `nat.rs`（`MAX_BITS = 1<<30`）与 `crates/flk-ir/src/nat_fast.rs`（`MAX_NAT_RESULT_BITS = 1<<24`）统一上限，超限改为 `Declined`（exit 2）或回退 delta，避免误报 `Rejected`（exit 1）；
  3. `inductive.rs:409-422` 将 `is_reflexive` 移到 `telescope`（`whnf`）之后，避免 `abbrev F := Nat → T` 漏判；
  4. `source.rs:980-1037, 1358-1397, 2414-2439` 为 `ExprTag::Const` 补 `(hot.a as usize) < arena.names.len()` 校验，避免 28 位静默截断，并为 `from_arena_subset` 补环检测；
  5. `nat.rs:552-568` 在 `Char.ofNat` 缺失时不提前缓存 `string_valid_after`；
  6. `lib.rs:4876` `validate_tx_expr` 对 `loose_bvar_range == u16::MAX` 补精确回退；`TransparencyMode::Default` 与 `Instances` 区分或显式文档化。
- **验收标准**：每条均配最小单元/回归测试。

#### `IND-206` 收敛 `flk-kernel` 递归/迭代双份实现漂移与巨石文件拆分
- **优先级 / 赛道**：`P2` · `Track A`
- **前置依赖**：`IND-103`
- **目标**：对齐 `compare` 与 `eq_iter_compare` 已知漂移（`prev_a`/`prev_b` 更新、`separated()` 触发条件、`eval_call` vs `eval_iter_inner` 的 `MAX_CALL_ARITY`）；在**零行为变更**前提下按职责拆分 `crates/flk-kernel/src/lib.rs`（6,701 行，分离 `V2Session`/`V2Transaction`/调度器/`audit_support`）与 `compute.rs`（依据 `IND-103` 决议）。

#### `IND-207` 更新 `docs/GOLDBACH_INTEGRATION_GUIDE.md` 至 v2（核对线协议与 CLI）
- **优先级 / 赛道**：`P2` · `Track B`
- **前置依赖**：`IND-201`、`IND-202`
- **目标**：逐节核对 `docs/GOLDBACH_INTEGRATION_GUIDE.md`（当前基线 `75558fd`）中的 `src/` 旧路径、`mmap` 描述、`IncrementalCheckSession` → `V2Session` 迁移、`.flksnap` 信任边界与 `--verify-builtins` 建议。

---

### Phase 3 — 发布、看板清理与上游同步（P2）

#### `IND-301` 清理存量 GitHub 看板（10 Open Issues / 7 Open PRs）
- **优先级 / 赛道**：`P1` · `Track D`
- **前置依赖**：无（可与 Phase 0 并发）
- **存量清单与建议处置**（截至 `2026-12-17`）：
  - **Open Issues（10）**：
    - `#323`–`#329`（7 条）：对应 commit `883217f` / `a9f1b30` / `c0d8b88` / `3a77b05` / `37d429f` 已合入，逐条核对遗留尾项后关闭，未闭环项转挂本文档对应 `IND-*` 卡片；
    - `#310`（`Batteries` / `Mathlib` 外部验证）：待 `IND-102` / 外部复现后关闭；
    - `#294`（v1 `shared-subterm`）：v2 已替换旧引擎，附 `IND-101` 实测后关闭；
    - `#123`（12-08 Demo 2.0 历史战报）：标记归档并关闭。
  - **Open PRs（7）**：
    - `#319`：已在 `583bdca` 移植合入，核对无遗漏后关闭；
    - `#244`、`#255`、`#260`、`#263`（12-09–12-11 基于 v1 的 `AaronZhu-dev` 优化 PR）：因 v1 已退役，礼貌说明并关闭，有价值思路在 Phase 1 后重新评估；
    - `#314`、`#318`（12-16 `AaronZhu-dev` PR）：待 `IND-103` 基线稳定后决定是否基于最新 `main` 变基并同机 A/B。

#### `IND-302` 独立原子 PR：将 Cargo package / 二进制名从 `fast-lean-kernel` 改为 `sieve`（可选）
- **优先级 / 赛道**：`P2` · `Track D`
- **前置依赖**：`IND-008`、GitHub 远端 Rename 完成、CI 全绿
- **说明**：当前代码/Cargo/脚本/CI 中仍有 **126 处** `fast-lean-kernel` 引用（含 `Cargo.toml`、`scripts/arena_build.sh`、`scripts/audit_repo_hygiene.py`、`scripts/bench_*.py` 等）。必须独立于功能/修复 PR 完成，并在 `docs/arena/sieve.yaml` 同步更新 `run:` 路径。

#### `IND-303` 上游 `leanprover/lean-kernel-arena` `checkers/sieve.yaml` 版本升级 PR
- **优先级 / 赛道**：`P2` · `Track D`
- **前置依赖**：`IND-001`–`IND-008`、`IND-101`–`IND-103`、`IND-201`–`IND-203`
- **验收标准**：
  - 将 `docs/arena/sieve.yaml` 的 `rev` 锁定为已验证 40 位 `HEAD` SHA（确保 `url` 指向 `goldbach-proofs-resources/sieve` 且远端可达）；
  - `scripts/check_release_readiness.py` 全项 **`GO`**；
  - 向 `leanprover/lean-kernel-arena` 递交更新 `checkers/sieve.yaml` PR，正文完整披露：`NOTICE` 与 `Goldbach-Proofs/leck` 派生关系、AI 辅助开发声明、同机 `mathlib`/10 大库实测与 `41d90a1` → 新版差异。

---

## 五、本机验证命令速查

```bash
export PATH="$HOME/.cargo/bin:$PATH"

# 1. 文档、卫生、YAML 与基线 Schema 门禁
python3 scripts/audit_repo_hygiene.py --strict
python3 scripts/check_repo_docs.py
python3 scripts/verify_arena_yaml.py docs/arena/sieve.yaml
python3 scripts/validate_baselines_schema.py --root bench_data --strict
python3 scripts/run_scripts_selftest.py --strict

# 2. Rust 核心与差分门禁
cargo fmt --all -- --check
cargo clippy --workspace --all-targets --locked -- -D warnings
cargo check -p flk-kernel --no-default-features --target wasm32-unknown-unknown --locked
cargo test --workspace --release --locked
cargo test --release --locked --features force-iter -p flk-kernel --lib
cargo test --release --locked --features force-iter \
  --test unit_kernel_v2 --test redteam_soundness_m4 --test unit_quot_inductive --test unit_session_incremental

# 3. 守卫变异门禁
python3 scripts/check_guard_mutation.py --jobs 4 --strict
```
