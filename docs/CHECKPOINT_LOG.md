# Checkpoint 留档日志 (CHECKPOINT_LOG.md)

## Checkpoint 03 — M3 / Demo 2.0 圆满达成 & `origin/main` (`231fe12`) 全绿验收
- **里程碑**：M3 / Demo 2.0（`.olean` + `.olean.private` 并行 DAG 内核、`--olean` CLI、`topo_sort_olean_arena` 修复与 `shrink_if_bloated()`）；`origin/main` 已快进对齐至 `231fe12`（继承 PR #89、#90、#94、#96、#99）
- **Arena 238 实机战果（Spot VM）**：
  - **`--jobs 16`**：**`98 / 98` `bad/` Rejected**（`0` unsound false accepts）、**`140 / 140` `good/` Accepted**（`0` false rejects/crashes/timeouts），总耗时 **`33.371s`**（`--jobs 1` 单线程基线：**`222.387s`**）
  - **多线程等价验证**：`--threads 4`（`47.31s`）与 `--threads 8`（`79.64s`）同样 **`98 / 98` `bad/` Rejected + `140 / 140` `good/` Accepted**
- **Lean 4.36.0 `.olean` + `.olean.private` 实测**：
  - **`Init.Prelude`**（`--threads 8`）：**`ACCEPTED`**，`wall=0.114s`，`rss=13.7MiB`（`2,352` decls，`127` inductive blocks）
  - **`Init.Core`**（`--threads 8`）：**`ACCEPTED`**，`wall=0.283s`，`rss=26.7MiB`（`4,487` decls，`197` inductive blocks）
- **`cargo test --release` 验收**：
  - **`212` passed, `0` failed, `12` ignored**（含新增 `tests/unit_parallel_kernel.rs` **12 / 12** 全绿及 `138` lib 单元测试）
- **M3 核心工程修复与交付**：
  - **`topo_sort_olean_arena` & `DeclDag::build` 去伪环**：移除 `UnitSpan::Block` / `Decl::Inductive` 对 `outParam`/`semiOutParam`/`optParam`/`autoParam` 的无条件依赖边（保留真实 `ExprTag::Const` 边与传递边），消除 `Init.Core` 的 `InductiveBlock -> autoParam` 人造环
  - **`shrink_if_bloated()` 内存防膨胀**：在 `TcState::reset_for_decl`（`src/kernel/mod.rs`、`src/kernel/expr_pool.rs`、`src/kernel/level.rs`、`src/arena/scratch.rs`）回收极端声明后残余的超阈值容量，防止多核常驻内存膨胀
  - **并行 DAG 内核与 CLI**：`ParallelEnv` 前缀截断、单调跨线程会话缓存（`MonotonicSessionCache`）、加权工作窃取调度（`WeightedSchedule`）以及 `--olean`/`--lean-path`/`--public-only`/`--strict-arena`/`--allow-unsafe`/`--threads`/`--stats`/`--json` CLI 全部合入
- **下一步入口**：见 `docs/HANDOFF_ROADMAP.md` 第五节（**M4 单线程性能外科手术：Wave 1 P1–P6 & Wave 2 P7–P9**，目标 238 Arena `< 2–3s` 与全量 668 模块 `Init` 中的 `Array.extract_*` / `String.utf8EncodeChar_*` 证明提速通关）

## Checkpoint 02 — Wave-2 圆满收官 & Demo 1.0 (238/238) 全绿达成
- **里程碑**：M2 / Wave-2（Demo 1.0 主引擎联调）全绿达成；`#4` (NbE `whnf`/`infer`/`defeq`) 与 `#5` (`decl`/`inductive`/`recursor`) 闭环
- **Arena 238 实机战果（Spot VM，`scripts/run_arena_bench.py --jobs 16 --timeout 60`，post-PR-#77）**：
  - **`98 / 98` `bad/` Rejected**（`0` unsound false accepts）
  - **`140 / 140` `good/` Accepted**（`0` false rejects、`0` crashes、`0` timeouts）
  - 总耗时：**`33.581s`**（238 用例）
- **`cargo test --release` 验收**：
  - **`183` passed, `0` failed, `3` env-gated ignored (`LEAN_INIT_LIB`)**
  - `134` lib unit tests passed (`0` failed)
  - `49` integration tests passed across `level_nat_boundary` (12), `unit_level_nat` (4), `unit_olean` (4), `unit_olean_fast` (2 + 1 `LEAN_INIT_LIB` ignored), `unit_olean_loader` (5 + 1 `LEAN_INIT_LIB` ignored), `unit_parse_arena` (9), `unit_quot_inductive` (2), `unit_sched_cache` (3), `unit_sched_dag` (4), `unit_sched_weighted` (4 + 1 `LEAN_INIT_LIB` ignored)
- **核心 Soundness 与性能加固**：
  - `#4`：显式栈迭代 NbE `whnf`/`infer_type`/`is_def_eq`（`src/kernel/{expr_pool,whnf,infer,defeq}.rs`）、红队 5 大防线、Recursor major Structure-Eta、`RecShortcutArgs` 正向 pre-`whnf_core` `Nat.rec` 同余归约、可扩容 `GenMap`（`src/arena/scratch.rs`）、unit-like Structure-Eta `Recursor`/`Quot` 对称性修复
  - `#5`：`src/kernel/{decl,inductive}.rs` 声明与 6 阶段归纳/嵌套归纳/递归器流水线、`unsafe`/`partial` exit `1` 拒收、未实现编译器公理 exit `2`（Declined）、严格身份等价 `VerifiedTypeAnnotations`（`outParam`/`semiOutParam`/`optParam`/`autoParam`）、传递性 `restore_nested_rec` 恢复
  - 边界与兼容修复：`IdMap::set` 跨 sparse/dense 边界重复 ID 绕过修复（`src/parse/ndjson.rs`），以及 `src/sched/{dag,weighted}.rs` 与 `src/parse/olean_fast.rs` 的 `ExprTag::FVar` 兼容
- **下一步入口**：见 `docs/HANDOFF_ROADMAP.md` 第五节（M3 / Demo 2.0：`.olean` 直读 + DAG 多核并发对标官方 `leck`）

## Checkpoint 01 — Wave-1 全员交卷 & 下班前安全留档 @ 2026-12-07 19:46 CST
- **里程碑**：M0 完成 + M1 第一波（1/2/3/4 号）全绿验收
- **验证结果**：`cargo test --release --lib` **89 passed, 0 failed (0.58s)**；266/266 官方 NDJSON 100% 零报错解析（EPYC 9754 单线程 230.3 MiB/s / 0.235s）；`cargo build --release` 通过（11.97s）
- **云端资产**：竞价机 `ins-1zs17qvf` 已由腾讯云自然回收，实耗 0.04 元，`TX1-HX` 余额 103.71 元，无夜间空烧
- **代码同步**：本机 `/root/fast-lean-kernel` + GitHub `goldbach-proofs-resources/fast-lean-kernel` (`main`) 双端对齐
- **下次唤醒入口**：见 `docs/HANDOFF_ROADMAP.md` 第四、五节（Wave-2 直冲 Demo 1.0 过 238 用例）
