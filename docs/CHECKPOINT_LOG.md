# Checkpoint 留档日志 (CHECKPOINT_LOG.md)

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
