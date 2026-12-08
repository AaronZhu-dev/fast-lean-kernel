# `fast-lean-kernel` 架构与方法全景手册 (ARCHITECTURE_AND_METHODS.md)

> **基准快照**：`origin/main @ 93dcc35`（36,493 行 Rust + 43 脚本 + 16 集成测试）  
> **定位**：双轨并行架构——**轨道 A** 冲击 [`arena.lean-lang.org`](https://arena.lean-lang.org/) 全球 Top 1–3；**轨道 B** 成为 Goldbach / AI4S 生产级 10×–50× 核验引擎（`.olean.private` + `KProof` `KPRF\x01` 增量守护）。

---

## 一、实测基线与性能瓶颈解剖（48 核 Linux 实机测量）

### 1. 已验证核心优势
| 维度 | `fast-lean-kernel` (`93dcc35`) 实测 | 同机对照组实测 | 优势倍率 |
| :--- | :--- | :--- | :---: |
| Arena 238 健全性 | `98/98 bad` **0 误放行** + `140/140 good` **100% 通过**（`jobs=16`, `60.04s`） | `con-ron 4T` 在 `proj-applied-struct`/`unfold-before-literal` 耗尽 fuel、`magma-list-deep-n36` 超时 | Soundness 完胜 |
| Arena `good/init-prelude.ndjson` | 4T **`0.07s` / 14.6 MiB**（1T `0.19s` / 11.4 MiB） | `con-ron 4T` `0.78s` / 39.5 MiB；`con-leche 4T` `0.75s` / 25.8 MiB；`official` `0.38s` | **5.4×–11.1×** |
| Lean 4.36.0 `.olean.private`（`--fresh` 同口径） | `Init.Prelude` 8T **`0.109s` / 14.6 MiB**<br>`Init.Core` 8T **`0.176s` / 24.1 MiB**<br>`Init.Data.Nat.Basic` 8T **`0.271s` / 26.8 MiB**<br>`Init.Data.List.Basic` 8T **`0.335s` / 33.6 MiB** | `leanchecker --fresh`：`0.72s / 101 MiB`、`1.05s / 108.5 MiB`、`1.27s / 111.6 MiB`、`1.54s / 113.8 MiB` | **4.6×–6.6× 墙钟<br>3.4×–6.9× 低 RSS** |
| 大型闭包加载 | `Lean` 2,419 模块 ext4 加载 `3.63s` / 718 MiB；669 模块 `ResearchSupport.Defs` 加载 `0.240s` / 113.8 MiB | 无需 `lean4export` 6.2 GB 文本导出 | Mathlib 级底座 |

### 2. 单线程热点解剖（`perf record` + 源码审计实锤）
在 238 Arena 上，`p50` 仅 **`5.04 ms`**，但 **Top-25 `perf/*` 用例占据 `99.2%` 的累计 CPU 时间（`517.08s`）**，且全量 668 模块 `Init` 在 25s 超时。

实时 `perf record -F 499 -g` 在 `proj-applied-struct.ndjson` 与 `magma-list-deep-n36.ndjson` 抽样结果高度一致：
1. **`whnf::eval_to_val`（48.5%–52.8% CPU）**：`src/kernel/whnf.rs` 每次调用都在边界强制 `readback_val` + `rollback`，且在 `closed_memo` 处拆碎左嵌套 `App` 书脊，同时 `whnf_core` 对 `Proj` 强制升格 `DeltaMode::Full`。
2. **`libc::malloc` + `_int_free`（11.6%–12.4% CPU）**：`eval_to_val`/`readback_val`/`subst_levels`/`instantiate_bvars` 高频堆分配临时 `Vec` 与 `FxHashMap`，`Const` 宇宙层级切片反复 `.to_vec()`。
3. **`<NbeVal as Clone>::clone`（6.0%–6.7% CPU）**：`NbeVal` 内联持有 `BigUint` 导致无法实现 `Copy`。
4. **`KernelEnv::get_rec` + `get_registered`（~6.0% CPU）**：对稠密整数 `NameId(u32)` 使用 `FxHashMap` 哈希查询而非扁平 `Vec<u32>` 直接索引。
5. **会话缓存命中率仅 `15.2%`**（`Init.Core`：`8,396 hits / 46,978 misses`）：`src/kernel/expr_pool.rs` 构造新项不回查 `GlobalArena`，返回带 `SCRATCH_EXPR_BIT` 的临时 ID，无法写入 `MonotonicSessionCache`。

---

## 二、全球 Arena Top-10 内核方法学对标

| 排名 | 内核 | 语言 / 线程 | 健全性 | Mathlib 虚拟时间 (指令) | Mathlib 墙钟 / RSS | 可迁移核心技法 |
|---:|---|---|---:|---:|---:|---|
| 1 | `alien` | CL / 1 | 98/150 | **56.6s** (339.7G) | 1.98m / 10.7GB | 真 NbE + 免驱逐大堆缓存 |
| 2 | `nano-lean` | Rust / 4 | 98/150 | **62.4s** (374.7G) | 33.6s / 5.0GB | Hash-Consed De Bruijn + 闭包 NbE + PGO |
| 3 | `gruszka` | Rust / 4 | 98/150 | **79.3s** (476.0G) | **24.9s / 1.9GB** | **Hash-Consed `Val`/`Env`/`Spine` NbE + 惰性证明块 + 命名空间块窃取** |
| 4 | `mathgraph` | Rust / 2 | 98/150 | **87.4s** (524.5G) | 76.6s / 4.6GB | `sokonanoda` 健全性修复 + 深层 env 剪枝 |
| 6 | `rpylean` | RPython / 1 | 98/150 | **89.6s** (537.6G) | 62.3s / 4.1GB | 元追踪 JIT 特化热递归子循环 |
| 7 | `pestka` | Aver→Rust / 4 | 98/150 | **4.15m** (1.5T) | 2.32m / 3.5GB | 跨声明开变量规范化缓存（项级替换天花板） |
| 8 | `kefir` | Rust / 1 | 98/150 | **5.00m** (1.8T) | 4.25m / **2.5GB** | 16 MiB 跨声明持久求值状态 + `<=2^19` 固定覆盖缓存 |
| — | `official` | C++ / 1 | 98/150 | **33.7m** (12.1T) | 37.2m / 9.9GB | 官方参考内核基线 |

### 核心方法论收敛（3 层阶梯）
- **阶梯 1（M4 Wave 1–2：消除退化与分配风暴，目标 238 Arena 1T `< 2–3s` + 全量 `Init` 668 模块通关）**：
  - `P1–P6`（书脊保整、`is_already_whnf_fast`、14 原生 Nat 快捷键、`ProjShortcutArgs` & 惰性 `Proj`、`validate_proj_safety` $O(F^2)\to O(F)$、`VerifiedTypeAnnotations` 跳过）；
  - `P7–P9` + 火焰图外科手术（`NbeVal: Copy`、`NameId` 扁平 `Vec<u32>`、`GlobalArena` 反查 P2b、`infer_type_fast` / Step 5 `!p1` 短路、`TcState` 按 worker 绑定消 `Mutex`）。
- **阶梯 2（M5：冲击 Top 1–3，目标 Mathlib `< 60–90s` & `< 2.5 GB` RSS）**：
  - **True Hash-Consed NbE**：`is_def_eq` 直接比对 `ValId` / `EnvId` / `SpineId`，只在极端路径 readback；
  - **Gruszka 惰性证明块**：定理体延迟物化、核验即毁，峰值 RSS 压至 `< 2.5 GB`；
  - **PGO + `target-cpu=native`**：通过规划中的 PGO 构建脚本统一编译。
- **阶梯 3（Goldbach / AI4S 生产级 Drop-In）**：
  - `src/parse/kproof.rs` 零 `serde` 读取 `KPRF\x01` 二进制证书；
  - `GlobalArena::checkpoint()`/`rollback()` + `DeclDag::from_arena_range` + `MonotonicSessionCache::retain_below`：一次常驻 Mathlib 基座，毫秒级连续核验 100 份 Goldbach 提交；
  - `src/parse/olean_loader.rs` + `src/parse/olean_private.rs` 完整支持 Lean 4.36 `isModule` 与 `.olean.private` 额外 `private import`。

---

## 三、内核 14 维遥测指标契约

为避免优化“盲人摸象”，所有核心模块逐步暴露以下 14 维计数至 `CheckStats` / `--json` / `--profile-top N`：
1. Per-Decl Top-K 慢声明榜（名、墙钟 ns、`whnf`/`defeq`/`infer` 次数、scratch 分配数）；
2. `MonotonicSessionCache` 分表统计（`whnf`/`infer`/`defeq` 各自 `tls_hits`/`rwlock_hits`/`misses`/`rejected_scratch`）；
3. `whnf` 漏斗（`already_whnf_fast` / 本地命中 / `eval` / `readback`）；
4. NbE 归约构成（`beta`/`zeta`/`delta`/`iota`/`quot`/`proj`/`nat_native` vs `nat_fallback`）；
5. NbE 浪费探针（`closed_memo_spine_splits`/`concat_spines`/`nbe_vals_alloc`/`eval_mid_readbacks`）；
6. `is_def_eq` 8 步漏斗（`ptr_eq`/`local_cache`/`rec_shortcut`/`proj_shortcut`/`structural`/`proof_irrel`/`p1_shortcircuit`/`eta`）；
7. `infer_type` 与 `is_prop` 快路径命中率；
8. `ExprPool` 替换风暴（`scratch_allocs`/`global_hits`/`instantiate_bvars`/`abstract_fvar`/`subst_levels`）；
9. `GenMap` 饱和与 75% 强制清零次数；
10. `LevelPool` 持久化锁与重放节点数；
11. `inductive.rs` `verified_anns_runs` 与 `proj_safety` 归约次数；
12. `WeightedSchedule` 续体命中、窃取次数、条件变量休眠与 worker 利用率；
13. `DagStats`（层数、最大宽度、关键路径）全量透出；
14. Worker `peak_scratch_bytes` 与 `shrink_events`。
