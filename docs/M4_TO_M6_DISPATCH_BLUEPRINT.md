> [!IMPORTANT]
> **已归档（Archived）**：本文件为 `2026-12-08` v1 时期（M4–M6 冲刺期）的历史规划，已被 **[`docs/INDUSTRIALIZATION_DISPATCH.md`](./INDUSTRIALIZATION_DISPATCH.md)** 取代，仅保留作历史追溯。

# `fast-lean-kernel` M4 Wave-2 → M5 → M6 总体规划与多 Agent 零冲突拆分蓝图

> **事实基线**：`M4 Wave-1`（`4b14b12` + `a3d5954`）+ `Wave-2/3/4`（当日累计 43 路并发 0 失败合入 `main`，CI 连绿，58/58 脚本自检 PASS，0 文档断链）。  
> **关联文档**：`docs/ARCHITECTURE_AND_METHODS.md`、`docs/DATA_FLYWHEEL.md`、`docs/BENCHMARK_HISTORY.md`、`docs/GOLDBACH_INTEGRATION_GUIDE.md`、`docs/arena/SUBMISSION_CHECKLIST.md`。

---

## 一、Wave-1 实测火焰图真相（精确到函数与 CPU 占比）

基于 `bench_data/baselines/m4_wave1_48c_profile238.json`（`238/238 PASS`，`P50 = 2.15ms`，`P90 = 180.9ms`，238 用例几何平均 `1.80×`）与 `bench_data/baselines/m4_wave1_perf_{magma,unfold_fb,app_lam,grind_cancel}.json`：

| 目标负载 | Wave-1 单进程实测 | `perf record` 实测主导热点 | 精准外科手术方案 | 归属 Issue & 轨道 |
| :--- | :---: | :--- | :--- | :---: |
| **`Init.Data.Char.Basic`**（阻断全量 668 模块 `Init`） | **5.24s OOM** (`2.68 GiB`) | `40.7% eval_to_val` + `4.5% get_rec` + `25% malloc/free` → `RawVec<NbeVal>::grow_one` | 修复含自由变量 + 大字面量（`0xd800`/`0x110000`/`2^32`）的 `Nat` 算子误落入 Peano `Nat.rec` | **`#158`** (Track K-1a, P0) |
| **`good/perf/app-lam.ndjson`** | **22.31s**（`nano-lean` `0.005s`） | **`39.4% ExprPool::mk_app` + `24.1% ScratchInternTable::grow` + `10.1% mk_lam` + `14.5% instantiate_bvar0` = 96%+** | `src/kernel/infer.rs` 批量采集 `App` 书脊 + 剥离 `Pi` 望远镜，一次 `instantiate_bvars` 替代 $O(K\cdot|DAG|)$ | **`#169`** (Track K-2) |
| **`magma` / `unfold_fb` / `grind_cancel`** | `53.6s` / `50.3s` / `28.0s` | `6.0%–8.2% NbeVal::clone` + `8.6%–11.8% malloc/_int_free` = **16.7%–18.8%** | `NbeVal: Copy` 外置 `BigUint` + 消除热路径 `.to_vec()` | **`#131`** (Track K-1b) |
| 同上 3 用例 + `Init` | 全线热点 | **`6.0%–8.6%` `KernelEnv::get_registered` + `get_rec`** | `src/kernel/mod.rs` 稠密 `NameId(u32)` 扁平 `Vec<u32>` 替代 `FxHashMap` + `ArenaCheckpoint` | **`#132`** (Track K-4) |
| 同上 3 用例 + `Char.Basic` | 全线热点 | **`2.3%–4.7%` `LevelPool::instantiate_level_params`** | `src/kernel/level.rs` 空参/零/无参 $O(1)$ 短路 + 小切片栈上映射 + 复用工作栈 | **`#170`** (Track K-3) |
| **`unfold-before-literal-fallback`** | **50.3s** (`+19.4%` 回退) | `53.8% eval_to_val`（展开顺序回退 + 重复求值死参数） | 修正字面量展开回退启发式 + `DeclMeta::used_args` 死参数跳过 | **`#168`** (Track K-1c) |
| **终极 4×–6× 指令悬崖**（M5 Top-3） | `magma` `53.6s` vs `0.22s` | **`50%` `eval_to_val` ↔ `readback_val` 往返** | 真值域 Hash-Consed `Val`/`Env`/`Spine` + `is_def_eq_val` 直比 | **`#171`** (M5) |

---

## 二、五轨零冲突内核文件锁与后续里程碑矩阵

> **铁律**：同一波并发的任意两张 Issue，其 `ALLOWED_FILES` 交集必须严格为 $\emptyset$。

| 并发轨道 | 独占文件锁 (`ALLOWED_FILES`) | 串行次序 | 推荐模型层 | 当前状态 |
| :--- | :--- | :--- | :---: | :---: |
| **Track K-1 (NbE/DefEq)** | `src/kernel/whnf.rs`, `src/kernel/defeq.rs`, `tests/unit_parallel_kernel.rs` | **`#158` → `#131` → `#168` → `#171`**（严格串行） | 独立 Gemini `pro` / Tier-S 审阅 | 🔓 `#158` `ready` |
| **Track K-2 (Type Infer)** | `src/kernel/infer.rs` | **`#169`**（与 K-1/K-3/K-4/K-5 0 重叠） | 独立 Gemini `pro` | 🔓 `#169` `ready` |
| **Track K-3 (Level Pool)** | `src/kernel/level.rs` | **`#170`**（0 重叠） | 独立 Gemini `pro` | 🔓 `#170` `ready` |
| **Track K-4 (Env/Arena)** | `src/kernel/mod.rs`, `src/arena/intern.rs` | **`#132`** → `#172`（0 重叠） | 独立 Gemini `pro` | 🔓 `#132` `ready` |
| **Track K-5 (Decl/Tele)** | `src/kernel/decl.rs` | **`#133`**（0 重叠） | 独立 Gemini `pro` | 🔓 `#133` `ready` |
| **Track F-1 (Olean Core)** | `src/parse/olean.rs`, `tests/unit_olean.rs` | 外部 `#118` 持锁 → 完成后解锁 `#172` | 外部 Agent | 🔒 外部锁定 |
| **Wave-5 Junior (8 路)** | 8 个独立新脚本（`#175`–`#182`，每脚本 ≤200 LOC） | 全部 8 路随时与 5 条内核轨道并发 | Junior Pool (`flash`) | 🔓 8/8 `ready` |
| **Track D-1 (M6 Daemon)** | `src/main.rs` + 新增守护模块与集成测试 | 等 `#132` (`ArenaCheckpoint`) 合入后解锁 **`#174`** | 独立 Gemini `pro` | ⏳ `blocked` |
| **Track P-1 (M5 PGO/Arena)** | `scripts/pgo.sh`, `docs/arena/fast-lean-kernel.yaml`, `docs/arena/SUBMISSION_CHECKLIST.md` | M4 Wave-2 收官后解锁 **`#173`** | 独立 Gemini `pro` | ⏳ `blocked` |

---

## 三、分波量化验收门槛（负面结果同等留档）

1. **M4-Wave2a（5 轨并发首波：`#158` + `#169` + `#170` + `#132` + `#133`）**：
   - `98/98 bad` = **0 误放行**；
   - `scripts/bench_init_matrix.py`：`Init.Data.Char.Basic` `< 1s` PASS，全量 668 模块 `Init` 消除 OOM 通关；
   - `good/perf/app-lam.ndjson`：`22.31s → < 0.5s`（目标 `< 0.1s`）；
   - 238 Arena 总 CPU 从 `308.9s` 压降至 **`< 220s`**；`GlobalArena::checkpoint()` 就绪解锁 M6 `#174`。
2. **M4-Wave2b（`#131` + `#168`）**：
   - `scripts/diff_flamegraph_summary.py` 实证 `NbeVal::clone + malloc/free` 热点从 `18%` 降至 `< 5%`；
   - `unfold-before-literal` / `unfold-before-literal-fallback` 从 `42.7s / 50.3s` 降至 **`< 2s`**；
   - 全球 Arena 45 用例对官方胜率突破 **`> 80%`**。
3. **M5（`#171` + `#172` + `#173`）**：
   - `magma-list-deep-n36` `53.6s → < 1s`，238 Arena 单线程 **`< 3s`**；
   - 全量 8,731 模块 Mathlib 通关且峰值 RSS **`< 2.5 GB`**；提交官方 `lean-kernel-arena` PR。
4. **M6（`#174`）**：
   - 预载 Mathlib + `ResearchSupport.Defs` 连续 100 次 `.kproof` 核验单次 **`< 20 ms`**，RSS 零漂移，传递公理闭包 100% 对齐 `CheckLemma.lean`。
