# 续跑留档与下次唤醒 Roadmap (HANDOFF_ROADMAP.md)

> **用途**：本文件是 `fast-lean-kernel` 项目的**唯一进度事实源（SSOT）与跨会话唤醒记忆**。
> 下次新开对话或继续对话时，直接读取本文件即可快速恢复上下文，从已验收的 **Demo 1.0（Wave-2 全绿）** 衔接推进 **M3 / Demo 2.0（`.olean` 直读 + DAG 多核并发对标官方 `leck`）**。

---

## 一、最新检查点快照（Wave-2 / Demo 1.0 圆满达成）

* **当前里程碑**：`M0` ✅ 完成 | `M1 (Wave-1)` ✅ 完成 | **`M2 (Wave-2 / Demo 1.0)` ✅ 全绿达成** → 下一步直奔 **`M3 / Demo 2.0`（`.olean` 直读 + 多核 DAG 并发对标官方 `leck`）**
* **GitHub 主仓**：`https://github.com/goldbach-proofs-resources/fast-lean-kernel`
* **本机持久化仓**：`/root/fast-lean-kernel`（48 核 / 329 GiB 可用内存，自带 `/root/.cargo/bin/rustc 1.99.1` 与官方测试集 `/root/fast-lean-kernel-assets/`）
* **历史云端基线（Wave-1 留档）**：首台竞价机 `ins-1zs17qvf`（`SA5.8XLARGE64`）运行后已回收，实付 `0.04` 元；本轮 Demo 1.0 238 全量基准已在 Spot VM 实机跑通并通过（`33.581s`）。

---

## 二、实测战果与记分板

### 1. Demo 1.0 Spot VM 238 用例全量对战成绩（post-PR-#77）
* **执行命令**：`python3 scripts/run_arena_bench.py --jobs 16 --timeout 60`（Spot VM）
* **`98 / 98` `bad/` 正确拒收**：**`0` unsound false accepts（红线绝对零失守）**
* **`140 / 140` `good/` 正确通过**：**`0` false rejects、`0` crashes、`0` timeouts**
* **总耗时**：**`33.581s`**（共 `238` 个用例）

### 2. `cargo test --release` 全量测试验收
* **汇总**：**`183 passed, 0 failed, 3 ignored`**（3 项为 `LEAN_INIT_LIB` 环境门控用例）
  * **Lib 单元测试（`cargo test --release --lib`）**：**`134` passed, `0` failed**
  * **集成测试（`tests/`，`49` passed, `0` failed, `3` ignored）**：
    * `level_nat_boundary`: `12` passed
    * `unit_level_nat`: `4` passed
    * `unit_olean`: `4` passed
    * `unit_olean_fast`: `2` passed + `1` `LEAN_INIT_LIB` ignored
    * `unit_olean_loader`: `5` passed + `1` `LEAN_INIT_LIB` ignored
    * `unit_parse_arena`: `9` passed
    * `unit_quot_inductive`: `2` passed
    * `unit_sched_cache`: `3` passed
    * `unit_sched_dag`: `4` passed
    * `unit_sched_weighted`: `4` passed + `1` `LEAN_INIT_LIB` ignored

### 3. Arena 238 记分板演化

| 里程碑 | 98 `bad/` 正确拒收 | 98 `bad/` 误放行 (红线=0) | 140 `good/` 正确通过 | Rust 测试套件 | 备注 |
| :--- | :---: | :---: | :---: | :---: | :--- |
| 官方基线 (`official v4.35`) | 98 | 0 | 150 | — | Mathlib 12.1T 指令 / 37.2m / 9.9 GB |
| Wave-1 (`main` 基线) | 0 (Declined) | **0** | 0 (Declined) | `89 / 89 ✅` | 前端解析/Arena/Level/Nat/Quot/Inductive 核心就绪 |
| **Wave-2 (`Demo 1.0` ✅)** | **98 / 98 ✅** | **0 ✅** | **140 / 140 ✅** | **`183 passed, 0 failed, 3 ignored` ✅** | Spot VM `scripts/run_arena_bench.py --jobs 16 --timeout 60` 总耗时 `33.581s`（post-PR-#77） |

---

## 三、Wave-2 核心交付与 Soundness 加固清单

1. **Issue `#4`（2 号 NbE 引擎：`whnf` / `infer_type` / `is_def_eq`）✅ 已闭环**
   * **显式栈迭代 NbE 核心**：完成 `src/kernel/{expr_pool,whnf,infer,defeq}.rs`，实现迭代式 `whnf`、`infer_type`、`is_def_eq`。
   * **红队 5 大防线全落地**：禁用传递闭包 Union-Find DefEq 缓存、严格 `is_prop` + `ensure_sort`、NbE 闭包严格携带 `level_subst` 与 `FVar` 上下文隔离、原生 `Nat` 1+14 白名单、`String` 按 Unicode 码点展开与构造子廉价启发式 + K-like 索引严格校验。
   * **结构 $\eta$ 与递归器热路径加固**：实现 Recursor major 参数的 Structure-Eta、unit-like Structure-Eta 在 `Recursor`/`Quot` 下的对称性修复、`RecShortcutArgs` 正向 pre-`whnf_core` `Nat.rec` 同余归约，以及 `src/arena/scratch.rs` 可扩容 `GenMap`（消除满表 100% 负载 O(N) 退化）。
2. **Issue `#5`（3 号声明与 6 阶段归纳/嵌套归纳/递归器流水线）✅ 已闭环**
   * 完成 `src/kernel/{decl,inductive}.rs` 顶层校验流水线：`unsafe`/`partial` 精确返回 exit `1` 拒收，`Lean.ofReduceBool`/`Lean.ofReduceNat`/`Lean.trustCompiler` 等未实现编译器公理返回 exit `2`（Declined）。
   * 落地严格身份等价的 `VerifiedTypeAnnotations`（`outParam`/`semiOutParam`/`optParam`/`autoParam`）与传递性 `restore_nested_rec` 恢复。
3. **跨模块与边界修复（1 号 / 5 号 / J 号集成）✅ 已闭环**
   * 修复 `src/parse/ndjson.rs` 中 `IdMap::set` 跨 sparse/dense 边界的重复 ID 绕过漏洞。
   * 补齐 `src/sched/{dag,weighted}.rs` 与 `src/parse/olean_fast.rs` 对 `ExprTag::FVar` 的模式匹配兼容。

---

## 四、各角色进度与 GitHub Issue 映射

| 角色 | 独占目录 | GitHub Issue | 状态 | 已交付关键文件 |
| :---: | :--- | :---: | :---: | :--- |
| **0 号 Lead** | `src/types.rs` / `main` | — | ✅ Wave-2 集成完毕 | `TEAM_CHARTER.md`, `WEAK_MODEL_SOP.md`, `types.rs`, `scripts/*` |
| **4 号 RedTeam** | `docs/audits/` / `tests/redteam/` | `#1` | ✅ **已闭环** | `docs/agents/NDJSON_SPEC_NOTES.md`, `docs/audits/BAD_98_TAXONOMY.md` |
| **1 号 Frontend** | `src/parse/` / `src/arena/` | `#2` ✅ / `#10` 🔜 | ✅ **Wave-2 加固完成**<br>🔜 下步 `.olean` 全量实战 | `src/arena/{intern,scratch}.rs`, `src/parse/{ndjson,olean,olean_fast,olean_loader}.rs` |
| **2 号 NbE** | `src/kernel/{expr_pool,level,nat_fast,whnf,defeq,infer}.rs` | `#3` ✅ / `#4` ✅ | ✅ **#3 & #4 双闭环** | `src/kernel/{expr_pool,level,nat_fast,whnf,infer,defeq}.rs` |
| **3 号 Inductive** | `src/kernel/{inductive,quot,decl}.rs` | `#5` ✅ | ✅ **#5 全闭环** | `docs/audits/INDUCTIVE_DESIGN_SPEC.md`, `src/kernel/{quot,inductive,decl}.rs` |
| **5 号 Perf** | `src/sched/` / `benches/` | `#9` 🔜 | 🟡 基础 DAG/加权调度已并入<br>🔜 下波主攻 Demo 2.0 极速并发 | `src/sched/{dag,weighted,session_cache}.rs` |
| **J 号 菜逼模型池** | 白名单单文件 | `#6`, `#7`, `#8` | 🟢 已完成 PR 合入并对齐 `FVar` | `src/parse/olean_fast.rs`, `src/sched/{dag,weighted}.rs` |

---

## 五、下一步计划：M3 / Demo 2.0（`.olean` 直读 + DAG 多核并发对标官方 `leck`）

1. **5 号 (`role-5-perf`) + `#9`**：基于已落地的 `src/sched/{dag,weighted,session_cache}.rs` 接通声明级 DAG 多核并行检验、单调会话缓存与火焰图剖析，消除热路径瓶颈。
2. **1 号 (`role-1-frontend`) + `#10`**：打通 `src/parse/{olean,olean_fast,olean_loader}.rs` 在大规模 `.olean` / Mathlib 依赖闭包上的端到端加载与校验，对标并超越官方 `leck`。
3. **4 号 (`role-4-redteam`)**：持续回归 `scripts/run_arena_bench.py --jobs 16 --timeout 60`（保持 `98/98` bad 零误放行、`140/140` good 全过）与 `cargo test --release` 全套测试。
