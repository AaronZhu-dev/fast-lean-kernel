# 续跑留档与下次唤醒 Roadmap (HANDOFF_ROADMAP.md)

> **用途**：本文件是 `fast-lean-kernel` 项目的**唯一进度事实源（SSOT）与跨会话唤醒记忆**。
> 下次新开对话或继续对话时，直接读取本文件即可快速恢复上下文，从已验收的 **Demo 2.0（M3 并行 DAG + `.olean`/`.olean.private` 引擎全绿）** 衔接推进 **M4 单线程性能外科手术（Wave 1 P1–P6 & Wave 2 P7–P9，目标 238 Arena `< 2–3s` + 全量 668 模块 `Init`）**。

---

## 一、最新检查点快照（Checkpoint 07：Wave-5 13 路全胜 / 日累计 56/56 + 全量 668 模块 `Init` 首通 + `.olean` 突破 10.22×）

* **当前里程碑**：`M0`–`M3 (Demo 2.0)` ✅ | `M4 Wave-1` ✅ | **`M4 Wave-2a`（Wave-5 13/13 并发零失败 + 4 项外包 PR `#188`/`#189`/`#190`/`#192` + `fueled-chain` 回归修复 `96990a9`，11 阶段飞轮全绿、26/26 基线 schema 全绿）✅** → 下一步：**集成收尾外包 PR（`#199` PGO、`#200` `nat_fast.rs`、`#201` 语料画像、`#202` `#194`/`#195`/`#196` 审计修复）+ 解锁 `#174`（M6 `--serve-kproof`）+ 启动 Wave-2b `#131`（`NbeVal: Copy` 外置 `BigUint` 与零 `.to_vec()`，攻坚占总 CPU 82.5% 的 Top-6 慢用例）**
* **M4-Wave2a (`96990a9`) 48 核实盘成绩单**：
  * **全量 668 模块 Lean 4.36.0 `Init`（66,150 声明）**：**`20.42s` / `1,329.8 MiB` RSS PASS**（从 `80 GiB OOM` 压缩 **58×**）；`Init.Data.Char.Basic` `0.146s / 31.5 MiB`、`Init.Classical` `0.268s / 55.0 MiB`
  * **Arena 238**：`238/238 PASS`（`98/98 bad`, 0 误放行）；总 CPU 和 `433.68s → 308.87s →` **`92.68s`**（**`4.68×` vs Base、`3.33×` vs Wave1**）；`--jobs 10` 墙钟 `62.67s →` **`26.46s` (`2.37×`)**；`P50 = 2.33ms`、`P90 = 28.71ms`（**`42.6×` vs Base**）、`P99 = 12.40s`（**`3.55×`**）
  * **全球 Arena 45 公共用例 PK（45/45 PASS）**：对 **`official`** 胜率 **`86.7%` (39/45)、几何平均 `8.26×`、总耗时 `2.41×`**；对 **`alien`** 胜率 **`64.4%` (29/45)、几何平均 `1.93×`、总耗时 `1.76×`**；对 **`con-ron`** `73.3%`（`5.89×`）；对 **`nanoda`** `55.6%`（`2.63×`）；单项 `beta-ladder` (`14ms`) & `unfold-before-literal-fallback` (`6ms`) 达 **世界 #2**、`app-lam` (`23ms`) & `unfold-before-literal` (`5ms`) 达 **世界 #4**
  * **`.olean.private` 8 核 vs 官方 `leanchecker --fresh`**：4 模块（18,290 声明）总加速突破 **`10.22×`**（`0.456s` vs `4.658s`，`40,119` vs `960` const/s），峰值 RSS 仅官方 **`0.22×`**（`94.0` vs `434.8 MiB`）
  * **M6 守护模块 & 离线 HTML 指挥舱**：`src/daemon.rs`（`#183` / PR `#188`，18/18 PASS）与 `GlobalArena::checkpoint/rollback`（`#132`）全部就绪；`scripts/render_html_dashboard.py`（`#186` / PR `#189`）产出纯离线零外链 HTML 指挥舱
* **GitHub 主仓**：`https://github.com/goldbach-proofs-resources/fast-lean-kernel`
* **架构、飞轮、Goldbach 与多波派单权威文档**：`docs/M4_TO_M6_DISPATCH_BLUEPRINT.md`、`docs/ARCHITECTURE_AND_METHODS.md`、`docs/DATA_FLYWHEEL.md`、`docs/GOLDBACH_INTEGRATION_GUIDE.md`、`docs/BENCHMARK_HISTORY.md`、`bench_data/README.md`、`docs/arena/fast-lean-kernel.yaml`、`docs/arena/SUBMISSION_CHECKLIST.md`
* **Wave-2b / M5 一键飞轮 + 全量 `Init`/`Std` 矩阵验收命令**：
  ```bash
  cargo test --release --test redteam_soundness_m4 --test unit_kproof_wire --test unit_kproof_cli --test unit_kproof_daemon --test cli_e2e
  python3 scripts/bench_init_matrix.py --bin ./target/release/fast-lean-kernel --lean-path "$LEAN_INIT_LIB" --modules Init.Data.Char.Basic,Init.Classical,Init,Std --threads 8 --timeout 90 --mem-limit-gib 8 --json
  python3 scripts/flywheel_run.py --bin ./target/release/fast-lean-kernel --tests ~/arena-assets --out-dir /tmp/wave2b_flywheel --label M4-Wave2b-48c --commit $(git rev-parse --short HEAD) --jobs 10 --timeout 120 --baseline-arena bench_data/baselines/m4_wave2a_48c_arena238.json --budget bench_data/budgets/m4_48c_default.json --olean-suite-modules Init.Prelude,Init.Core,Init.Data.Nat.Basic,Init.Data.List.Basic --lean-path "$LEAN_INIT_LIB" --olean-threads 8 --leck-baseline bench_data/baselines/m4_infra_48c_leck_fresh.json --leaderboard-ref bench_data/baselines/arena_leaderboard_ref.json --dashboard-out /tmp/wave2b_flywheel/dashboard.md --json
  python3 scripts/render_html_dashboard.py --history bench_data/history.jsonl --profile Base=bench_data/baselines/m3_demo2_48c_profile238.json --profile Wave1=bench_data/baselines/m4_wave1_48c_profile238.json --profile Wave2a=bench_data/baselines/m4_wave2a_48c_profile238.json --profile Wave2b=/tmp/wave2b_flywheel/profile.json --olean-ours /tmp/wave2b_flywheel/olean_suite.json --olean-leck bench_data/baselines/m4_infra_48c_leck_fresh.json --leaderboard-ref bench_data/baselines/arena_leaderboard_ref.json -o /tmp/flk_dashboard_wave2b.html
  ```

---

### 历史快照：M3 / Demo 2.0（`231fe12`）
* **云端验证节点**：Spot VM (`SA5.8XLARGE64` 32C64G, `ubuntu@124.223.7.92`) 实机全量跑通 238 Arena（`--jobs 16`, `--jobs 1`, `--threads 4`, `--threads 8`）与 Lean 4.36.0 `.olean` + `.olean.private` 验证。

---

## 二、实测战果与记分板

### 1. M3 / Demo 2.0 实机验收成绩（Spot VM & WSL，post-`231fe12`）
* **238 Arena 多线程等价性与基准**：
  * `--jobs 16`（Spot VM）：**`98 / 98` `bad/` Rejected**（`0` unsound false accepts）、**`140 / 140` `good/` Accepted**（`0` false rejects/crashes/timeouts），总耗时 **`33.371s`**（`--jobs 1` 单线程基线：**`222.387s`**）。
  * `--threads 4`（`47.31s`）与 `--threads 8`（`79.64s`）全量遍历 238 Arena 同样达成 **`98 / 98` `bad/` Rejected + `140 / 140` `good/` Accepted**，并行结果与单线程 100% 一致。
* **Lean 4.36.0 `.olean` + `.olean.private` 实测**：
  * `Init.Prelude`（`--threads 8`）：**`ACCEPTED`**，`wall=0.114s`，`rss=13.7MiB`（`2,352` decls，`127` inductive blocks）。
  * `Init.Core`（`--threads 8`）：**`ACCEPTED`**，`wall=0.283s`，`rss=26.7MiB`（`4,487` decls，`197` inductive blocks）。

### 2. `cargo test --release` 全量测试验收（M3 本地最新）
* **汇总**：**`212 passed, 0 failed, 12 ignored`**（环境门控用例；含新增 `tests/unit_parallel_kernel.rs` **12 / 12** 全绿）
  * **Lib 单元测试（`cargo test --release --lib`）**：**`138` passed, `0` failed**
  * **集成测试（`tests/`，`74` passed, `0` failed, `12` ignored）**：含 `unit_parallel_kernel`（`12` passed）、`unit_olean_private`（PR #90）、`unit_ndjson_fast`（PR #96）、`unit_sched_weighted` / `unit_sched_cache`（Issue #97 / PR #99）及原有 `level_nat_boundary`、`unit_level_nat`、`unit_olean*`、`unit_parse_arena`、`unit_quot_inductive`、`unit_sched_dag` 全部通过。

### 3. Arena 238 记分板演化

| 里程碑 | 98 `bad/` 正确拒收 | 98 `bad/` 误放行 (红线=0) | 140 `good/` 正确通过 | Rust 测试套件 | 备注 |
| :--- | :---: | :---: | :---: | :---: | :--- |
| 官方基线 (`official v4.35`) | 98 | 0 | 150 | — | Mathlib 12.1T 指令 / 37.2m / 9.9 GB |
| Wave-1 (`main` 基线) | 0 (Declined) | **0** | 0 (Declined) | `89 / 89 ✅` | 前端解析/Arena/Level/Nat/Quot/Inductive 核心就绪 |
| Wave-2 (`Demo 1.0` ✅) | **98 / 98 ✅** | **0 ✅** | **140 / 140 ✅** | `183 passed, 0 failed, 3 ignored ✅` | Spot VM `--jobs 16 --timeout 60` 总耗时 `33.581s`（post-PR-#77） |
| **M3 (`Demo 2.0` ✅)** | **98 / 98 ✅** | **0 ✅** | **140 / 140 ✅** | **`212 passed, 0 failed, 12 ignored` ✅** | Spot VM `--jobs 16` `33.371s` / `--jobs 1` `222.387s`；`--threads 4/8` 等价全绿；`Init.Prelude`/`Init.Core` `.olean`+`.olean.private` `ACCEPTED` |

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

## 五、下一步计划：M4 单线程性能外科手术（Wave 1 P1–P6 & Wave 2 P7–P9）

> 历史 M3 目标（`#9` DAG 并行调度与单调会话缓存、`#10` `.olean` + `.olean.private` 闭环加载、CLI `--olean` / `--threads`）已全部落地并合入 `origin/main`（`231fe12`）。

1. **M4 Wave 1（Tier S 优化 P1–P6，4 条互不重叠文件轨道）**：
   * **W1-A (`src/arena/intern.rs`, `src/kernel/expr_pool.rs`)**：`P2b`（`ExprPool::mk_*` 全局只读查重保留 `GlobalArena` `ExprId`）、`P5a`（`DeclMeta::body_head`）。
   * **W1-B (`src/kernel/inductive.rs`, `src/kernel/infer.rs`)**：`P6`（`validate_proj_safety` 冗余 `whnf` 跳过与非依赖字段 `O(F)` 批量 `lower_bvars`）。
   * **W1-C (`src/kernel/whnf.rs`)**：`P1`（停止在 `closed_memo` 拆分左嵌套 `App` 书脊）、`P2a`（零分配 `is_already_whnf_fast`）、`P3a`（`AbbrevStrict`、`NatBinOp` `FVar`/右操作数优先、`whnf_cache` 探针）、`P4a`（`whnf_core` 惰性 `Proj`）。
   * **W1-D (`src/kernel/defeq.rs`)**：`P3b`（14 个原生 `Nat` 算子 `allow_shortcut` 与非结构 $\eta$ 构造子 `is_ground_value`）、`P4b`（`ProjShortcutArgs` 正向快捷键与惰性 `Proj`）、`P5b`（非递归消去器包装 `delta_priority`）。
2. **M4 Wave 2（Tier A 架构优化 P7–P9）**：
   * **`P7`**（`infer_type_fast` / `is_prop_fast`、Step 5 O(1) non-`Prop` 旁路与 `!p1` 短路）、**`P8`**（惰性 `bvar_env` + `(ExprId, top_fv)` 无碰撞 `open_cache` + `NbeEnvFrame` 斜二进制跳表指针）、**`P9`**（`NbeVal: Copy` 外部化 `BigUint`、零分配 `eval_to_val`、`DeclMeta::body_after_lams`、`used_args` 精确基元调用记忆化）。
3. **M4 验收目标**：238 Arena 单线程（`--jobs 1`）总耗时从 `222.387s` 压降至 **`< 2–3s`**，`98/98` bad 零误放行、`140/140` good 全绿，并一次打通 **668 模块全量 Lean 4.36.0 `Init`**（消除 `Array.extract_*` / `String.utf8EncodeChar_*` 瓶颈）。
