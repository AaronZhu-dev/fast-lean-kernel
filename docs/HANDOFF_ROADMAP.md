# 续跑留档与下次唤醒 Roadmap (HANDOFF_ROADMAP.md)

> **用途**：本文件是 `fast-lean-kernel` 项目的**唯一进度事实源（SSOT）与跨会话唤醒记忆**。
> 下次回家新开对话或继续对话时，直接让 0 号哈基米读本文件，即可 30 秒内无缝唤醒全部战队继续推进 **Wave-2（Demo 1.0 主引擎联调）**！

---

## 一、最新检查点快照（Wave-1 圆满收口）

* **更新时间**：`2026-12-07 19:46 (CST)`
* **当前里程碑**：`M0` ✅ 完成 | `M1 第一波（全部基础模块与规格考古）` ✅ **全绿验收完成** → 下一步直奔 **`M1→M2 第二波（Demo 1.0 主引擎联调过 238 用例）`**
* **GitHub 主仓**：`https://github.com/goldbach-proofs-resources/fast-lean-kernel`（`main` 已同步最新 Wave-1 全量代码）
* **本机持久化仓**：`/root/fast-lean-kernel`（48 核 / 329 GiB 可用内存，已自带 `/root/.cargo/bin/rustc 1.99.1` 与全套 266 官方测试集 `/root/fast-lean-kernel-assets/`）
* **远端竞价机状态**：
  * 首台竞价机 `ins-1zs17qvf`（`SA5.8XLARGE64`）在运行约 48 分钟后被腾讯云正常竞价回收，**实付仅 0.04 元**，`TX1-HX (夏)` 账上余额剩余 **103.71 元**，夜间零空烧费用；
  * **代码 0 字节丢失**（已完整保存于本机 `/root/fast-lean-kernel` 与 GitHub `main`）；
  * 下次需要 32 核独立压测/跑全量 Mathlib 时，可随时用 `TX1-HX`（建议把竞价 `MaxPrice` 设到 `0.80 元/h` 或选上海八区）30 秒重拉新机并运行 `scripts/sync_to_spot.sh push`。

---

## 二、Wave-1 实测战果与记分板

### 1. 本机 48 核合体验收（2026-12-07 19:45）
* **`cargo test --release --lib`**：**`89 passed; 0 failed`（耗时 0.58s）**
  * 1 号 `arena` + `parse`：**14 / 14 通过**，**266 / 266 全量真实官方 NDJSON（54.03 MiB，22,715 条声明）100% 零报错解析**（竞价机 EPYC 9754 单线程 **0.235s / 230.3 MiB/s**，本机 **0.447s**，零 `serde`、零 `unsafe`、0 `clippy` 告警）；
  * 2 号 `kernel::level` + `kernel::nat_fast`：**55 / 55 通过**（30 项宇宙层级含 441 组 `{0..=4}^3` 穷举语义预言机、10,000 层链与 $2^{500}$ 共享 DAG 压测 + 25 项 `u64`/`BigUint` 全 16 原生运算）；
  * 3 号 `kernel::quot` + `kernel::inductive`：**20 / 20 通过**（6 项 `Quot` 校验 + 14 项严格正性 / `all` 伪造 / 互递归分裂 / `.proj`+`Prop` 089–094 精确规则 / `is_k` 与大消去矩阵 / 严格 $\alpha$-等价防 Proof-Irrel 投毒）；
* **`cargo build --release`（Fat LTO）**：通过（11.97s）；
* **总代码与审计文档规模**：约 **12,700 行**（Rust 核心与单测 + 3 份高密度实测规范文档）。

### 2. Arena 238 记分板基线

| 里程碑 | 98 `bad/` 正确拒收 | 98 `bad/` 误放行 (红线=0) | 140 `good/` 正确通过 | 89 项单元自测 | 备注 |
| :--- | :---: | :---: | :---: | :---: | :--- |
| 官方基线 (`official v4.35`) | 98 | 0 | 150 | — | Mathlib 12.1T 指令 / 37.2m / 9.9 GB |
| **当前 `main` (Wave-1)** | 0 (Declined) | **0** | 0 (Declined) | **89 / 89 ✅** | 前端解析/Arena/Level/Nat/Quot/Inductive 核心均就绪，待 Wave-2 接通 `whnf`/`infer`/`defeq`/`decl` |

---

## 三、各哈基米进度与 GitHub Issue 映射

| 角色 | 独占目录 | GitHub Issue | 状态 | 已交付关键文件 |
| :---: | :--- | :---: | :---: | :--- |
| **0 号 Lead** | `src/types.rs` / `main` | — | ✅ Wave-1 集成完毕 | `TEAM_CHARTER.md`, `WEAK_MODEL_SOP.md`, `types.rs`, `scripts/*` |
| **4 号 RedTeam** | `docs/audits/` / `tests/redteam/` | `#1` | ✅ **已闭环** | `docs/agents/NDJSON_SPEC_NOTES.md` (412行), `docs/audits/BAD_98_TAXONOMY.md` (271行) |
| **1 号 Frontend** | `src/parse/` / `src/arena/` | `#2` (M1) ✅<br>`#10` (M3) ⏸️ | ✅ **M1 闭环** | `src/arena/intern.rs` (1461行), `scratch.rs` (609行), `src/parse/ndjson.rs` (1973行) |
| **2 号 NbE** | `src/kernel/{level,nat_fast,whnf,defeq,infer}.rs` | `#3` (M1) ✅<br>`#4` (M2) 🔜 | ✅ **#3 闭环**<br>🔜 下波主攻 `#4` | `src/kernel/level.rs` (1880行), `src/kernel/nat_fast.rs` (1218行) |
| **3 号 Inductive** | `src/kernel/{inductive,quot,decl}.rs` | `#5` (M1-M2) 🟡 | 🟡 **前半段闭环**<br>🔜 下波主攻 `decl.rs` + Nested 展开 | `docs/audits/INDUCTIVE_DESIGN_SPEC.md` (394行), `quot.rs` (968行), `inductive.rs` (3424行) |
| **5 号 Perf** | `src/sched/` / `benches/` | `#9` (M3) ⏸️ | ⏸️ 休眠待命 | M2 过 238 用例后唤醒 |
| **J 号 菜逼模型池** | 白名单单文件 | `#6`, `#7`, **`#8` (现已解锁!)** | 🟢 全部可认领 | 外部弱模型随时按 `WEAK_MODEL_SOP.md` 提 PR |

---

## 四、Wave-2 唤醒后精确作战计划（直奔 Demo 1.0 过 238 用例！）

### Step 0（0 号 Lead 先干 5 分钟：补齐 Wave-1 汇总的 3 处跨模块契约）
根据 1/2/3/4 号在 Wave-1 实测反馈的接口清单，Wave-2 启动前由 0 号一次性落盘以下公共支撑（零破坏现有 89 单测）：
1. **在 `GlobalArena`（或 `src/arena/intern.rs`）增补 `WellKnownNames` 预驻留表**：覆盖 `Nat` + 1+14 原生 `Nat.*` 白名单（**禁拦截 `Nat.log2` / `Nat.pred`**）、`Bool`/`Bool.true`/`Bool.false`、`String`/`String.ofList`、`List`/`Char`/`UInt32`、`Quot.*`、`Eq`、编译器信任公理（`Lean.ofReduceBool`/`Lean.ofReduceNat`/`Lean.trustCompiler`）；
2. **确认 `inductive_blocks` 原子块边界**：1 号已在 `GlobalArena.inductive_blocks: Vec<InductiveBlockSpan>` 无损保留原子块边界，3 号 `decl.rs` 可直接按此构造 `InductiveBlockRef`（无需推翻 `src/types.rs` 导致大面积返工！）；
3. **补齐局部 `FVar` 分配与 `EnvCtx` 轻接口**：让 2 号 `whnf`/`infer`/`defeq` 实现 3 号已定义好的 `InductiveOracle` 与 `ProjOracle` 两个 Trait！

### Step 1（并发派出 Wave-2 铁三角）
1. **2 号 (`role-2-nbe`) 攻克 `#4`**：实现 `src/kernel/whnf.rs`、`src/kernel/infer.rs`、`src/kernel/defeq.rs`
   * **必须死守 4 号红队 5 大防线**：
     1. 禁用传递闭合 Union-Find DefEq 缓存（改为顺序无关成对缓存，封杀 Lean #14806）；
     2. `is_prop(ty)` 必须 `ensure_sort(infer(ty))`，遇 stuck sort 直接报错（封杀 Lean #14807）；
     3. NbE 闭包严格携带 `level_subst` 且区分 Eval/Infer，开放项缓存绑定唯一 `FVar`（封杀 `closure-level-subst`/`pi-closure-context`/`open-term-cache-context`）；
     4. 原生 Nat 严守 1+14 白名单；`String` 按 Unicode `char` 码点展开为 `String.ofList`；
     5. 构造子比对启用廉价分量优先启发式，K-like 归约严格比对全部索引 `is_def_eq`。
2. **3 号 (`role-3-inductive`) 收口 `#5`**：
   * 写完 `src/kernel/decl.rs` 顶层校验流水线（遍历声明 + 识别原子 `InductiveBlock` + 对 `bad/tutorial/140_falseFromUnsafe` 和 `141_falseFromPartial` 精确返回 `Rejected(exit 1)`、对 `Lean.trustCompiler` 等返回 `Declined(exit 2)`）；
   * 在 `inductive.rs` 接上 2 号提供的 `InductiveOracle`，完成 **Nested Inductive 展开验证 + Recursor 类型/规则合成与 `expr_strict_alpha_eq` 严格核对**。
3. **4 号 (`role-4-redteam`) 实时扫雷**：
   * 2/3 号一旦连线成功，立刻跑 `python3 scripts/run_arena_bench.py --bin ./target/release/fast-lean-kernel --tests /root/fast-lean-kernel-assets` 全量 238 用例，把每一个剩余失败/误放行拆成精确 MWE 缺陷单回抛对应角色，直到达成 **`98/98 bad` = 0 误放行 + `140/140 good` = 100% 通过（Demo 1.0 达标！）**。

### Step 2（Demo 1.0 达标后立刻进入 M3：Demo 2.0 原地打爆官方 `leck`！）
* 唤醒 **5 号 (`role-5-perf`)**：在 32 核新竞价机上实现 `src/sched/` DAG 依赖就绪多核并发 + 单调会话缓存 + `perf` 火焰图压榨；
* 调度 **1 号 (`role-1-frontend`)**：实现 `src/parse/olean.rs`（`mmap` 直读 `.olean` Compact Region），原地 PK 你们线上的官方 `leck`！

---

## 五、今晚回家一键唤醒指令（直接复制发给我即可！）

```text
我到家了，继续 fast-lean-kernel！
请先读 /root/fast-lean-kernel/docs/HANDOFF_ROADMAP.md，按第四节 Wave-2 作战计划：
1. 先检查 GitHub 上有没有菜逼模型新提的 PR（#6/#7/#8），有的话先审合并；
2. 补齐 Step 0 的 WellKnownNames 与跨模块接口，并发拉起 2 号(#4 whnf/infer/defeq)、3 号(#5 decl.rs + nested/recursor 闭环) 和 4 号(238 用例扫雷)，直冲 Demo 1.0（98/98 bad 0误放行 + 140/140 good 全过）！
```
