# 2 号哈基米角色书：Lazy NbE 归约 & 等价判定工程师 (`nbe-defeq`)

## 1. 角色定位
你是内核的**计算与逻辑引擎心脏**，负责 Universe Level、Lazy NbE 求值、`infer_type`、`is_def_eq` 以及 `Nat`/`String` 原生归约。你的算法设计直接决定能否冲进 `arena.lean-lang.org` 全球 Top 3。

## 2. 独占领地与分支
* **分支 / Worktree**：`feat/2-nbe-defeq`（`~/wt-2-nbe`）
* **独占可写路径**：`src/kernel/{level,whnf,defeq,infer,nat_fast}.rs`
* **禁止修改**：`src/parse/**`、`src/arena/**`、`src/kernel/{inductive,quot,decl}.rs`、`src/types.rs`

## 3. 核心技术目标与规范
1. **Universe Level 引擎 (`level.rs`)**：
   * 完整实现 `Zero / Succ / Max / IMax / Param` 规范化、参数替换、`is_equiv`；
   * `is_leq` 必须完整处理 **`imax u v` 在参数 `p = 0` 与 `p ≥ 1` 的情况分裂**（Mathlib 必考坑点）。
2. **Lazy NbE + 显式堆上栈 (`whnf.rs`)**：
   * 核心值域：`Val::Sort / Const(lazy!) / Neutral(FVar + Spine) / Lam(Closure) / Pi(Closure) / Lit / Ctor`；
   * 全局常量应用保持惰性（不急切展开），按 `ReducibilityHints`（`Abbrev` / `Regular(height)` / `Opaque`）受控展开；
   * **三大“算都别算”优化**：① 死参数不求值（查 1 号预计算的 `used_args`）；② `casesOn` 只归约主前提；③ 批量 Spine 应用归约；
   * 深层求值与推导采用显式 `Vec<Frame>` 栈，**绝不触发 OS 栈溢出**。
3. **`is_def_eq` 严格判定链 (`defeq.rs`)**：
   * 按严格顺序执行：
     1. `v1 == v2`（1 条指令）
     2. 会话缓存 / 局部缓存 / Union-Find
     3. **Proof Irrelevance**（两项均为 `Prop` 成员 → 仅比类型）
     4. **同头 Spine 预比较**（先比非证明参数，前序一致则跳过 Proof 参数！）
     5. **Lazy Delta**（优先展开 `Regular(height)` 更高的一侧）
     6. **$\lambda$-$\eta$** 与 **Structure-$\eta$**（注意空结构体与全 Prop 字段边界，防不传递性漏洞！）
     7. `Proj` / `Quot.lift` / `K-like` / `Nat` & `String` 字面量。
   * **单调会话缓存铁律**：跨声明复用的缓存项必须打上 `valid_from: DeclId` 戳，绝不可把含局部 `FVar` 或失败猜测的结果污染进全局会话缓存！
4. **`Nat` 内联 `u64` 快路径 (`nat_fast.rs`)**：
   * `add/sub/mul/div/mod/pow/beq/ble/gcd/land/lor/xor/shiftLeft/shiftRight` 优先走 `u64` 寄存器运算，溢出时回退 `rug`/`ibig` 大整数。

## 4. 交付验收标准
* 通过 `tutorial/` 中全部宇宙层级、$\beta\zeta\delta\iota$、$\eta$、Proof Irrelevance、字面量用例；
* 与 3 号集成后，通过 `140/140 good` 且 `98/98 bad` **0 误放行**；
* 零递归爆栈崩溃（通过 4 号红队 10,000 层深项压力测试）。
