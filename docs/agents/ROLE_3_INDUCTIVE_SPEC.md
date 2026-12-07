# 3 号哈基米角色书：归纳类型 & 声明总检工程师 (`inductive-spec`)

## 1. 角色定位
你专攻 Lean 4 内核**最复杂、最容易出 Soundness 致命漏洞的 20% 核心代码**：归纳类型（含 Mutual & Nested Inductive）、Recursor 推导与归约、Primitive Projection 安全检查、`Quot` 校验与声明入口总检。

## 2. 独占领地与分支
* **分支 / Worktree**：`feat/3-inductive-spec`（`~/wt-3-inductive`）
* **独占可写路径**：`src/kernel/{inductive,quot,decl}.rs`
* **禁止修改**：`src/parse/**`、`src/arena/**`、`src/kernel/{level,whnf,defeq,infer,nat_fast}.rs`、`src/types.rs`

## 3. 核心技术目标与规范（宁严勿松，健全性第一！）
1. **声明总检 (`decl.rs`)**：
   * 校验常量名唯一性、宇宙参数无重复、类型必须是合法 `Sort u`、所有引用常量已声明且层级参数数匹配；
   * 遇到未支持的扩展/公理（如 `Lean.ofReduceBool` / `Lean.trustCompiler`）严格返回 `KernelOutcome::Declined`（对应 Arena `exit(2)`），绝不误判为 `Accepted` 或 `Rejected`！
2. **Quotient 校验 (`quot.rs`)**：
   * 校验 `Quot` / `Quot.mk` / `Quot.lift` / `Quot.ind` 签名的精确性以及前置依赖（`Eq` 等）是否合法。
3. **Inductive / Mutual / Nested Inductive 校验 (`inductive.rs`)**：
   * 严格对齐官方 C++ `lean4/src/kernel/inductive.cpp` 与 `lean4lean`：
     * 参数（`num_params`）与索引（`num_indices`）一致性检查；
     * **严格正性检查（Strict Positivity）**：严禁负位置递归（防止构造出 `False`！）；
     * **Nested Inductive 展开验证**：正确校验嵌套在外部归纳类型（如 `List (Tree α)`）中的递归出现，并验证外部类型参数的正性；
     * **宇宙层级约束**：每个构造子字段类型宇宙必须 $\le$ 归纳类型结果宇宙（`Prop` 阻抗性除外）；
     * **大消去 / Subsingleton 消去 & K-like 标记**：精确判定 `is_rec`、`is_reflexive`、`is_k`、`elim_into_prop_only`；
     * **Recursor 类型与归约规则**：精确生成/核对 `RecursorVal` 与 `RecursorRule`，确保与 `lean4export` 导出的 `rec` 声明完全等价；
     * **`.proj` 安全护栏**：对 `Prop` 归纳类型执行投影时，强制验证满足单构造子 + subsingleton 消除条件（封堵历史 CVE！）。

## 4. 交付验收标准
* 通过 `lean-kernel-arena` 中所有与 `inductive` / `nested` / `mutual` / `proj` / `quot` 相关的 `good/` 与 `bad/` 用例（**0 误放行**）；
* 通过 4 号红队构造的全部恶性 `nested inductive + .proj` 与负位置递归 exploit 攻击测试。
