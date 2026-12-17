# 归纳类型、商类型与声明校验指南 (`ROLE_3_INDUCTIVE_SPEC.md` · 对应 Track A)

> **赛道归属**：工业化收口期与 `ROLE_2` 合并为 **Track A · Core**，当前任务清单见 [`docs/INDUSTRIALIZATION_DISPATCH.md`](../INDUSTRIALIZATION_DISPATCH.md)（`IND-205` 等）。

## 1. 职责边界
负责 `Sieve` v2 中的归纳类型（含互递归与嵌套归纳）、递归器重建、`.proj` 安全、`Quot` 校验与声明/源码降级编排。

- **可写路径**：`crates/flk-kernel/src/{inductive,quot,decl,source}.rs`、对应 `tests/unit_quot_inductive.rs` / `tests/redteam_soundness_m4.rs`、`tests/guard_mutation/guards.toml`
- **禁止修改**：`crates/flk-frontend/**`、`crates/flk-cli/**`、`scripts/**`

## 2. 核心工程约束（宁严勿松）
1. **保持 `inductive.rs`（913 行）与 `quot.rs`（149 行）的精简**：直接在 `Val` 域复用既有原语，不引入冗余抽象或重复 helper。
2. **归纳类型必守不变量**：
   - 严格正性与 `whnf` 前的 `mark_nested` 语法标记（拦截 `NESTED_BY_REDUCTION`）；
   - 互递归/嵌套归纳 `all` 列表、统一参数、结果宇宙与构造子字段宇宙约束（非 `Prop` 须 `<= ind_level`）；
   - `is_rec`、`is_reflexive`（须在 `whnf`/`telescope` 后判定）、`is_k` 与大消除资格；
   - 递归器类型与 iota 规则 RHS 的精确 `same_syntax` 校验；
   - `outParam` / `optParam` 等注解剥离必须经 `eq(ty, inner)` 验证。
3. **声明与源码降级（`source.rs` / `decl.rs`）**：
   - 拒绝重复常量名、重复宇宙参数、孤立 `Ind`/`Ctor`/`Rec` 与越界/截断 `NameId`；
   - `loose_bvar_range == u16::MAX` 时必须回退到精确检查 `expr_has_loose_bvar_exact`；
   - `OleanLibrary` 模式下 `unsafe` 与编译器偏定义必须与安全声明严格隔离；`StrictArena` 下 `Lean.trustCompiler` / `ofReduceBool` / `ofReduceNat` 严格返回 `Declined`（exit 2）。
