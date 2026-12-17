# 统一值域求值与等价判定指南 (`ROLE_2_NBE_DEFEQ.md` · 对应 Track A)

> **赛道归属**：工业化收口期与 `ROLE_3` 合并为 **Track A · Core**，当前任务清单见 [`docs/INDUSTRIALIZATION_DISPATCH.md`](../INDUSTRIALIZATION_DISPATCH.md)（`IND-001`–`IND-004`、`IND-006`、`IND-204`–`IND-206`）。

## 1. 职责边界
负责 `Sieve` v2 统一值域 `Val` 内核中的宇宙层级、求值/归约、类型推导、定义等价判定、原生 `Nat` 与 `compute.rs` 引擎，以及 `V2Session` / `V2Transaction`。

- **可写路径**：`crates/flk-kernel/src/{lib,level,reduce,infer,equality,nat,compute,capture,index,locals,readback}.rs`、`crates/flk-ir/**`、对应 `tests/**`、`tests/guard_mutation/guards.toml`
- **串行约束**：`lib.rs`、`compute.rs`、`equality.rs`、`infer.rs` 同一时刻只允许 **1 张**活跃 PR，严禁并发叠改。
- **禁止修改**：`crates/flk-frontend/**`、`crates/flk-cli/**`、`scripts/**`

## 2. 核心工程约束
1. **TCB 最小化优先于投机特判**：`crates/flk-kernel` 源自 `Goldbach-Proofs/leck`（Apache-2.0，见 `NOTICE`）。严禁在未经严格语义证明和同机 A/B 实测的前提下向 `compute.rs` 新增依赖名字/形状猜测的快捷路径。
2. **默认栈安全不可依赖 `force-iter` 掩盖**：`--features force-iter`（`NATIVE_DEPTH_LIMIT = 0`）会跳过原生递归入口路径；所有递归/迭代混合路径（包括 `Val::Let` 剥离与 `level.rs`）必须在**默认特性 + 1 MiB 线程栈**下通过深嵌套回归测试。
3. **缓存与事务隔离**：
   - `Memo::ty` 的 `ABS` 位必须严格区分 `known_type` 与已校验 `infer`；
   - `TransparencyMode` 切换与 `V2Session` 回滚必须清空/恢复关联缓存（含 `ComputeScratch`、`SharedNaturals`），严禁在失败未回滚时清除 `failed` 标记；
   - `in_speculate` 状态不得与用户 `step_budget` 复用同一字段。
4. **健全性与完备性清晰区分**：`compute.rs` 中凡直接替换结果或放行 K-归约的逻辑必须遵守 `OPEN_LEVELS` 与类型约束；资源超限（如大 `Nat` 位数、深度、预算）返回 `Declined`（exit 2），不得误报 `Rejected`（exit 1）。
