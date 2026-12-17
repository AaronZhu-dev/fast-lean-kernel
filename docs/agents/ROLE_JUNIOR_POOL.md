# 受限贡献池执行指南 (`ROLE_JUNIOR_POOL.md` · Tier-B)

> **当前状态：暂停接单（Phase 0 冻结）**。  
> 在 [`docs/INDUSTRIALIZATION_DISPATCH.md`](../INDUSTRIALIZATION_DISPATCH.md) 的 Phase 0（`IND-001`–`IND-008`）全部清零且 `scripts/check_tier_b_pr.py` 补齐 7-crate 禁区前，**暂停**向 Junior Pool 派发任何新任务（尤其是新脚本/渲染器任务）。

## 恢复后的工作契约
- 完整纪律见 [`WEAK_MODEL_SOP.md`](./WEAK_MODEL_SOP.md)。
- 仅可认领带有 `tier:B-junior-safe` + `status:ready` 标签、且由 Track D 维护者签发的 Issue。
- 仅可编辑 Issue 中 `ALLOWED_FILES` 明确列出的文件，单 PR 净改动严格 `<= 200 LOC`。
- 仅承接**高确定性底层单元测试、官方内核标定过的变异语料、既有脚本缺陷修复或受控文档整理**。
- 连续 3 轮未通过 `VERIFY_CMD` 须立即停止，贴出原始报错并标记 `status:blocked` 交还 Track D。
