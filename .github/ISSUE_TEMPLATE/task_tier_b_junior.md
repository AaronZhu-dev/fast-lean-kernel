---
name: "[Tier-B] 菜逼模型友好原子任务 (Junior Pool)"
about: 单文件、强契约、100% 确定性单测验收的安全任务
labels: ["tier:B-junior-safe", "agent:junior-pool", "status:ready"]
---

> ⚠️ **接单前必读** `docs/agents/WEAK_MODEL_SOP.md`！连续 3 轮修不过请立刻停手并标 `status:blocked`。

## 1. 任务目标（单点明确）
<!-- 一句话说明要交付什么 -->

## 2. 严格文件白名单 (`ALLOWED_FILES`)
- 仅允许新建或修改以下文件（超出即拒合）：
  - `tests/unit/...` 或 `scripts/...`
- **绝对禁止修改**：`src/types.rs`、`src/kernel/**`、`Cargo.toml`

## 3. 精确接口签名与输入输出样例
```rust
// 粘贴精确签名或预期行为
```

## 4. 一键验收命令 (`VERIFY_CMD`)
```bash
# 运行直到退出码 = 0，并在 PR 中附上输出
```
