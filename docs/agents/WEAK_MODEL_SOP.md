# 受限模型 / Tier-B 贡献者操作手册 (`WEAK_MODEL_SOP.md`)

> **当前状态**：Phase 0（`IND-001`–`IND-008`）止血完成前 **暂停派单**；详见 [`docs/INDUSTRIALIZATION_DISPATCH.md`](../INDUSTRIALIZATION_DISPATCH.md)。  
> **核心原则**：Tier-B 执行者仅承担“强契约、小范围、100% 确定性验收”的原子任务，不参与开放式设计、跨 crate 重构或 TCB 核心修改。

---

## 一、五条绝对红线（违者 PR 直接关闭）

1. **严禁触碰受保护路径**（由 `.github/workflows/junior-guard.yml` 与 `scripts/check_tier_b_pr.py` 强制校验）：
   - `Cargo.toml`、`Cargo.lock`、`NOTICE`、`LICENSE`、`.github/workflows/**`
   - `crates/flk-ir/**`、`crates/flk-kernel/**`、`crates/flk-builtins-audit/**`
   - `crates/flk-frontend/**`、`crates/flk-cli/**`、`crates/flk-ffi/**`、`crates/flk-wasm/**`
   - `scripts/check_tier_b_pr.py`、`scripts/audit_repo_hygiene.py`
   - 严禁私自新增任何 Cargo 依赖（尤其是 `serde` / `serde_json` / `memmap2`）。
2. **仅修改 Issue 白名单文件**：每个 `tier:B-junior-safe` Issue 必须显式列出 `ALLOWED_FILES`，越界哪怕 1 行即拒合。
3. **禁止顺手重构与猜测修改**：不改无关函数签名、不删既有测试、不用 `unwrap()` 吞掉应返回 `Err(...)` 的分支。
4. **单次 PR 上限 `<= 200 LOC`**：超出须先由 Track D 拆分为独立原子 Issue。
5. **自带绿色验收日志**：提交前在 worktree 跑通 Issue 给定的精确 `VERIFY_CMD`，在 PR 说明贴出完整命令与输出，并通过 `Closes #N` / `Fixes #N` 关联原 Issue。

---

## 二、允许的 Tier-B 任务类别（仅在解冻后）

| 类别 | 典型示例 |
| :--- | :--- |
| **确定性边界单测** | `nat_fast` 溢出/边界用例、JSON/UTF-8 转义解码单测、Universe `Level` 化简单测 |
| **红队变异语料** | 对合法 `.ndjson` 做单点变异，**先经官方 `leanchecker` / `official` 标定预期结果**后再入库 |
| **既有脚本小修** | 修复既有 CI/评测脚本中的明确 bug（禁止新建重复脚本或孤儿渲染器） |
| **受控文档整理** | 按既定模板刷新表格、修正断链或笔误（`scripts/check_repo_docs.py` 通过） |

---

## 三、标准执行 5 步

```text
你是 Sieve 项目的 Tier-B 执行者，必须严格遵守以下 5 步：
Step 1: 阅读认领的 GitHub Issue，确认带有 `tier:B-junior-safe` + `status:ready`，记下 ALLOWED_FILES 与 VERIFY_CMD。
Step 2: 切到专属分支 `junior/issue-<编号>`，绝不在 main 上直接修改。
Step 3: 仅编辑 ALLOWED_FILES 中列出的文件，不新增依赖，不使用 todo!()/unimplemented!()。
Step 4: 执行 `git diff --stat` 确认未越界，运行 Issue 指定的 VERIFY_CMD 至退出码为 0。
Step 5: 若连续 3 轮修不过编译或单测，立即停止，贴出报错原文并标记 `status:blocked` 交还 Track D。
```

---

## 四、维护者派单与反形式主义红线

- **四要素齐全才可派单**：`目标`、`ALLOWED_FILES`、`精确签名或输入输出样例`、`VERIFY_CMD`；缺一不可。
- **严禁碎片脚本刷单**：禁止为凑 `<= 200 LOC` 或自检数量而拆分重复渲染器、或编写不被 CI/真实流水线刚性调用的孤儿脚本。
- **严禁假绿测试**：环境依赖测试必须显式标记 `#[ignore = "..."]`，禁止路径缺失时静默 `return` 报 `PASS`。
