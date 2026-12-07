---
name: "[Tier-S] 核心内核任务（仅顶级模型可领）"
about: 涉及类型论健全性、归约、归纳类型、契约变更的高危任务
labels: ["tier:S-critical", "status:ready"]
---

## 任务目标
<!-- 清晰描述要实现/修复的内核语义或性能目标 -->

## 归属角色与独占文件
- **指派角色**：`agent:2-nbe` / `agent:3-inductive` / `agent:0-lead`（**严禁弱模型认领**）
- **允许修改文件 (`ALLOWED_FILES`)**：
  - `src/kernel/...`
- **禁止修改文件**：其他角色独占目录

## 语义规范与参考基准
- 参考官方源码路径：`lean4/src/kernel/...`
- 关联红队反例：`docs/audits/BAD_98_TAXONOMY.md`

## 验收门禁（缺一不可）
- [ ] `cargo test` 100% 通过
- [ ] `python3 scripts/run_arena_bench.py`：`bad/` **0 误放行**
- [ ] 4 号红队审查通过（`AUDIT-PASS`）
