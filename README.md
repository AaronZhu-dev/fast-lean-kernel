# `fast-lean-kernel`

> **Rust 极速并行 Lean 4 独立校验内核**（Lazy NbE + 零拷贝双前端 NDJSON / `.olean` + 单调会话缓存）
>
> 目标：原地 20×–90× 碾压官方 C++ `leanchecker`（`leck`），并冲击 [`arena.lean-lang.org`](https://arena.lean-lang.org/) 全球 Top 1–3。

## 快速导航（任何新加入的哈基米/模型必读）
* **续跑 / 唤醒总账本**：[`docs/HANDOFF_ROADMAP.md`](./docs/HANDOFF_ROADMAP.md)
* **战队总章程与文件独占表**：[`docs/agents/TEAM_CHARTER.md`](./docs/agents/TEAM_CHARTER.md)
* **菜逼模型（弱模型）防翻车 SOP**：[`docs/agents/WEAK_MODEL_SOP.md`](./docs/agents/WEAK_MODEL_SOP.md)
* **当前批次任务书（M0+M1）**：[`docs/agents/TASK_M0_M1_PLAN.md`](./docs/agents/TASK_M0_M1_PLAN.md)
* **各角色书**：
  * [0 号 总控](./docs/agents/ROLE_0_LEAD.md) | [1 号 底座与双前端](./docs/agents/ROLE_1_FRONTEND_ARENA.md) | [2 号 Lazy NbE & DefEq](./docs/agents/ROLE_2_NBE_DEFEQ.md)
  * [3 号 归纳类型攻坚](./docs/agents/ROLE_3_INDUCTIVE_SPEC.md) | [4 号 红队与考古](./docs/agents/ROLE_4_REDTEAM_AUDITOR.md) | [5 号 并发与赛马](./docs/agents/ROLE_5_PERF_RACER.md) | [J 号 弱模型池](./docs/agents/ROLE_JUNIOR_POOL.md)

## 一键编译与记分板评测
```bash
cargo build --release
python3 scripts/run_arena_bench.py --bin ./target/release/fast-lean-kernel --tests ~/arena-assets
```

大型 `.olean` 闭包可用逐波核验降低峰值内存：每波先完整核验证明，再释放证明专用表达式，后续只检查新增声明。公理审计保留紧凑的证明引用关系，支持 `--allowed-axioms` 和 `--check-axioms-of`。

```bash
LEAN_PATH=/path/to/lib/lean ./target/release/fast-lean-kernel --olean Init --stream-olean 8 -j 4 --stats --json
```

`8` 是每波输入文件的目标预算（MiB），不是进程内存上限；单个模块可以超过该预算，签名和可展开定义仍常驻。JSON 额外报告证明波数、释放的表达式数和保留节点数。此模式适用于独立 `.olean` 验证，暂不与 `--kproof` 或 `--serve-kproof` 组合。

## 随时喊停一键留档与备份
```bash
bash scripts/checkpoint_backup.sh "checkpoint reason"
```
