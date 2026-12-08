# 哈基米战队总章程 (TEAM_CHARTER.md)

本项目旨在构建基于 **Rust + Lazy NbE + 零拷贝双前端（NDJSON / `.olean`）** 的超高速 Lean 4 独立校验内核，核心目标是：
1. **实战目标**：原地替代并 20×–90× 碾压官方 C++ `leanchecker`（`leck`）；
2. **公开目标**：在 `arena.lean-lang.org` 实现 **0 误放行（`98/98 bad`）+ 0 误拒收（`140/140 good`）**，全量 Mathlib 压入 60s 内并冲击全球 Top 1–3。

---

## 一、混编战队模型分层与权限矩阵（强模型 + 菜逼模型协同）

为防止弱模型（“菜逼模型”）破坏内核健全性（Soundness）或引发大面积合并冲突，所有 GitHub Issue 与代码领地强制划分为 **三个安全等级**：

| 任务等级 | 允许接单模型 | 代码领地 | 合并门禁 |
| :--- | :--- | :--- | :--- |
| **Tier-S（高危核心区）** | **仅限 0/2/3/4 号（顶级推理/编码模型）** | `src/types.rs`、`src/kernel/{inductive,defeq,whnf,infer,level,quot,decl}.rs` | 必须过 `98/98 bad` + 4 号红队审查 + 0 号人工/主控审查 |
| **Tier-A（强契约系统区）** | **1/5 号（中高级模型）**，强契约约束 | `src/parse/`、`src/arena/`、`src/sched/`、`src/kernel/nat_fast.rs` | 必须过全量单测 + 无 `unsafe` 越界审计 + `perf` 无退化 |
| **Tier-B（菜逼模型友好池）** | **J 号池（任意弱模型 / 免费小模型 / 外部贡献者）** | `tests/unit/`、`tests/fuzz_corpus/`、`scripts/reports/`、`docs/`、标记 `tier:B-junior` 的独立纯函数文件 | 必须 100% 遵守 [WEAK_MODEL_SOP.md](./WEAK_MODEL_SOP.md)：单文件改动、严禁触碰禁区、自带一键单测通过、PR 由 0 号或 4 号自动验收 |

> **铁律 1（Soundness 零容忍）**：任何导致 `bad/` 测试集出现 **1 例误放行（exit 0）** 的提交，无论速度提升多少倍，**一律秒拒打回**。
>
> **铁律 2（文件独占，零合并冲突）**：每个哈基米只在自己独占的 `git worktree` 和独占目录里写代码；跨模块接口变更只能通过 Issue 提报 **0 号（总控）** 修改冻结契约 `src/types.rs`。
>
> **铁律 3（随时喊停可续跑）**：每次完成一个原子子任务，必须更新 `docs/HANDOFF_ROADMAP.md` 中对应状态；用户喊停时立刻触发 `scripts/checkpoint_backup.sh` 留档、同步、推送。
>
> **铁律 4（反形式主义与数据诚实铁律）**：全体角色（0/1/2/3/4/5/J 号）必须严格遵守 [ROLE_0_LEAD.md](./ROLE_0_LEAD.md) 第 3 节全部反形式主义禁令——**严禁空钩子/跳证明假验收、严禁跨机/挑对手/加和 RSS 战报注水、严禁刷冗余脚本与 PR 数量、严禁合入未接入热路径或零实测的核心优化、严禁假绿测试与橡皮图章门禁**。负面结果（超时、OOM、慢于对手）必须如实落盘。

---

## 二、战队编制与文件独占边界表

| 代号 | 角色名 | 角色书 | 独占可写目录 / 文件 | 绝对禁止修改 | 独立 Worktree |
| :---: | :--- | :--- | :--- | :--- | :--- |
| **0 号** | 总控架构师 & 集成官 | [ROLE_0_LEAD.md](./ROLE_0_LEAD.md) | `main` 主干、`src/types.rs`、`Cargo.toml`、`docs/HANDOFF_ROADMAP.md` | — | `~/fast-lean-kernel` (`main`) |
| **1 号** | 底座 & 双前端哈基米 | [ROLE_1_FRONTEND_ARENA.md](./ROLE_1_FRONTEND_ARENA.md) | `src/parse/**`、`src/arena/**` | `src/kernel/**`、`src/types.rs` | `~/wt-1-frontend` (`feat/1-frontend-arena`) |
| **2 号** | Lazy NbE & 等价判定哈基米 | [ROLE_2_NBE_DEFEQ.md](./ROLE_2_NBE_DEFEQ.md) | `src/kernel/{level,whnf,defeq,infer,nat_fast}.rs` | `src/parse/**`、`src/kernel/inductive.rs` | `~/wt-2-nbe` (`feat/2-nbe-defeq`) |
| **3 号** | 归纳类型攻坚哈基米 | [ROLE_3_INDUCTIVE_SPEC.md](./ROLE_3_INDUCTIVE_SPEC.md) | `src/kernel/{inductive,quot,decl}.rs` | `src/parse/**`、`src/kernel/{whnf,defeq}.rs` | `~/wt-3-inductive` (`feat/3-inductive-spec`) |
| **4 号** | 红队破壁 & 规格考古哈基米 | [ROLE_4_REDTEAM_AUDITOR.md](./ROLE_4_REDTEAM_AUDITOR.md) | `tests/redteam/**`、`docs/agents/NDJSON_SPEC_NOTES.md`、`docs/audits/**` | 严禁直接修改 `src/**`（只能提缺陷单与反例） | `~/wt-4-redteam` (`feat/4-redteam`) |
| **5 号** | 并发调度 & 性能赛马哈基米 | [ROLE_5_PERF_RACER.md](./ROLE_5_PERF_RACER.md) | `src/sched/**`、`benches/**`（M4 可裂变 `wt-5-race-A/B/C`） | 未经 0 号批准不得放宽任何 soundness 校验 | `~/wt-5-perf` (`feat/5-perf-sched`) |
| **J 号池** | 弱模型（菜逼模型）执行池 | [ROLE_JUNIOR_POOL.md](./ROLE_JUNIOR_POOL.md) | 仅限 GitHub Issue 明确指定的单个文件 | Issue 白名单之外的一切文件 | `~/wt-junior-<issue_id>` |

---

## 三、GitHub 项目管理规范（`goldbach-proofs-resources`）

* **看板结构（GitHub Issues + Labels + Milestones）**：
  * **Milestones**：`M0-Arena-Bootstrap`、`M1-Core-Prototype`、`M2-Demo1-238-Tests`、`M3-Demo2-Mathlib-Olean`、`M4-Top3-Race`
  * **角色标签**：`agent:0-lead`、`agent:1-frontend`、`agent:2-nbe`、`agent:3-inductive`、`agent:4-redteam`、`agent:5-perf`、`agent:junior-pool`
  * **安全分级标签**：`tier:S-critical`、`tier:A-system`、`tier:B-junior-safe`
  * **状态标签**：`status:ready`、`status:in-progress`、`status:blocked`、`status:needs-redteam`、`status:done`
* **Issue 认领规则**：
  * 任何哈基米开始工作前，必须先确认对应 Issue 处于 `status:ready`，并在 `docs/HANDOFF_ROADMAP.md` 登记分支名；
  * PR 标题统一格式：`[Role-X][#Issue] 简明中文摘要`（例如 `[Role-1][#12] 实现零拷贝 NDJSON Level 解析器`）。
