# Sieve 工程协作章程 (`TEAM_CHARTER.md`)

> **项目名**：`Sieve`（原 `fast-lean-kernel`，仓库 `https://github.com/goldbach-proofs-resources/sieve`）  
> **当前阶段**：**v2 工业化收口期**（取代早期原型冲刺期；当前具体任务与优先级以 [`docs/INDUSTRIALIZATION_DISPATCH.md`](../INDUSTRIALIZATION_DISPATCH.md) 为准）。

本项目构建基于 **Rust** 的 Lean 4 独立校验内核（7-Crate 工作区），核心内核 `crates/flk-kernel` 派生并演进自 [`Goldbach-Proofs/leck`](https://github.com/Goldbach-Proofs/leck)（Apache-2.0，详见根级 `NOTICE`）。

### 双轨目标
1. **生产验证主战场（Goldbach / AI4S）**：不依赖 Lean 进程的纯安全 Rust `.olean`/`.olean.private`/`.olean.server` 校验闭环、默认小栈 / WASM32 兼容、`--lazy-proofs` 两阶段证明剥离、`KPRF\x01`（`.kproof`）常驻守护、Linux 沙箱隔离、确定性 `ReceiptV1` 与 `flk-builtins-audit`。
2. **公开 Arena 回归（`arena.lean-lang.org` / `checkers/sieve.yaml`）**：保持 `0` 误放行（`98/98 bad`）与 `0` 误拒收，基于真实同机 `instructions:u` 与 Peak RSS 证据稳步演进。

> **术语消歧（强制）**：本文档与所有 PR 中，官方 C++ 校验器统一写为 **`leanchecker`**；**严禁**再将其简写为 `leck`（`leck` / `leck-kernel` 专指 `Goldbach-Proofs/leck` 的独立 Rust 内核）。

---

## 一、安全分级与权限矩阵

所有 GitHub Issue 与代码领地划分为 **三个安全等级**：

| 任务等级 | 允许承接者 | 代码领地（v2 7-Crate） | 合并门禁 |
| :--- | :--- | :--- | :--- |
| **Tier-S（核心可信区）** | **高可靠推理模型 / 核心维护者** | `Cargo.toml`、`Cargo.lock`、`NOTICE`、`LICENSE`、`.github/workflows/**`、`crates/flk-ir/**`、`crates/flk-kernel/**`、`crates/flk-builtins-audit/**` | 最小负向回归测试 + `force-iter` + Guard-Mutation + Arena 语料回归 + 主维护者逐行审查 |
| **Tier-A（系统边界区）** | **中高级工程模型 / 维护者** | `crates/flk-frontend/**`、`crates/flk-cli/**`、`crates/flk-ffi/**`、`crates/flk-wasm/**`、核心门禁/基准 `scripts/**` | 全量单测 + 卫生/unsafe 审计 + 沙箱/边界测试 + 无性能/RSS 退化 |
| **Tier-B（受限贡献池）** | **受限模型 / 外部贡献者（Junior Pool）** | `tests/**`（非红队核心基建）、`docs/**`、经主维护者显式列明 `ALLOWED_FILES` 的独立单测或文档单 | 严格遵守 [`WEAK_MODEL_SOP.md`](./WEAK_MODEL_SOP.md)（`<= 200 LOC`、零越界、禁止触碰 Tier-S/A）。**Phase 0 期间暂停接单** |

---

## 二、五条不可逾越的工程铁律

1. **Soundness 零容忍**：任何导致 `bad/` 出现 **1 例误放行**，或在对抗性 `StrictArena` 输入下可绕过校验的提交，无论提速多少倍，一律拒合或立即回滚。
2. **文件独占与串行内核集成**：每位执行者在独立 `git worktree` 与独立分支工作；`crates/flk-kernel/src/{lib,compute,equality,infer}.rs` 等核心文件同一时刻只允许 **1 张**活跃 PR，严禁多手并发叠加未实测补丁。
3. **小步原子 PR**：一单只解决一个明确问题；禁止将功能修复、格式刷新、文档重写与投机优化打包进同一提交。
4. **反形式主义与数据诚实**：严格遵守 [`ROLE_0_LEAD.md`](./ROLE_0_LEAD.md) 第 3 节——**严禁**跳过证明的假验收、**严禁**跨机/跨格式/跨线程混比（如拿 `.olean` 16T 墙钟直比 Arena NDJSON 4T 虚拟时间）、**严禁**隐藏领先对手或负向结果（超时/OOM/误拒/回退）、**严禁**刷冗余脚本与 PR 数、**严禁**“合入未接线”或零实测宣称提速。
5. **归属与文档同步**：严禁删除或弱化根级 `NOTICE` 对 `Goldbach-Proofs/leck` 的归属说明；架构、策略、CLI 契约或基准变化必须在同一 PR 同步更新 [`docs/HANDOFF_ROADMAP.md`](../HANDOFF_ROADMAP.md) 与对应文档。

---

## 三、四条工业化赛道（与历史角色书映射）

| 赛道 | 职责 | 独占范围 | 对应历史角色书 |
| :--- | :--- | :--- | :--- |
| **Track A · Core** | 内核健全性、栈安全、`V2Session`、完备性与 TCB 收敛 | `crates/flk-kernel/**`、`crates/flk-ir/**`、`tests/guard_mutation/guards.toml` | [`ROLE_2_NBE_DEFEQ.md`](./ROLE_2_NBE_DEFEQ.md) / [`ROLE_3_INDUCTIVE_SPEC.md`](./ROLE_3_INDUCTIVE_SPEC.md) |
| **Track B · Security & Surface** | Linux 沙箱、`.flksnap`、`ReceiptV1`、前端、CLI、FFI/WASM | `crates/flk-frontend/**`、`crates/flk-cli/**`、`crates/flk-ffi/**`、`crates/flk-wasm/**` | [`ROLE_1_FRONTEND_ARENA.md`](./ROLE_1_FRONTEND_ARENA.md) |
| **Track C · Perf & TCB** | 同机基准、Arena 10 大库、`compute.rs` 收益审计、`flk-builtins-audit` | `bench_data/**`、`crates/flk-builtins-audit/**`、`docs/BENCHMARK_HISTORY.md` | [`ROLE_5_PERF_RACER.md`](./ROLE_5_PERF_RACER.md) |
| **Track D · Maintainer & QA** | 主干集成、红队审查、CI、合规 `NOTICE`、SSOT 文档与发布 | `.github/workflows/**`、`Cargo.toml`、`NOTICE`、`README.md`、`docs/**`、门禁 `scripts/**` | [`ROLE_0_LEAD.md`](./ROLE_0_LEAD.md) / [`ROLE_4_REDTEAM_AUDITOR.md`](./ROLE_4_REDTEAM_AUDITOR.md) |

> Junior Pool（[`ROLE_JUNIOR_POOL.md`](./ROLE_JUNIOR_POOL.md)）在 Phase 0 止血完成且 `scripts/check_tier_b_pr.py` 禁区补全前处于**暂停状态**。

---

## 四、GitHub 协作规范（`goldbach-proofs-resources/sieve`）

- **任务编号**：工业化收口期任务统一以 `IND-0xx`（Phase 0）/ `IND-1xx`（Phase 1）/ `IND-2xx`（Phase 2）/ `IND-3xx`（Phase 3）登记于 [`docs/INDUSTRIALIZATION_DISPATCH.md`](../INDUSTRIALIZATION_DISPATCH.md)，并在创建 GitHub Issue 时绑定对应编号。
- **PR 标题格式**：`[Track-X][IND-NNN] 简明中文或英文摘要`（例如 `[Track-A][IND-001] 禁用 compute.rs 存在漏洞的 dite/List 快捷路径`）。
- **分支命名**：`<type>/<english-kebab-description>`（例如 `fix/ind-001-disable-compute-shortcuts`、`docs/industrialization-plan`）。
- **标签约定**：
  - 安全分级：`tier:S-critical`、`tier:A-system`、`tier:B-junior-safe`
  - 状态：`status:ready`、`status:in-progress`、`status:blocked`、`status:needs-redteam`、`status:done`
