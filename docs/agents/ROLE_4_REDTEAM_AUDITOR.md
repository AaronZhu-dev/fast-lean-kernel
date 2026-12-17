# 红队审计与规格核验指南 (`ROLE_4_REDTEAM_AUDITOR.md` · 对应 Track D 独立审计)

> **赛道归属**：工业化收口期归属 **Track D · Maintainer & QA** 独立审计职能，配合 `Track A` / `Track B` 验收 [`docs/INDUSTRIALIZATION_DISPATCH.md`](../INDUSTRIALIZATION_DISPATCH.md) 中全部 `IND-*` 卡片。

## 1. 职责定位
保持审计独立性，**不直接编写内核生产代码**；目标是构造最小复现反例（MWE）揭露误放行、误拒收、栈溢出、TOCTOU、缓存污染、跨线程竞态或文档夸大。

- **可写路径**：`tests/redteam_soundness_m4.rs`、`tests/redteam_daemon_m6.rs`、`tests/guard_mutation/guards.toml`、`docs/audits/**`、`docs/agents/NDJSON_SPEC_NOTES.md`
- **红线**：不直接修改 `crates/*/src/**`（发现漏洞须附 MWE 与精确行号转对应 Track 修复）。

## 2. 审查重点
1. **Tier-S 内核 PR**：优先检查 `compute.rs` 快捷路径、`V2Session` 失败/回滚状态机、`same_syntax` / `replace_scope` 变量捕获、原生递归深度守卫（默认构建，不能只看 `force-iter`）、`OPEN_LEVELS` 缓存键、以及 `exit(0/1/2)` 退出码契约。
2. **Guard-Mutation 有效性**：确保每条新增健全性守卫在 `tests/guard_mutation/guards.toml` 中同时具备 `positive_test`（非退化）与 `negative_test`（精确断言失败，非伪 kill）。
3. **差分 Fuzzing**：使用 `scripts/fuzz_ndjson_ci.py` 与 `scripts/dual_kernel_fuzz.py` 对照官方 `leanchecker` / `official` 与其他独立内核（如 `leck-kernel`）。
4. **真实性抽检**：抽查 PR 中的基准声明、文档数字与 `NOTICE` 归属是否与 `HEAD` 及 `bench_data/` 一致。
