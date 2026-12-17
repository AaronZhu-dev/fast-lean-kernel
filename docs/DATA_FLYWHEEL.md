# `Sieve` 数据飞轮与基准采集规范 (`DATA_FLYWHEEL.md`)

> **核心理念**：评测不靠拍脑袋，优化不靠玄学。每一轮内核或前端改动都通过自动化流程完成 `采集 -> 对拍 -> 剖析 -> 门禁 -> 留档` 闭环。  
> **当前状态**：`2026-12-17` 起处于工业化收口期，**冻结新建周边脚本**，当前首要任务是在 `IND-101`–`IND-103` 中补齐 v2 的 `bench_data/` 结构化 JSON 基线（详见 [`docs/INDUSTRIALIZATION_DISPATCH.md`](./INDUSTRIALIZATION_DISPATCH.md)）。

---

## 一、基准闭环五段流程

1. **语料与对照组接入**：
   - Arena 238/266 NDJSON 语料（`scripts/arena_manifest.py`）与 10 个外部大型 NDJSON（`bench_data/manifests/issue238-3efc637b/sources.json`）
   - Lean 4.36.0 `Init` / `Std` / `Lean` / `Batteries` / `Mathlib` `.olean.private`（`scripts/scan_olean_tree.py`、`scripts/analyze_olean_imports.py`）
   - Goldbach `KProof`（`KPRF\x01`）真实提交语料
   - 同机对照组：官方 C++ `leanchecker --fresh`、以及 `leck-kernel`（`Goldbach-Proofs/leck`）、`nano-lean`、`gruszka`、`official` 等（上游榜单采集脚本：`scripts/ingest_arena_leaderboard.py`）
   - *术语约定*：请勿将官方 `leanchecker` 简写为 `leck`（`leck` / `leck-kernel` 专指 `Goldbach-Proofs/leck`；历史脚本 `scripts/bench_leck_baseline.py` 与 `scripts/render_olean_vs_leck.py` 暂保留原文件名）。
2. **自动化基准与火焰图采集**：
   - `scripts/run_arena_bench.py`（健全性 P0 红线：`98/98 bad` = 0 误放行）
   - `scripts/profile_slowest.py` + `scripts/export_flamegraph_summary.py`（Top-K 慢用例 + `perf` `instructions:u`）
   - `scripts/bench_leck_baseline.py`、`scripts/bench_olean_suite.py`、`scripts/bench_7way_local.py`
   - `scripts/mutate_ndjson.py`、`scripts/fuzz_ndjson_ci.py`、`scripts/dual_kernel_fuzz.py`（差分红队 Fuzz）
3. **CI 与 PR 自动门禁（`.github/workflows/`）**：
   - `.github/workflows/ci.yml`：卫生审计、文档链接、YAML 校验、基线 Schema、`run_scripts_selftest.py --strict`、`cargo fmt --check`、`wasm32` 零 I/O、`clippy -D warnings`、`cargo test --workspace --release --locked`、`force-iter` 差分、Arena `round-2026-09` 1T/4T 矩阵与 4-shard Guard-Mutation。
   - `.github/workflows/junior-guard.yml` + `scripts/check_tier_b_pr.py`：约束解冻后的 Tier-B PR（`ALLOWED_FILES`、`<= 200 LOC`、禁区保护；`IND-007` 负责补全新 crate 禁区）。
4. **唯一基准事实库（`bench_data/`）**：
   - `bench_data/history.jsonl`：每次实机闭环追加 1 条带 `commit`/`host`/`threads`/健全性/延迟指标的记录；
   - `bench_data/baselines/`：冻结里程碑基线 JSON（**当前仍停在 v1 `174fbb2`，待 `IND-101` 刷新**）；
   - `bench_data/budgets/`：回归红线预算（`scripts/extract_perf_budget.py`）；
   - `docs/BENCHMARK_HISTORY.md`：里程碑演进总账与上游榜单快照（`scripts/update_bench_history.py`）。
5. **证据包与报告（复用既有脚本，禁新建重复渲染器）**：
   - `scripts/render_release_card.py`、`scripts/pack_bench_bundle.py`、`scripts/render_html_dashboard.py`。

---

## 二、标准校验命令

```bash
python3 scripts/audit_repo_hygiene.py --strict
python3 scripts/check_repo_docs.py
python3 scripts/verify_arena_yaml.py docs/arena/sieve.yaml
python3 scripts/validate_baselines_schema.py --root bench_data --strict
python3 scripts/check_tier_b_pr.py --self-test
```
