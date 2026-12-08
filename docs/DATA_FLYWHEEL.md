# `fast-lean-kernel` 基建打通与数据飞轮规范 (DATA_FLYWHEEL.md)

> **核心理念**：评测不靠拍脑袋，优化不靠玄学。每一轮内核或前端改动都通过**自动化飞轮**完成 `采集 -> 对拍 -> 剖析 -> 门禁 -> 留档 -> 派单` 闭环，让强模型（独立哈基米）与弱模型（菜逼池）零冲突高吞吐协作。

---

## 一、数据飞轮六段闭环

1. **语料与对照组接入**：
   - Arena 238/266 NDJSON 语料（`scripts/arena_manifest.py`）
   - Lean 4.36.0 `Init` / `Std` / `Lean` & Mathlib `.olean.private`（`scripts/scan_olean_tree.py`、`scripts/analyze_olean_imports.py`，规划新增 olean_manifest 语料清单脚本）
   - Goldbach `KProof` (`KPRF\x01`) 真实提交语料
   - 同机对照组（官方 `leanchecker --fresh`、`con-ron`、`con-leche`、`lean4lean`、`nanoda_bin`）与全球 Arena 榜单（规划新增 ingest_arena_leaderboard 上游采集器）
2. **自动化基准与火焰图采集**：
   - `scripts/run_arena_bench.py`（健全性 P0 红线：`98/98 bad` = 0 误放行）
   - `scripts/profile_slowest.py` + `scripts/export_flamegraph_summary.py`（Top-K 慢用例 + `perf` 热点归因）
   - `scripts/bench_leck_baseline.py` + 规划新增 bench_olean_suite (`#120`) 与 bench_7way_local 多内核对拍驱动
   - 规划新增 mutate_ndjson 确定性红队变异差分 Fuzz 工具
3. **CI 与 PR 自动门禁（`.github/workflows/`）**：
   - `.github/workflows/ci.yml`：自动执行 `scripts/audit_repo_hygiene.py`、`scripts/check_repo_docs.py`、全量脚本自检、`cargo clippy`、`cargo test --release` 与二进制冒烟；
   - `.github/workflows/junior-guard.yml` + `scripts/check_tier_b_pr.py`：自动拦截弱模型 PR 越界修改 `ALLOWED_FILES`、超过 200 行、触碰 Tier-S 禁区或引入 `serde`。
4. **唯一基准事实库（`bench_data/`）**：
   - `bench_data/history.jsonl`：每次实机闭环追加 1 条带 `commit`/`host`/`threads`/健全性/延迟指标的记录；
   - `bench_data/baselines/`：冻结里程碑基线 JSON；
   - `bench_data/budgets/`：由 `scripts/extract_perf_budget.py` 生成的回归红线预算；
   - `docs/BENCHMARK_HISTORY.md`：记录实测里程碑演进总账（规划由 update_bench_history 自动追加渲染）。
5. **一键战报与证据包**：
   - `scripts/render_demo2_dashboard.py` + `scripts/render_release_card.py` + `scripts/pack_bench_bundle.py`（确定性 `.tar.gz` + SHA-256）。
6. **零冲突多 Agent 异步派单**：
   - **冲突隔离红线（2026-12-08 白天）**：家用机留档 `f450b9f` 正在收尾 M4 Wave 1（涉及 `src/kernel/{whnf,defeq,infer,inductive,expr_pool}.rs` 与 `src/arena/intern.rs`），`#118` 占用 `src/parse/olean.rs` 与 `tests/unit_olean.rs`。白天所有异步并行任务均严格隔离在 `tests/redteam_soundness_m4.rs`、`src/parse/{kproof,olean_loader,olean_private}.rs`、`src/sched/**`、`src/main.rs`、`scripts/**`、`.github/workflows/**`、`bench_data/**` 与 `docs/**`，保证晚间变基零冲突。

---

## 二、标准脚本校验命令

```bash
# 1. 仓库安全与卫生硬门禁（Python 3.10+）
python3 scripts/audit_repo_hygiene.py --strict

# 2. 文档路径与脚本语法校验
python3 scripts/check_repo_docs.py

# 3. 菜逼模型 PR 白名单守卫自测
python3 scripts/check_tier_b_pr.py --self-test

# 4. Rust 全量回归
cargo test --release
```
