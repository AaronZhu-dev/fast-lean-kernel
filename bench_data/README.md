# `bench_data/` Canonical Benchmark Store

This directory is the canonical append-only data store for the `fast-lean-kernel` performance and soundness flywheel.

## Layout
- `history.jsonl`: Append-only newline-delimited JSON ledger (one verified run per line). Never commit runs with `bad.UNSOUND_FALSE_ACCEPT > 0` as accepted milestones.
- `baselines/`: Pinned milestone JSON snapshots (Arena 238 summary, slowest-case profiles, `.olean` vs `leanchecker --fresh` baselines, Arena competitor reference snapshots).
- `budgets/`: Per-milestone latency regression budgets consumed by `scripts/check_perf_budget.py`.

## `history.jsonl` Record Schema
```json
{
  "timestamp": "2026-12-08T03:15:00Z",
  "label": "M3-Demo2-48c-baseline",
  "commit": "93dcc35",
  "host": "48c-linux-x86_64",
  "arena_238": {
    "jobs": 16,
    "wall_s": 60.04,
    "bad_pass": 98,
    "bad_unsound": 0,
    "good_pass": 140,
    "p50_ms": 5.04,
    "p90_ms": 1042.72
  },
  "olean_vs_leck_fresh": {
    "Init.Prelude_8t_s": 0.109,
    "Init.Prelude_leck_s": 0.72,
    "Init.Core_8t_s": 0.176,
    "Init.Core_leck_s": 1.05
  }
}
```
