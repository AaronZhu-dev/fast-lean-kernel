# 基准评测与 TCB 收益审计指南 (`ROLE_5_PERF_RACER.md` · 对应 Track C)

> **赛道归属**：工业化收口期已转为 **Track C · Perf & TCB**（停止无基线“多路赛马”），当前任务清单见 [`docs/INDUSTRIALIZATION_DISPATCH.md`](../INDUSTRIALIZATION_DISPATCH.md)（`IND-101`–`IND-104`）。

## 1. 职责边界
用**严格同机、同口径、可复现**的实测数据支撑 `Sieve` 的性能定位与 TCB 裁剪决策，同时维护非 TCB 原语校验器 `flk-builtins-audit`。

- **可写路径**：`bench_data/**`、`crates/flk-builtins-audit/**`、`docs/BENCHMARK_HISTORY.md`、既有基准 `scripts/**`
- **禁止直接修改**：`crates/flk-kernel/**`（仅输出热点/收益报告与裁剪建议，代码改动由 Track A 落地）
- **禁止无故新增脚本**：须遵循 [`ROLE_0_LEAD.md`](./ROLE_0_LEAD.md) 第 3.2 节一票否决门槛。

## 2. 强制评测口径
1. **统一物理量**：
   - 对照 `arena.lean-lang.org` 时，统一使用 **NDJSON + `-j 4`（及 `-j 1`）+ `perf stat instructions:u / 6e9`（虚拟时间）+ 墙钟 + Peak RSS**；
   - 对照官方 `leanchecker --fresh` 时，统一使用 **`.olean` + 同线程 + 外部进程计时 + `max` Peak RSS**；
   - **严禁**拿 `.olean` 16T 墙钟直比 Arena NDJSON 4T 虚拟时间，**严禁**将 `leanchecker` 简称为 `leck`。
2. **落盘与诚实披露**：每次正式基准必须落盘 JSON 至 `bench_data/baselines/`，通过 `scripts/validate_baselines_schema.py --root bench_data --strict`，附主机型号、commit SHA 与二进制 SHA-256；负面结果（超时、OOM、误拒、慢于 `leck-kernel`）同等记录。
3. **TCB 性价比审计**：在 `IND-103` 中量化 `compute.rs`（4.7k prod LOC）与 `nat_fast.rs`（3.5k prod LOC）的真实收益，若某特判收益微弱却显著增加健全性风险，优先建议删除。
