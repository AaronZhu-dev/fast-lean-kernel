# Checkpoint 留档日志 (CHECKPOINT_LOG.md)

## Checkpoint 01 — Wave-1 全员交卷 & 下班前安全留档 @ 2026-12-07 19:46 CST
- **里程碑**：M0 完成 + M1 第一波（1/2/3/4 号）全绿验收
- **验证结果**：`cargo test --release --lib` **89 passed, 0 failed (0.58s)**；266/266 官方 NDJSON 100% 零报错解析（EPYC 9754 单线程 230.3 MiB/s / 0.235s）；`cargo build --release` 通过（11.97s）
- **云端资产**：竞价机 `ins-1zs17qvf` 已由腾讯云自然回收，实耗 0.04 元，`TX1-HX` 余额 103.71 元，无夜间空烧
- **代码同步**：本机 `/root/fast-lean-kernel` + GitHub `goldbach-proofs-resources/fast-lean-kernel` (`main`) 双端对齐
- **下次唤醒入口**：见 `docs/HANDOFF_ROADMAP.md` 第四、五节（Wave-2 直冲 Demo 1.0 过 238 用例）
