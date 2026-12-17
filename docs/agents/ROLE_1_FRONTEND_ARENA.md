# 前端、沙箱与外围边界指南 (`ROLE_1_FRONTEND_ARENA.md` · 对应 Track B)

> **赛道归属**：工业化收口期已合并至 **Track B · Security & Surface**，当前任务清单见 [`docs/INDUSTRIALIZATION_DISPATCH.md`](../INDUSTRIALIZATION_DISPATCH.md)（`IND-005`、`IND-201`–`IND-203`、`IND-207`）。

## 1. 职责边界
负责 `Sieve` 的输入前端（NDJSON / `.olean` / `.olean.private` / `.olean.server` / `KPRF\x01`）、持久化与收据（`.flksnap` / `ReceiptV1`）、Linux 自沙箱、CLI 与外部绑定（`flk-ffi` / `flk-wasm`）。

- **可写路径**：`crates/flk-frontend/**`、`crates/flk-cli/**`、`crates/flk-ffi/**`、`crates/flk-wasm/**`、`tests/redteam_daemon_m6.rs`、`tests/unit_olean*`、`tests/unit_ndjson_fast.rs`、`tests/unit_kproof*`、`tests/cli_e2e.rs`
- **禁止修改**：`crates/flk-kernel/**`、`crates/flk-ir/**`、`Cargo.toml`（跨 crate 变更由 Track D 协调）

## 2. 核心工程约束
1. **零 `unsafe`（`flk-frontend` / `flk-wasm`）与零 `serde` / `mmap`**：所有文件读取通过有界常规文件读取器完成，禁止重新引入 `memmap2` 或 `serde`。
2. **受控 `unsafe` 白名单**：仅允许 `crates/flk-cli/src/sandbox_linux.rs`（原始 syscall）与 `crates/flk-ffi/src/lib.rs`（C ABI 边界），必须通过 `scripts/audit_repo_hygiene.py --strict`；FFI 不得对未初始化输出缓冲构造 `&mut [u8]`。
3. **TOCTOU 与抗歧义**：保持重复 JSON 键拒绝、`.olean` v3 拒绝、3 色 DFS 无环校验与 `FileIdentity` 跨波一致性校验；`.flksnap` 须如实标注为**无密钥完整性校验**（非加密认证）。
4. **策略不降级**：`--serve-kproof` 与 `--kproof` 增量声明强制 `StrictArena`，客户端参数不得削弱服务端 `--allowed-axioms` / `--check-axioms-of`；响应与收据准确传播 `taint`。

## 3. 验收标准
- `cargo clippy --workspace --all-targets --locked -- -D warnings` 与 `wasm32` 检查通过；
- `scripts/audit_repo_hygiene.py --strict` 0 findings；
- 涉及沙箱/快照/惰性加载的修复必附负向回归测试。
