# Sieve v2 架构、归属与信任边界手册 (`ARCHITECTURE_AND_METHODS.md`)

> **对齐基线**：`origin/main @ 738c305`（`2026-12-17`，7-Crate Workspace；v1 `b4d801d` 已于 PR `#315` 退役）。  
> **安全边界**：核心库 crate（`flk-ir`、`flk-kernel`、`flk-builtins-audit`、`flk-frontend`、`flk-wasm`、`src/`）全线 **`#![forbid(unsafe_code)]`**；受控 `unsafe` 仅存于 `crates/flk-cli/src/sandbox_linux.rs`（原始 syscall）与 `crates/flk-ffi/src/lib.rs`（C ABI 边界），受 `scripts/audit_repo_hygiene.py --strict` 白名单约束。  
> **发布配置**：`opt-level = 3`、`lto = "fat"`、`codegen-units = 1`、`panic = "abort"`（另提供 `release-fast`：`lto = "thin"`、`codegen-units = 16`）。

---

## 一、7-Crate 工作区实盘盘点（`738c305`）

全仓共 **128,818 行 Rust**（66 个 `.rs` 文件，**556 条 `#[test]`**，含 28 条 `#[ignore]`）+ **19,259 行脚本**（60 个文件：55 `.py` + 5 `.sh`）：

| Crate / 目录 | 文件数 | 总 LOC | 安全属性 | 职责与当前成熟度 |
| :--- | ---: | ---: | :--- | :--- |
| `crates/flk-ir` | 5 | 9,073 | `#![forbid(unsafe_code)]` | 16B `ExprHot`、不可变 `GlobalArena`（`intern.rs` 4,531）、`nat_fast.rs`（4,218：含 `u64` 快路径与自定义 2-prime 62-bit NTT / Knuth-D / Lehmer-GCD） |
| `crates/flk-kernel` | 15 | 29,344 | `#![forbid(unsafe_code)]` | **核心 TCB**（~26,271 生产 / 3,073 内联测试）。统一值域 `Val` 引擎、调度器、`V2Session`/`V2Transaction`、`compute.rs`（6,082）、`lib.rs`（6,701） |
| `crates/flk-builtins-audit` | 1 | 5,678 | `#![forbid(unsafe_code)]` | 非 TCB 可选原语锁固器（`--verify-builtins`，默认关闭），关闭原生 `Nat` 符号校验 44 个内置原语 |
| `crates/flk-frontend` | 14 | 22,402 | `#![forbid(unsafe_code)]` | NDJSON（3,540）、`.olean` 全家桶（9,732）、`KPRF\x01`（2,081）、`snapshot.rs`（2,979）、`receipt.rs`（2,726）、`daemon.rs`（719）、`equiv.rs`（541） |
| `crates/flk-cli` | 2 | 7,013 | `#![deny(unsafe_code)]` | CLI 编排（`lib.rs` 5,970）与 Linux Landlock v1–v6 / `seccomp(TSYNC)` 沙箱（`sandbox_linux.rs` 1,043，含 3 处 `#[allow(unsafe_code)]`） |
| `crates/flk-ffi` | 1 | 277 | `#![deny(unsafe_op_in_unsafe_fn)]` | **实验性** C ABI 绑定（`crates/flk-ffi/include/flk.h`）；待 `IND-203` 修复未初始化 `err_buf` UB 等问题 |
| `crates/flk-wasm` | 1 | 144 | `#![forbid(unsafe_code)]` | **实验性**纯零 I/O `wasm32` 封装；仅 `rlib`（无 `cdylib` / `wasm-bindgen` / `extern "C"` 导出） |
| `src/` | 2 | 23 | `#![forbid(unsafe_code)]` | 根 crate 重导出与二进制入口 |
| `tests/` | 25 | 54,864 | — | 集成测试、红队健全性/守护测试、Guard-Mutation 基准 |

### 依赖面（`Cargo.lock` 共 19 个包）
- **核心纯 Rust（`--no-default-features`）**：`memchr`、`rustc-hash`、`num-bigint`、`num-traits`（传递依赖仅 `num-integer`、`autocfg`），**零 `serde`、零 `memmap2`、零 `libc`、零 `proc-macro`**。
- **Native CLI 可选**：`mimalloc`（`libmimalloc-sys`，构建期拉取 `cc`、`find-msvc-tools`、`shlex`）。

---

## 二、核心内核架构与 `Goldbach-Proofs/leck` 血缘说明

### 2.1 血缘与差异（Apache-2.0，详见根级 [`NOTICE`](../NOTICE)）
`crates/flk-kernel` 的 v2 引擎（PR `#315`）并非从零发明，而是派生并改编自 **[`Goldbach-Proofs/leck`](https://github.com/Goldbach-Proofs/leck)（`leck/kernel/src/check/`，Apache-2.0）**，复用了其核心 `Val`/`Scope` 表示、模块划分（10 个核心模块）、`index.rs` 哈希指纹与 `ValueCache`、`capture.rs` 稀疏环境裁剪、`locals.rs` `ABS` 位图槽位复用、`level.rs` `HIGH_VALUE = 1 << 16` `IMax` 判定、`inductive.rs` 递归器重建与 `quot.rs` 校验。

**`Sieve` 相对 `leck-kernel` 的主要增量与代价**：
- **增量价值**：① 混合栈 + 堆迭代执行（`force-iter`），无需 `leck` 的 `192 MiB` 线程栈，支持默认小栈与 `wasm32`；② 移除 `smallvec`/`dashu`/`malachite`，改用自定义 `SmallArgs` + `num-bigint` + `nat_fast`；③ 脱离 Lean 进程的纯安全 `.olean`/`.olean.private`/`.olean.server` 与 `--lazy-proofs`、`KPRF\x01` daemon、`.flksnap`、`ReceiptV1`、`flk-builtins-audit`、Linux 沙箱与 `V2Transaction`。
- **增量代价**：`flk-kernel`（29.3k LOC）+ `flk-ir`（9.1k LOC）约为 `leck/kernel`（15.6k LOC）的 **2.5 倍**，全仓（128.8k LOC）约为 `leck`（24.1k）/`gruszka`（26.9k）/`nano-lean`（29.9k）的 **4–5 倍**。主要膨胀来自 `compute.rs`（6.1k，含自增快捷路径）、`lib.rs`（6.7k，含 `V2Session`/`V2Transaction`）、手写递归/迭代双份状态机（2,600+ 行）与 `nat_fast.rs`（4.2k）。

### 2.2 `crates/flk-kernel` 内部模块分工

| 模块 | LOC（总 / 生产） | 职责 |
| :--- | ---: | :--- |
| `lib.rs` | 6,701 / 5,878 | `Val`/`Scope`/`Binding`/`Heap`/`Memo`、`eval`/`replace`、双队列 LPT 调度器、`V2Session`/`V2Transaction`、`audit_support` |
| `compute.rs` | 6,082 / 4,764 | **位于 TCB 内**：按需（call-by-need）Cheney GC 抽象机、`SharedNaturals`、符号位向量、结构分离器 `separated()` 与动态校验快捷路径（**Phase 0 重点审计与裁剪对象**） |
| `source.rs` | 2,891 / 2,891 | `GlobalArena` → 8B `SrcExpr` 降级、`MData` 剥离、`OwnedProgram`、`ProgramView` |
| `decl.rs` | 2,536 / 2,536 | 拓扑排序、增量 DAG、流式波次定理环检测、声明头校验 |
| `equality.rs` | 2,135 / 1,919 | `same_syntax`、`eq`/`compare`、`eq_iter`、投机同余、eta、proof irrelevance |
| `nat.rs` | 2,062 / 1,776 | 原生 `Nat` 算子与字面量/字符串校验展开 |
| `infer.rs` | 1,580 / 1,485 | 双向 `infer`/`check`、`known_type`（`ABS` 位隔离）、`.proj` 安全检查 |
| `readback.rs` | 1,516 / 1,297 | 有界迭代 DAG 回读与冷路径 PrettyPrinter |
| `reduce.rs` | 1,364 / 1,364 | `core`/`whnf`/`delta`/`iota`/`quot` 与 `reduce_iter` |
| `inductive.rs` | 913 / 913 | 互递归/嵌套归纳、严格正性、大消除/`is_k`、递归器与 iota 规则重建 |
| `level.rs` | 824 / 746 | 宇宙池、`leq`/`eq` 与 `IMax` 分裂决策 |
| `capture.rs` | 269 / 269 | 基于 `expr_uses` 位图的稀疏闭包环境裁剪 |
| `index.rs` | 227 / 227 | 开放寻址 hash-cons 索引与 generation-stamped 16B `ValueCache` |
| `quot.rs` | 149 / 149 | `Eq`/`Quot`/`Quot.mk`/`Quot.lift`/`Quot.ind` 校验 |
| `locals.rs` | 95 / 57 | 可复用 eigen-variable 槽位位图 |

---

## 三、信任边界与已知架构限制（诚实清单）

1. **检查策略（`CheckPolicy`）**：
   - `.ndjson` 与独立 `.kproof` 默认 **`StrictArena`**：拒收 `unsafe`/`partial`（exit 1），对 `Lean.trustCompiler`/`ofReduceBool`/`ofReduceNat` 返回 `Declined`（exit 2）。
   - 加载 `.olean` 基座时默认 **`OleanLibrary`**：跳过 `unsafe`（记入 `unsafe_skipped` 且对安全声明不可见）；编译器偏定义在隔离的 Phase 2 核验且不可见于安全声明；接受编译器信任公理（记入 `trust_axioms`）。CLI 仍返回退出码 `0`，但 `ReceiptV1` 会标记为 **`tainted_verified`**。
2. **原生 `Nat` 调度与 `--verify-builtins`**：默认关闭 `--verify-builtins` 时，14 个 `Nat.*` 算子按名字分发（与 Lean 4 一致）。对不可信导出建议开启 `--verify-builtins`。
3. **`.flksnap` 快照不是加密认证**：`snapshot.rs` 使用单层**无密钥** SHA-256 防止意外损坏；任何拥有写权限的攻击者都可伪造声明并重算哈希。`V2Session::from_verified_snapshot` 跳过基座声明的类型检查，仅应用于**同一可信边界内**的缓存预热。
4. **`--lazy-proofs` 确实校验全部证明**：`olean_lazy.rs` 按波次将 `Decl::Theorem` 暂存为 stub → 校验持久声明 → 物化主定理与重导出额外定理体 → 跨波环检测并完整核验 → 降级回收并 `arena.rollback`。但 CLI 仍保守打上 `LazyProofsPartial` 污点。
5. **已知待修复缺陷（跟踪于 [`docs/INDUSTRIALIZATION_DISPATCH.md`](./INDUSTRIALIZATION_DISPATCH.md)）**：
   - `compute.rs` 的 `dite` / `List.brecOn` 快捷路径缺陷（`IND-001`）与 `self.s.closed` 漏 `OPEN_LEVELS`（`IND-002`）；
   - `V2Session` / `V2Transaction` `failed` 解毒（`IND-003`）；
   - `infer.rs` `Val::Let` 剥离漏 `depth` 递增（`IND-004`）与 `level.rs` 深度/分支上限（`IND-006`）；
   - `sandbox_linux.rs` 单线程竞态 / `seccomp(TSYNC)` 正数返回 / 尾斜杠绕过（`IND-005`）；
   - `snapshot.rs` 双读 TOCTOU / `stripe_size = 1` OOM / panic 吞掉与 lazy 快照公理审计（`IND-201`）；
   - `olean_lazy.rs` 缺 `FileIdentity`（`IND-202`）；
   - `flk-ffi` 未初始化 `err_buf` UB / 无 `catch_unwind`（`IND-203`）。

---

## 四、`scripts/` 工具池分类（60 文件 / 19,259 LOC）

> **治理原则**：`scripts/` 已超过 1.9 万行，工业化收口期**禁止新建冗余脚本**；仅允许复用、修 bug 或在确认零引用后删重。

| 用途域 | 核心脚本 |
| :--- | :--- |
| **CI 与卫生门禁** | `scripts/audit_repo_hygiene.py`、`scripts/check_repo_docs.py`、`scripts/verify_arena_yaml.py`、`scripts/validate_baselines_schema.py`、`scripts/run_scripts_selftest.py`、`scripts/run_mt_arena_matrix.py`、`scripts/check_tier_b_pr.py`、`scripts/check_release_readiness.py`、`scripts/check_guard_mutation.py` |
| **构建与 PGO** | `scripts/arena_build.sh`、`scripts/pgo.sh`、`scripts/test_windows_pgo.sh` |
| **Arena 语料与回归** | `scripts/run_arena_bench.py`、`scripts/profile_slowest.py`、`scripts/bench_diff.py`、`scripts/check_perf_budget.py`、`scripts/extract_perf_budget.py`、`scripts/compare_arena_leaderboard.py`、`scripts/ingest_arena_leaderboard.py`、`scripts/arena_manifest.py`、`scripts/check_arena_266_parity.py`、`scripts/audit_bad98_coverage.py`、`scripts/bench_7way_local.py` |
| **`.olean` / `KProof` / 守护** | `scripts/bench_olean_suite.py`、`scripts/bench_leck_baseline.py`、`scripts/render_olean_vs_leck.py`、`scripts/bench_init_matrix.py`、`scripts/render_lazy_rss_report.py`、`scripts/bench_goldbach_kproof.py`、`scripts/bench_kproof_daemon.py`、`scripts/check_kproof_axioms_report.py`、`scripts/inspect_kproof.py`、`scripts/audit_local_oleans.py`、`scripts/scan_olean_tree.py`、`scripts/analyze_olean_imports.py`、`scripts/inspect_olean_header.py`、`scripts/inspect_olean_region.py` |
| **排障与差分 Fuzz** | `scripts/inspect_ndjson.py`、`scripts/check_ndjson_refs.py`、`scripts/minimize_ndjson.py`、`scripts/mutate_ndjson.py`、`scripts/fuzz_ndjson_ci.py`、`scripts/dual_kernel_fuzz.py`、`scripts/kproof_shrink.py` |
| **飞轮与运维** | `scripts/flywheel_run.py`、`scripts/update_bench_history.py`、`scripts/render_bench_report.py`、`scripts/render_html_dashboard.py`、`scripts/render_release_card.py`、`scripts/render_demo2_dashboard.py`、`scripts/export_flamegraph_summary.py`、`scripts/diff_flamegraph_summary.py`、`scripts/diff_microbench.py`、`scripts/pack_bench_bundle.py`、`scripts/checkpoint_backup.sh`、`scripts/sync_to_spot.sh`、`scripts/sync_spot_dynamic.py`、`scripts/spot_phoenix.py`、`scripts/audit_issue_file_locks.py`、`scripts/gen_dispatch_brief.py` |
