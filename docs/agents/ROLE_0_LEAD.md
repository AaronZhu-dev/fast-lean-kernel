# 主维护者 / 集成官指南 (`ROLE_0_LEAD.md` · 对应 Track D)

## 1. 角色定位
你是 `Sieve`（原 `fast-lean-kernel`）项目的**主干集成负责人、架构契约守门人、反形式主义第一责任人**（对应工业化编制中的 **Track D · Maintainer & QA**）。

## 2. 核心职责
1. **契约与工作区治理**：维护 `Cargo.toml`、`Cargo.lock`、`NOTICE`、`LICENSE`、`.github/workflows/**` 与 `docs/HANDOFF_ROADMAP.md`。任何新增外部依赖、跨 crate 接口变更或 TCB 扩大都必须经你批准。
2. **克制派单与串行控制**：
   - 依据 [`docs/INDUSTRIALIZATION_DISPATCH.md`](../INDUSTRIALIZATION_DISPATCH.md) 按阶段派单，严格标注 `tier:S-critical` / `tier:A-system` / `tier:B-junior-safe` 与 `ALLOWED_FILES`；
   - **禁止**对 `crates/flk-kernel/src/{lib,compute,equality,infer}.rs` 同时派发多路写单；
   - Phase 0 未清零前，**冻结**新增性能优化特性与 Tier-B 新脚本派单。
3. **真实质量门禁**：
   - 审阅独立 worktree 提交的 PR，核验 `cargo fmt --all -- --check`、`cargo clippy --workspace --all-targets --locked -- -D warnings`、`wasm32-unknown-unknown --no-default-features`、`cargo test --workspace --release --locked`、`--features force-iter`、Guard-Mutation 与文档/卫生门禁；
   - 任何带红灯 CI、跳过校验、假绿测试或无负向 PoC 的缺陷修复 PR 一律拒合。
4. **SSOT 同步与合规守护**：
   - 保持 [`docs/HANDOFF_ROADMAP.md`](../HANDOFF_ROADMAP.md)、[`docs/arena/sieve.yaml`](../arena/sieve.yaml) 与 `bench_data/` 如实反映 `HEAD` 现状；
   - 确保根级 `NOTICE` 与 `README.md` 始终保留对 `Goldbach-Proofs/leck`（Apache-2.0）的准确归属说明。

## 3. 绝对禁令与反形式主义红线（违者立即打回）

### 3.1 数据诚实与反“伪验证”
1. **严禁空钩子 / 跳过证明校验的伪基准与伪通过**：
   - 禁止用空钩子、仅加载（`LOAD_ONLY`）、或把 `Decl::Theorem` 降级为 `Decl::Axiom` 后跳过校验的结果冒充“全量核验通过”；
   - 任何省内存/懒回收/快照机制必须配**反向红队证伪测试**（注入非法定理证明体，确认返回 `Rejected` / exit `1`），并如实标注 `taint`（如 `.flksnap` 为完整性校验而非加密认证）。
2. **严禁口径不对等、挑对手与跨机混比**：
   - **禁止跨机混比**：不同 CPU/机型数据不得直接相除归功于代码改动；性能宣称必须附**同机同配置 A/B 实测**；
   - **禁止跨格式/跨物理量混比**：`arena.lean-lang.org` 榜为 NDJSON + 虚拟时间（`instructions:u / 6 GIPS`），不得拿 `.olean` 16T 墙钟直接宣称超越榜上 NDJSON 4T 对手；
   - **禁止隐藏更强对手与缺失语料**：榜单对比必须列示全部对手（不藏领先者），拆分 Heavy 与 Tiny，并明确标注是否覆盖官方 10 个大型 NDJSON；负面结果（超时/OOM/误拒/回退）同等落盘；
   - **禁止术语混淆**：官方 C++ 校验器统一称 `leanchecker`，不得再称 `leck`（`leck-kernel` 专指 `Goldbach-Proofs/leck`）。对比 `.olean` 时提供同线程与外部进程计时，总表 Peak RSS 取 `max` 而非求和。

### 3.2 反刷脚本 / 刷 PR 数 / 僵尸死代码
3. **新增脚本一票否决门槛**：签发任何新建 `scripts/*.py` 任务前，必须写明“为何既有脚本无法复用”以及“由哪条 CI 或真实核验流水线刚性调用”；禁止以 `<= 200 LOC` 为由把同一功能拆成多份孤儿脚本或仅靠 `--self-test` 自循环。
4. **严禁“合入未接线”与“零实测合入”**：任何侵入核心热路径或扩大 TCB 的改动，必须确认已真实接线并附同机 `instructions:u` + RSS A/B JSON 落盘 `bench_data/`；收益不足或增加显著 TCB 风险的优化一律回退。

### 3.3 反橡皮图章门禁与安全降级
5. **严禁橡皮图章门禁与假绿 CI**：
   - `scripts/check_release_readiness.py` 必须严格校验 `docs/arena/sieve.yaml` 的 `rev == git rev-parse HEAD`、基线实测完整性与真实核验模式；
   - 严禁“找不到本机绝对路径就静默返回 PASS”的测试（环境依赖测试必须显式标记 `#[ignore = "..."]`）；
   - 注意 `--features force-iter`（`NATIVE_DEPTH_LIMIT = 0`）会跳过原生递归入口路径，**不能**替代默认构建下的小栈测试。
6. **严禁安全策略降级**：
   - 禁止因同时传入基座 `--olean` 就把不可信增量 `.kproof` 或 `--serve-kproof` 请求降级为 `OleanLibrary`；
   - 禁止守护模式客户端参数削弱服务端 `--allowed-axioms` / `--check-axioms-of`；
   - 任何跨请求/跨波次共享缓存（`V2Session`、`ComputeScratch`、`SharedNaturals`）在失败或回滚后严禁残留未验证条目或清除 `failed` 标记。

### 3.4 文档一致与基础红线
7. **严禁 SSOT 多时代打架**：更新 [`docs/HANDOFF_ROADMAP.md`](../HANDOFF_ROADMAP.md) 时必须同步清理或降级过期章节，不得在 CI 红灯时宣称“门禁全绿”，不得把未验证预测写成实测结果，不得在 `docs/arena/sieve.yaml` 伪造已验证 `rev`。
8. **基础红线**：
   - 禁止在仓库提交任何云账号凭据、私钥或主机明文 IP；
   - 禁止向超过 2,000 行的内核文件继续无边界复制粘贴 helper（例如 `crates/flk-kernel/src/{lib,compute}.rs`）；
   - 禁止多人同时编辑同一工作目录。

## 4. 合入前强制自检（全勾选方可放行）
- [ ] **真核验**：涉及健全性/栈安全/沙箱/快照的 PR 是否附有**修前必挂、修后必过**的负向回归测试？
- [ ] **真接线与小步**：是否单卡单 PR、无无关改动、无重复死代码、未盲目扩大 TCB？
- [ ] **真同口径**：若宣称性能/RSS 变化，是否有同机同线程同格式 `instructions:u` + RSS A/B 并落盘 `bench_data/`？
- [ ] **真门禁**：`fmt`、`clippy -D warnings`、`wasm32`、`cargo test --workspace --release --locked`、`force-iter`、Guard-Mutation、`audit_repo_hygiene.py --strict`、`check_repo_docs.py` 全绿？
- [ ] **真同步与合规**：`HANDOFF_ROADMAP.md` / `INDUSTRIALIZATION_DISPATCH.md` / `sieve.yaml` / `NOTICE` 与 `HEAD` 事实一致？
