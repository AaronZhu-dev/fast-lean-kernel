# Goldbach 生产接入与 `CheckLemma.lean` 对齐操作指南

> **适用对象**：Goldbach / AI4S 证明验证工程与 CI 集成团队。  
> **对齐基线**：`fast-lean-kernel` 主线实现（`src/parse/kproof.rs`、`src/main.rs`、`src/sched/dag.rs`、`src/sched/session_cache.rs`）与 Goldbach 侧验证器 `CheckLemma.lean`（`namespace KProof` 线协议）。  
> **安全边界提示**：若在 `23a01a2` 基线上执行全量 `Init` / `Mathlib` `.olean` 校验，请先阅读[第 5.2 节（已知 `#158` OOM 与 `#159` 公理闭包状态）](#52-已知阻塞与前置依赖158-与-159-当前状态与规避边界)。

---

## 一、架构总览：为什么采用 `KProof (KPRF\x01)` + 预载基座

### 1.1 方案选型对比：`KPRF\x01` + `.olean` 直读 vs `lean4export` / `leanchecker`

Goldbach 证明验证场景的典型工作负载是**共享大型静态基座（`Mathlib` + `ResearchSupport.Defs`）+ 高频提交小型增量证明模块（单个 `Conjectures.Cuts.*` 引理）**。不同方案在序列化体积、冷启动开销与信任根（TCB）上的差异如下：

| 维度 | `lean4export` (NDJSON) | 官方 C++ `leanchecker --fresh` | `fast-lean-kernel` (`.olean` 基座 + `KPRF\x01`) |
| :--- | :--- | :--- | :--- |
| **序列化载荷** | 将完整依赖闭包导出为文本 NDJSON（`docs/ARCHITECTURE_AND_METHODS.md` 记录 Mathlib 级底座导出可达 `6.2 GB` 文本） | 直接读取 `.olean`，但每轮进程冷启动重放 C++ 指针区域并构建完整 `Environment` | **基座直读 `.olean` + `.olean.private`**；增量证明仅导出单模块二进制 `KPRF\x01` DAG（实测 `0.8–4.7 MB`） |
| **前端解码成本** | 每轮重复扫描/解析 GB 级文本 | C++ `.olean` 指针重定位 + 单进程冷启动耗时高（`Init.Data.List.Basic` 即 `1.576s / 113.76 MiB`） | **零 `serde`、零 `unsafe` 流式解码** `KPRF\x01`（`795 KB` 实测 `8.78 ms`，`85.24 MB/s`）；基座 8 核核验 **`9.92×`** 快于 `leanchecker --fresh` |
| **独立性 (TCB)** | 独立验证器，但导出成本过高 | 与 Lean 官方同源 C++ 内核，无异构独立审计 | **纯 Rust 独立内核**（类型检查核零 `unsafe`，仅文件 loader 含单处只读 `Mmap::map`），显式堆栈迭代 NbE，无栈溢出风险 |
| **并发与增量扩展** | 单任务文本流 | 跨模块受限于冷启动 | 依赖感知 `DeclDag` + 工作窃取调度 + `MonotonicSessionCache`（M6 常驻后支持 `from_arena_range` `140.83×` 增量建图与 `retain_below` 水位线裁剪） |

### 1.2 与 Goldbach `CheckLemma.lean` 四阶段职责边界对齐

Goldbach 侧 `CheckLemma.lean` 的 `verifyLoaded` 完整包含四个阶段。`fast-lean-kernel` 是纯内核类型检查器（不含 Lean Parser / Elaborator / Pretty-Printer），两者职责精确互补：

| `CheckLemma.lean` 阶段 | `CheckLemma.lean` 职责 | `fast-lean-kernel` 对应能力与对齐状态 |
| :--- | :--- | :--- |
| **1. KERNEL** | 在 `Mathlib + ResearchSupport.Defs` 上重放全部工程模块常量（并按 `sameTheorem` 豁免同签名重复定理） | **完全接管并加速**：`src/parse/olean_loader.rs` + `src/parse/olean_private.rs` + `src/parse/kproof.rs` 加载进 `GlobalArena`，经 `topo_sort_olean_arena` 拓扑化后由 `check_arena_with_config` 独立全量复检（含归纳/嵌套归纳/Quotient/NbE DefEq）。注：暂未实现 `sameTheorem` 重复方程引理跳过，见[第 2.3 节](#23-强制拒收规则与协议对齐细节) |
| **2. THEOREM** | 强制“一引理一文件”：检查目标模块必须声明与模块同名的定理 `mod` | **由 `CheckLemma.lean` 保留**：`fast-lean-kernel` 的 `KProofHeader` 会解析并输出 `kproof_modules`（来自 `module` 字段），但不强制存在同名 `Theorem` |
| **3. AXIOMS** | 沿已检常量从目标定理 `mod` 执行 `walk` 传递闭包，禁止 `sorryAx` 与白名单外公理 | **对应 `--allowed-axioms`**：当前版本对全 `GlobalArena` 做 `Decl::Axiom` 白名单校验；Wave-4 `#159` 正在升级为与 `CheckLemma.lean` 一致的目标定理传递闭包审计（见[第 3.4 节](#34---allowed-axioms-公理白名单契约与-159-传递闭包说明)） |
| **4. STATEMENT** | 在仅含 `Mathlib + ResearchSupport.Defs` 的隔离环境中 Elaborate `recorded statement`，校验 `check`/`refute`/`reduce` 见证及 `reduceShape` 文本/元命名空间过滤与 `ppExpr` 回读 | **必须由 `CheckLemma.lean` 保留**：涉及 Lean 前端语法解析、Elaboration 与元编程检查，属于内核之外的规范边界 |

### 1.3 两阶段生产集成路线：单次 CLI vs 常驻 Daemon

```mermaid
flowchart LR
    A["阶段一 (M4 已就绪): 单次 CLI 进程"] -->|"命令行参数: --olean + --lean-path + --kproof"| B["冷加载基座 .olean/.olean.private + 流式解码 KPRF\\x01"]
    B --> C["topo_sort_olean_arena + DeclDag::from_arena_checked + 全量核验"]
    C --> D["--allowed-axioms 审计并输出 JSON / exit 0|1|2"]

    E["阶段二 (M6 规划中): 常驻基座 Daemon"] -->|"启动预热一次"| F["Mathlib + ResearchSupport.Defs 常驻 GlobalArena (记录 base_decl_id)"]
    F -->|"每份新提交 .kproof"| G["流式追加解码至 arena + DeclDag::from_arena_range(base_decl_id)"]
    G --> H["增量并发核验 (复用基座 MonotonicSessionCache)"]
    H -->|"校验结束"| I["ArenaCheckpoint 回滚 (M6) + cache.retain_below(base_decl_id)"]
    I -->|"等待下一份提交"| F
```

- **阶段一（当前 M4 已落地，立即可用）**：通过 `fast-lean-kernel` 二进制的 `--kproof`（可联合 `--olean` 与 `--lean-path`）执行单次进程级核验。所有内核并行调度、`.olean.private` 发现、`KPRF\x01` 解码与 `--json`/`--stats` 契约已在 `src/main.rs` 完备交付。
- **阶段二（M6 常驻 Daemon 路线，对标 `CheckLemma.lean --serve-kproof`）**：
  - **已就绪基础设施**：
    - `DeclDag::from_arena_range(&arena, base_decl_id)`（`src/sched/dag.rs`）：仅扫描 `decl_id >= base_decl_id` 的增量声明，跳过基座扫描（微基准实测 **`140.83×`** 加速）。
    - `MonotonicSessionCache::retain_below(base_decl_id as u32)`（`src/sched/session_cache.rs`）：仅驱逐 `valid_from >= DeclId(base_decl_id)` 的旧提交缓存并递增分片 `revision` 使 worker TLS memo 自动失效，完整保留基座热点缓存（实测 **`0.115 ms`**）。
    - `ScratchArena::mark` / `TypedBumpArena::mark` 的 `O(1)` `rollback`（`src/arena/scratch.rs`）与 `TcState::reset_for_decl` 内的 `shrink_if_bloated()`（`src/kernel/mod.rs`）。
  - **待 M6 补齐能力**：`GlobalArena` 的 `ArenaCheckpoint` 快照/回滚原语（`docs/ARCHITECTURE_AND_METHODS.md` 中规划的 `GlobalArena::checkpoint()` / `rollback()`，当前 `src/arena/intern.rs` 尚未合入）以及 Daemon 通信协议封装（对应 `CheckLemma.lean` 的 `--serve-kproof` / `READY` / `BEGIN_RESULT` / `END_RESULT`）。

---

## 二、`KPRF\x01` 二进制线协议与安全边界

`src/parse/kproof.rs` 实现了零 `serde`、零 `unsafe` 的流式解码器，线格式与 `CheckLemma.lean` 中的 `KProof.encodeModule` / `KProof.decodeModule` 逐字节对齐。

### 2.1 分段线格式布局（Bottom-Up Acyclic DAG）

整个文件按以下 **6 个固定分段**顺序编码；所有 `Name`、`Level`、`Expr` 均满足**底向上无环 DAG 不变量**（位置 `i` 仅允许引用索引 `< i` 的前置节点），解码完成后要求 `cursor.remaining() == 0`（严禁尾随字节）：

| 分段 | 编码结构 | 隐式根与 Tag 定义 |
| :--- | :--- | :--- |
| **1. Magic** | 固定 5 字节 | `b"KPRF\x01"`（`0x4B 0x50 0x52 0x46 0x01`，`version = 1`） |
| **2. Name DAG** | `n_names: var_u64`（须 `>= 1`）+ `n_names - 1` 条节点 | 索引 `0` 固定为 `Name::Anonymous`。<br>`tag = 1` (`Name::Str`): `parent: name_idx` + `len: var_u64` + UTF-8 bytes<br>`tag = 2` (`Name::Num`): `parent: name_idx` + `num: var_u64` |
| **3. Level DAG** | `n_levels: var_u64`（须 `>= 1`）+ `n_levels - 1` 条节点 | 索引 `0` 固定为 `Level::Zero`。<br>`tag = 1` (`Succ`): `u: level_idx`<br>`tag = 2` (`Max`): `u, v: level_idx`<br>`tag = 3` (`IMax`): `u, v: level_idx`<br>`tag = 4` (`Param`): `name: name_idx` |
| **4. Expr DAG** | `n_exprs: var_u64` + `n_exprs` 条节点 | `0` `BVar(idx: var_u32)`；`1` `Sort(u: level_idx)`；`2` `Const(name: name_idx, levels: [level_idx])`；`3` `App(fn, arg: expr_idx)`；`4` `Lam(name, ty, body, bi: u8)`；`5` `ForallE(name, ty, body, bi: u8)`；`6` `LetE(name, ty, val, body, non_dep: bool)`；`7` `LitNat(big_nat: LEB128)`；`8` `LitStr(str)`；`9` `Proj(type_name: name_idx, idx: var_u32, struct: expr_idx)`。<br>`bi` 仅允许 `0..=3`（`Default`/`Implicit`/`StrictImplicit`/`InstImplicit`），`non_dep` 仅允许 `0`/`1` |
| **5. Module Header** | `module: name_idx` + `extras: [name_idx]` | 模块全名与辅助非主定理常量列表（对应 `KProofHeader`） |
| **6. ConstantInfo 表** | `n_consts: var_u64` + `n_consts` 条声明 | 公共头：`ctag: u8` + `name: name_idx` + `level_params: [name_idx]` + `ty: expr_idx`。<br>`0` `Theorem(val, all)`；`1` `Definition(val, htag: 0|1|2, hval: var_u64, safety: 0|1|2, all)`；`2` `Opaque(val, is_unsafe: bool, all)`；`3` `Axiom(is_unsafe: bool)`；`4` `Inductive(num_params, num_indices, all, ctors, num_nested, is_rec, is_unsafe, is_reflexive)`；`5` `Constructor(indep_ind, cidx, num_params, num_fields, is_unsafe)`；`6` `Recursor(all, num_params, num_indices, num_motives, num_minors, rules[(ctor, nfields, rhs)], k, is_unsafe)` |

> **归纳块重组规则**：若 `.kproof` 中包含 `Inductive`/`Constructor`/`Recursor`（且可能因 Lean `SMap` 哈希桶序而交错乱序），`src/parse/kproof.rs` 的 `append_decls_with_inductive_blocks` 会自动按互归纳主类型 `ind.all[0]` 聚合为原子 `InductiveBlockSpan`，并按 `ind.all` 与 `ctor.cidx` 排序入库；随后 CLI 模式再由 `topo_sort_olean_arena` 恢复声明间全序。

### 2.2 安全边界常量表（严格对齐 `src/parse/kproof.rs`）

| 常量 / 规则名 | `src/parse/kproof.rs` 定义 | `CheckLemma.lean` 对照 | 触发超限错误码 | 作用域说明 |
| :--- | :--- | :--- | :--- | :--- |
| `KPROOF_MAGIC` | `b"KPRF\x01"`（5 字节） | `magic` (`"KPRF".toUTF8.push 1`) | `kproof_magic` | 文件魔数与协议版本号 `1` |
| `MAX_NAMES` | `2_000_000` | `maxNames := 2000000` | `kproof_limit` | 单包 Name DAG 条目上限（含索引 0） |
| `MAX_LEVELS` | `500_000` | `maxLevels := 500000` | `kproof_limit` | 单包 Level DAG 条目上限（含索引 0） |
| `MAX_EXPRS` | `50_000_000` | `maxExprs := 50000000` | `kproof_limit` | 单包 Expr DAG 节点上限 |
| `MAX_CONSTANTS` | `200_000` | `maxConstants := 200000` | `kproof_limit` | 单包声明（`ConstantInfo`）条目上限 |
| `MAX_LIST_LEN` | `100_000` | `maxListLen := 100000` | `kproof_limit` | `const levels`、`extras`、`level_params`、`all`、`ctors`、`recursor rules` 列表长度上限 |
| `MAX_STR_BYTES` | `4 * 1024 * 1024`（`4,194,304` B） | `maxStrBytes := 4194304` | `kproof_limit` | 单条 `Name::Str` 或 `Expr::LitStr` 的 UTF-8 字节上限 |
| `MAX_BIGNAT_BYTES` | `65_536`（64 KiB） | `readVarNatBounded bs 65536` | `kproof_overflow` | `Expr::LitNat` 超大自然数 LEB128 编码字节上限 |
| `MAX_GLOBAL_EXPR_SPACE` | `0x8000_0000`（`2^31`） | — | `kproof_limit` | `GlobalArena` 全局 `ExprId` 上限（保留 bit 31 `SCRATCH_EXPR_BIT`） |
| LEB128 `u64` / `u32` | 最多 10 字节（第 10 字节 `low <= 1`） | `readVarNatBounded bs 10` | `kproof_overflow` | 所有计数、索引、`Name::Num`、`BVar`、`Proj::idx`、`Regular(height)` 字段 |

### 2.3 强制拒收规则与协议对齐细节

1. **拒收 `FVar` / `MVar` / `MData`**：
   - **导出端（`CheckLemma.lean`）**：`stripTopMData` 剥离显式表达式节点外层 `.mdata`；`internLevel` 遇到 `.mvar` 报错 `"level contains metavariable"`；`internExpr` 遇到 `.fvar`、`.mvar` 或未剥除的 `.mdata` 报错拒导出。
   - **解码端（`src/parse/kproof.rs`）**：Expr 表仅合法接收 `tag = 0..=9`；任何 `tag >= 10`（含任何编码的 `FVar`/`MVar`/`MData`）立即以 `kproof_format` 拒收（`"invalid or unsupported expr tag ... (fvar/mvar/mdata rejected)"`）。注：`.olean` 路径允许核内透明处理 `MData`，但 `.kproof` 线协议严格拒收。
2. **拒收 `quotInfo`（`ctag = 7`）**：
   - **导出端（`CheckLemma.lean`）**：`encodeConstant` 遇到 `.quotInfo` 报错 `"quotient primitive ... cannot be declared in a user module"`。
   - **解码端（`src/parse/kproof.rs`）**：Constant 表遇到 `ctag = 7` 立即以 `kproof_format` 拒收（`"quotient primitive ... cannot be declared in a kproof module"`）。商类型原语（`Quot` / `Quot.mk` / `Quot.lift` / `Quot.ind`）必须由底层 `Init` `.olean` 基座提供，禁止用户证明模块重声明。
3. **两项工程对齐差异（集成须知）**：
   - **`Name::Num` 编码位宽**：`CheckLemma.lean` 的 `decodeModule` 对 `Name::Num` 调用 `readBigNat`，而 `src/parse/kproof.rs` 使用 `read_var_u64()`（要求数字名称分段 `<= u64::MAX`）。
   - **跨包重复定理（`sameTheorem` vs `DUP_DECL`）**：`CheckLemma.lean` 允许工程模块携带与 `Mathlib`/`ResearchSupport.Defs` 同名同类型同宇宙参数的方程引理副本（在 replay 时省略）；而 `fast-lean-kernel` 当前会先在单 `.kproof` 内检查重名（`kproof_format`），并在 `check_arena_dag_parallel` 中将跨 `.olean`/`.kproof` 的重名声明一律拒收为 `DUP_DECL`。若导出层包含重复方程引理，需在导出侧剔除或等待后续对齐支持。

---

## 三、生产 CLI 实操手册

### 3.1 二进制构建与前置基座体检

在仓库根目录执行锁定版本发布构建（`Cargo.toml` 已内置 `opt-level = 3`、`lto = "fat"`、`codegen-units = 1`、`panic = "abort"`）：

```bash
cargo build --release --locked
```

接入 `.olean` 基座前，建议先运行只读头巡检脚本确认本地工具链与 Lake 产物无损坏或版本混杂：

```bash
python3 scripts/audit_local_oleans.py --root "$LEAN_INIT_LIB" --strict
```

### 3.2 单/批量 `.kproof` 离线头审计（`scripts/inspect_kproof.py`）

在拉起 Rust 内核前，CI 流水线可先用轻量 Python 审计器校验 `.kproof` 魔数、`version == 1`、`1 <= n_names <= 2_000_000`、精确字节数与 SHA-256 指纹：

```bash
# 单文件严格 JSON 审计（损坏、截断、越界或非 KPRF\x01 均返回 exit 1）
python3 scripts/inspect_kproof.py --strict --json path/to/bundle.kproof

# 递归扫描目录下全部 *.kproof（空目录或任一文件异常均返回 exit 1）
python3 scripts/inspect_kproof.py --strict --json path/to/kproof_dir
```

`--json` 输出包含 `summary`（`total`, `ok`, `failed`, `total_bytes`, `total_names`）与逐文件 `files[]`（`path`, `bytes`, `sha256`, `ok`, `error`, `version`, `n_names`），可直接写入构建产物元数据账本。

### 3.3 单/多 `.kproof` 与 `--olean` 多根 Lake `--lean-path` 命令模板

#### 场景 A：纯 `.kproof`（单模块或依赖叠加）核验

```bash
# 单 .kproof 核验（纯 --kproof 模式默认策略为 strict_arena）
./target/release/fast-lean-kernel \
  --kproof path/to/leaf.kproof \
  --allowed-axioms propext,Classical.choice,Quot.sound \
  --threads 0 \
  --stats --json

# 多 .kproof 叠加核验（支持重复 --kproof，topo_sort_olean_arena 会自动重建跨包拓扑序）
./target/release/fast-lean-kernel \
  --kproof path/to/base.kproof \
  --kproof path/to/leaf.kproof \
  --allowed-axioms propext,Classical.choice,Quot.sound \
  --stats --json
```

#### 场景 B：联合 `--olean`（多根 Lake `--lean-path`）+ `--kproof` 核验

核对 `src/main.rs` 的搜索路径解析规则（`build_search_path` + `push_split_paths`）：
1. `--lean-path` 支持**重复传参**，也支持单次传入以 `:`（Unix）或 `;`（跨平台）分隔的多目录；
2. **重要防踩坑**：仅当 CLI **未传入任何 `--lean-path`** 时，程序才会读取 `LEAN_PATH` 和 `LEAN_INIT_LIB` 环境变量；**一旦传入了 `--lean-path`，就不再自动回退 `LEAN_INIT_LIB`**，因此必须显式将 Lean 工具链 `lib/lean` 与全部 Lake 包产物目录一起拼入！
3. **默认策略自动切换**：只要传入至少一个 `--olean`，默认策略自动为 `OleanLibrary`（safe 声明全量校验、`partial` 仅验类型、`unsafe` 跳过且对 safe 声明不可见、`Lean.trustCompiler`/`ofReduceBool`/`ofReduceNat` 计入 `trust_axioms`）；仅在显式指定 `--strict-arena` 时才按严格模式拦截 `unsafe`/`partial`/`trustCompiler`。
4. **参数互斥约束**：`--kproof` 与 `--olean` 均不可与位置参数 `FILE.ndjson` 混用（否则报 CLI 错误并 exit `2`）。

```bash
# 在 Goldbach lean/ 工程目录中获取 Lake 完整搜索路径，并显式补齐 Lean sysroot lib/lean
GOLD_LEAN_PATH="$(cd /path/to/goldbach/lean && lake env printenv LEAN_PATH)"
LEAN_SYS_LIB="$(lean --print-prefix)/lib/lean"

# 联合核验底座 .olean（默认同时加载 .olean.private）与目标 .kproof
./target/release/fast-lean-kernel \
  --olean Mathlib \
  --olean ResearchSupport.Defs \
  --lean-path "${GOLD_LEAN_PATH}:${LEAN_SYS_LIB}" \
  --kproof path/to/Conjectures.Cuts.TaskXXXX.kproof \
  --threads 8 \
  --stats --json
```

> **选参说明**：
> - `-j, --threads <N>`：`0` 为自动探测宿主机全部可用逻辑核（`--olean`/`--kproof` 模式默认值）。在容器/cgroups 受限环境中请显式传配额核数（如 `-j 8`）。
> - `--public-only`：仅加载 `.olean` 跳过 `.olean.private` 证明体。生产完整证明验算**不应**开启此项，否则会跳过私有体校验且可能缺失归约所需定义体。

### 3.4 `--allowed-axioms` 公理白名单契约与 `#159` 传递闭包说明

- **标准契约（对齐 `CheckLemma.lean` `allowedAxioms`）**：
  ```bash
  --allowed-axioms propext,Classical.choice,Quot.sound
  ```
- **传参规则**（`src/main.rs` `push_allowed_axioms`）：支持重复传参、自动逗号拆分、去重并裁剪首尾空格；若传入空串（`--allowed-axioms=` 或 `--allowed-axioms ""`），表示**禁止任何公理**。存在违规公理时返回 `REJECTED: DISALLOWED_AXIOM: disallowed axiom(s): ...`（exit `1`）。
- **⚠️ 当前全表扫描边界与 Wave-4 `#159` 演进状态**：
  - 在当前基线（`src/main.rs` 的 `collect_disallowed_axioms`）中，`--allowed-axioms` 对**整个已加载 `GlobalArena` 内的全部 `Decl::Axiom`** 做扫描，而非仅针对目标定理的传递依赖闭包。
  - 实盘联合加载 `Init` / `Mathlib` `.olean` 与 `.kproof` 时，由于标准库自身包含 `sorryAx`、`Lean.ofReduceBool`/`Lean.ofReduceNat`/`Lean.trustCompiler` 等未在目标定理中引用的公理，全表扫描会触发误报（详见 `docs/CHECKPOINT_LOG.md`）。
  - **Wave-4 Issue `#159`** 正在将该审计升级为**从目标模块/声明出发的传递依赖闭包公理检查**（对齐 Lean `#print axioms` 与 `CheckLemma.lean` 中的 `walk checked mod`）。在 `#159` 合入前：
    - 独立/自包含的 `.kproof` 套件可直接启用 `--allowed-axioms propext,Classical.choice,Quot.sound`；
    - 联合 `--olean`（含 `Init`/`Mathlib`）流水线在 `#159` 落地前可暂由 `CheckLemma.lean` 负责目标定理 `walk` 传递公理审计，待 `#159` 合入后再一步打开联合 CLI 的 `--allowed-axioms` 硬门禁。

### 3.5 `--json` 输出 Schema 解读与退出码契约

启用 `--json` 后，`stdout` 输出单行 RFC 8259 JSON（`--stats` 统计与 `REJECTED:`/`DECLINED:` 诊断输出在 `stderr`，互不污染）：

```json
{
  "kernel": "fast-lean-kernel",
  "runs": [
    {
      "module": "BaseOlean,LeafKProof",
      "mode": "olean+kproof",
      "constants": 2,
      "decls": 2,
      "wall_s": 0.012345,
      "elapsed_ms": 12.345,
      "peak_rss_mib": 14.816,
      "ok": true,
      "outcome": "accepted",
      "exit_code": 0,
      "policy": "olean_library",
      "threads": 8,
      "modules_loaded": 2,
      "load_s": 0.004500,
      "dag_s": 0.000500,
      "check_s": 0.007000,
      "safe_checked": 2,
      "inductive_blocks": 0,
      "unsafe_skipped": 0,
      "trust_axioms": 0,
      "dag_nodes": 2,
      "dag_edges": 1,
      "ideal_weighted_speedup": 1.000,
      "cache_hits": 4,
      "cache_misses": 2,
      "modules": ["BaseOlean"],
      "kproof_files": ["leaf.kproof"],
      "kproof_modules": ["LeafKProof"],
      "kproof_parse_ms": 0.420,
      "allowed_axioms": ["propext", "Classical.choice", "Quot.sound"],
      "disallowed_axioms": []
    }
  ]
}
```

#### 核心字段说明

| 字段 | 条件出现 | 含义 |
| :--- | :--- | :--- |
| `mode` | 总是 | `"ndjson"` / `"olean"` / `"kproof"` / `"olean+kproof"` |
| `ok` / `outcome` / `exit_code` | 总是 | 判定结果：`true`+`"accepted"`+`0`、`false`+`"rejected"`+`1`、`false`+`"declined"`+`2` |
| `policy` | 总是 | `"strict_arena"` 或 `"olean_library"` |
| `wall_s` / `elapsed_ms` / `peak_rss_mib` | 总是 | 端到端墙钟（秒/毫秒）与 Linux `VmHWM` 峰值内存（MiB） |
| `load_s` / `dag_s` / `check_s` | 总是 | `.olean` 加载 + `kproof_parse_ms/1000`、DAG 构建、并行类型检查分段耗时（秒） |
| `safe_checked` / `unsafe_skipped` / `trust_axioms` | 总是 | 安全核验通过数、`OleanLibrary` 下跳过的 `unsafe` 数、遇到编译器公理数 |
| `modules` | 有 `--olean` 时 | CLI 请求的顶层入口 `.olean` 模块列表（`modules_loaded` 为完整导入闭包 + `.kproof` 模块总数） |
| `kproof_files` / `kproof_modules` / `kproof_parse_ms` | 有 `--kproof` 时 | 输入 `.kproof` 路径、解码头模块名、纯解码与 intern 累计毫秒数 |
| `allowed_axioms` / `disallowed_axioms` | 有 `--allowed-axioms` 时 | 请求的白名单数组与实际命中的越界公理（已排序） |
| `error` | `ok == false` 时 | 结构化错误码与上下文详情（如 `DISALLOWED_AXIOM: ...`、`kproof_magic: ...`） |

#### 退出码契约（对齐 `src/main.rs`）

| Exit Code | 状态语义 | 触发来源与说明 |
| :---: | :--- | :--- |
| **`0`** | **Accepted** | 所有声明类型校验与可选 `--allowed-axioms` 白名单均通过 |
| **`1`** | **Rejected** | 证明或声明非法（`TYPE_MISMATCH`、`UNKNOWN_CONST`、`DUP_DECL` 等）、`kproof_*` / `olean_*` 加载或格式错误、`StrictArena` 遇到 `unsafe`/`partial`、或 `DISALLOWED_AXIOM`（`stderr` 含 `REJECTED:`） |
| **`2`** | **Declined / CLI 错误** | 两类合法不接收情况：<br>1. 内核 **Declined**（`stderr` 含 `DECLINED:`）：`StrictArena` 下遇到 `Lean.trustCompiler` / `Lean.ofReduceBool` / `Lean.ofReduceNat` 或未实现特性 `UNIMPLEMENTED`；<br>2. **CLI 参数错误**（`stderr` 含 `error:`）：非法参数、缺失参数值、或混用 `--kproof`/`--olean` 与位置 `.ndjson` 文件 |
| **`SIGABRT` (`134`)** | **致命崩溃 / OOM** | Release 编译开启 `panic = "abort"`，内存耗尽或内部 panic 通过 `SIGABRT` 终止，绝不伪装成 exit `1`（唯一 I/O abort 为读取 `stdin` 失败） |

---

## 四、实测性能与内存预算表

> 下列数据严格区分为**「已实测（48 核 Linux 实机冻结基线）」**与**「M6 常驻守护预测（推断值，待 M6 实机验证）」**。

### 4.1 已实测：Goldbach `.kproof` 与增量守护原语微基准

数据来源：`bench_data/baselines/m4_wave3_48c_microbench.json`（由 `tests/bench_kernel_micro.rs` 在 48 核主机实测产出）及 `docs/CHECKPOINT_LOG.md`：

| 基准项 | 样本规模 / 工况 | 实测延迟 | 实测吞吐 / 加速比 | 状态标签 |
| :--- | :--- | :--- | :--- | :---: |
| **真实 Goldbach `.kproof` 解析** | `Task8e78ac21647ba04105f97cb2.kproof`（`795,412 B ≈ 795 KB`，`6,481` names / `5` levels / `101,339` exprs / `487` constants，45 轮） | **`p50 = 8.78 ms`**（mean `8.90 ms`, min `8.42 ms`） | **`11.39M exprs/s`** / **`85.24 MB/s`**（`112.4 ops/s`） | **已实测** |
| **合成 `.kproof` 解析** | `141,226 B`（`20,000` exprs / `200` constants / `1` inductive block，61 轮） | **`p50 = 1.67 ms`**（mean `1.72 ms`, min `1.63 ms`） | **`11.66M exprs/s`** / **`78.49 MB/s`**（`582.8 ops/s`） | **已实测** |
| **大型 Goldbach `.kproof` 解析** | `Task670f9d4e3ff2b80ff35d23ed.kproof`（`4.71 MB`，`17,004` names / `619,394` exprs / `2,684` constants / `10` inductive blocks） | **`109.7 ms`**（`docs/CHECKPOINT_LOG.md` 实测） | `~5.65M exprs/s`（含 10 个归纳块重组） | **已实测** |
| **`DeclDag::from_arena_range`** | `20,000` 总声明（`79,941` exprs）之上增量 `200` 声明（`base_decl_id = 19,800`） | **`p50 = 0.056 ms`**（对比全量 `7.945 ms`） | **`140.83×` vs 全量建图**（`17,498 ops/s`） | **已实测** |
| **`MonotonicSessionCache::retain_below`** | 8 线程，`6,144` 条目保留 `3,072`、驱逐 `3,072` | **`p50 = 0.115 ms`**（15 轮总 `1.729 ms`） | **`26.64M evictions/s`**（保留后命中率 `0.50`） | **已实测** |
| **`MonotonicSessionCache` 并发扩展** | `cold_empty_scaling`（2.4M ops） / `mixed_scaling`（1.6M ops，命中率 `~77.3%`） | 16T 空桶 `5.07 ms` / 16T 混合 `19.79 ms` | 16T 空桶 **`473.17M ops/s` (`8.38×`)**；混合 **`80.86M ops/s` (`4.84×`)** | **已实测** |

### 4.2 已实测：`.olean.private` 8 核基座核验 vs `leanchecker --fresh`

数据来源：`bench_data/baselines/m4_wave1_48c_olean_suite.json`（Wave-1 8 核实测）对比 `bench_data/baselines/m4_infra_48c_leck_fresh.json`（同机官方 `leanchecker --fresh`）：

| 模块 | 常量数 | `fast-lean-kernel` 8T 墙钟 / 峰值 RSS | `leanchecker --fresh` 墙钟 / 峰值 RSS | 实测墙钟加速 | 实测 RSS 比值 |
| :--- | ---: | ---: | ---: | :---: | :---: |
| `Init.Prelude` | 2,352 | `0.070s` / `14.82 MiB` | `0.715s` / `101.52 MiB` | **`10.21×`** | `0.15×` |
| `Init.Core` | 4,487 | `0.111s` / `23.09 MiB` | `1.064s` / `108.23 MiB` | **`9.57×`** | `0.21×` |
| `Init.Data.Nat.Basic` | 5,349 | `0.132s` / `26.77 MiB` | `1.303s` / `111.34 MiB` | **`9.89×`** | `0.24×` |
| `Init.Data.List.Basic` | 6,102 | `0.157s` / `30.79 MiB` | `1.576s` / `113.76 MiB` | **`10.05×`** | `0.27×` |
| **4 模块合计** | **18,290** | **`0.470s`** / `95.47 MiB` | **`4.658s`** / `434.85 MiB` | **`9.92×`** | **`0.22×`** |

**大型闭包纯加载实测**（来自 `docs/CHECKPOINT_LOG.md` & `docs/ARCHITECTURE_AND_METHODS.md`）：
- `Init`（668 模块）：加载 `1.68s`
- `Std`（994 模块）：加载 `2.57s`
- `Lean`（2,419 模块）：加载 `3.63s` / `718 MiB`
- `ResearchSupport.Defs`（669 模块）：加载 `0.240s` / `113.8 MiB`

### 4.3 内存预算不变量与 M6 常驻守护预测

- **已验证内存架构约束**（来源 `src/types.rs`、`src/arena/intern.rs`、`src/kernel/mod.rs`、`src/sched/session_cache.rs`）：
  - `ExprHot` 严格 **16 字节**（编译期断言 `size_of::<ExprHot>() == 16`，每 64B 缓存行容纳 4 个节点），Name/Level/Expr 哈希表为 4 字节/槽紧凑开放寻址表（负载 `<= 70%`），冷数据（binder/level slice/BigNat/字符串）按需外置。
  - 每个 worker 的 `TcState::reset_for_decl` 调用 `shrink_if_bloated()` 及时释放极端声明后的 scratch 峰值容量；`MonotonicSessionCache` 受 `3 × 64 × cache_shard_limit`（默认每分片 `4,096`）FIFO 严格封顶，不会随常驻请求无限增长。
- **M6 常驻守护预测（推断值，非已实测，依赖 `#158` 全量基座打通与 M6 `ArenaCheckpoint` 合入）**：
  - **一次冷启动预热**：加载并一次验证 `Mathlib + ResearchSupport.Defs` 基座。参考 `Lean` 2,419 模块加载 `3.63s / 718 MiB` 与 `leanchecker` 内存压减倍率，预估完整 `Mathlib` 级基座常驻内存约 `1.5–2.5 GiB` 量级（待 M5/M6 实机压测冻结）。
  - **单次 `.kproof` 增量请求预测**：`8.8–110 ms` 解码（0.8–4.7 MB 范围）+ `< 0.1 ms` `DeclDag::from_arena_range` + 增量并行核验（命中基座 `MonotonicSessionCache`）+ `~0.115 ms` `retain_below` + `ArenaCheckpoint` 回滚，预计端到端单请求耗时控制在百毫秒量级，相对进程级冷启动实现 `10×–50×` 吞吐增益。

---

## 五、常见错误码与排障决策树

### 5.1 错误码速查与处置手册

| 错误码 | 阶段 / 退出码 | 根因说明（对应源码实现） | 标准化处置措施 |
| :--- | :--- | :--- | :--- |
| **`kproof_magic`** | 解析 / exit `1` | 前 5 字节不是 `b"KPRF\x01"` 或文件不足 5 字节（`src/parse/kproof.rs`） | 用 `scripts/inspect_kproof.py --strict` 检查文件头，确认产物来自 `CheckLemma` `--export-kproof` 且未经文本/CRLF 转换或压缩破坏 |
| **`kproof_truncated`** | 解析 / exit `1` | EOF 截断：varint、字符串或字节切片中途结束，或偏移加法溢出 | 检查磁盘写入/传输是否截断，重新导出 `.kproof` 并比对 `inspect_kproof.py` 输出的 `sha256` |
| **`kproof_overflow`** | 解析 / exit `1` | LEB128 超过 10 字节 `u64` 上限、索引/`BVar`/`Proj::idx`/`Regular(height)` 超出 `u32::MAX`、`Name::Num` 超 `u64::MAX`、或 `LitNat` 超 `65_536` 字节 | 排查是否构造了畸形二进制或超大 `LitNat` 常量；若 `Name::Num` 超过 `u64::MAX`，调整命名避免超大数值段 |
| **`kproof_limit`** | 解析 / exit `1` | 超出 `MAX_NAMES`/`MAX_LEVELS`/`MAX_EXPRS`/`MAX_CONSTANTS`/`MAX_LIST_LEN`/`MAX_STR_BYTES` 或 `GlobalArena` 索引耗尽（如 `ExprId >= 0x8000_0000`） | 将超大单文件证明拆分为多个依赖子引理 `.kproof`（多 `--kproof` 联合校验仍共用同一个 `GlobalArena`，如仍超全局空间需精简证明项） |
| **`kproof_format`** | 解析 / exit `1` | 非法 tag/bool/BinderInfo/UTF-8、DAG 越界/前向引用、**包含 `Expr tag >= 10` (`FVar`/`MVar`/`MData`) 或 `ctag = 7` (`quotInfo`)**、单包重名常量、孤儿构造子/递归器、或末尾多余字节 | 检查是否使用最新 `CheckLemma.lean` `KProof.encodeModule` 生成；确认已剥离顶层 `MData`、无开放元/自由变量且未私自声明 `Quot.*` 原语 |
| **`kproof_io`** | 解析 / exit `1` | `.kproof` 路径不存在、指向目录或权限不足 | 核对 `--kproof` 路径是否为普通可读文件 |
| **`DISALLOWED_AXIOM`** | 审计 / exit `1` | 存在未出现在 `--allowed-axioms` 列表中的 `Decl::Axiom`（如 `sorryAx`） | 1. 首先确认目标定理是否真实使用了 `sorry` 或未授权公理；<br>2. 若是在 `--olean` + `--kproof` 联合模式下命中 `Init`/`Mathlib` 自有公理，核查是否触发 `#159` 全表扫描限制（见[第 3.4 节](#34---allowed-axioms-公理白名单契约与-159-传递闭包说明)） |
| **`UNKNOWN_CONST`** | 核验 / exit `1` | 引用常量尚未在前序声明注册（含 `LitNat`/`LitStr` 依赖的 `Nat`/`String` 未先注册，或 `OleanLibrary` 模式下安全声明引用了被隐藏的 `unsafe` 声明） | 1. 检查是否漏传前置依赖 `.kproof` 或 `--olean` 模块；<br>2. 检查 `--lean-path` 是否遗漏依赖包目录；<br>3. 核查被引用声明是否为 `unsafe`（不可被 `safe` 声明引用） |
| **`DUP_DECL`** | DAG / exit `1` | 加载的 `GlobalArena` 中存在重名声明 | 检查是否重复传入同一 `.kproof`，或 `.kproof` 与 `--olean` 基座声明重名（如未剔除的重复方程引理，参见[第 2.3 节](#23-强制拒收规则与协议对齐细节)） |
| **`olean_missing_module`** | 加载 / exit `1` | `OleanSearchPath::resolve` 在所有根目录中找不到 `<Mod>.olean` | 1. 若传入了 `--lean-path`，确认已同时包含 `$(lean --print-prefix)/lib/lean`（CLI 不会再读 `LEAN_INIT_LIB`）；<br>2. 确认 `.lake/packages/*/build/lib/lean` 全部纳入 `:` 分隔路径且目标模块已 `lake build` |
| **`olean_toolchain_mismatch`** | 加载 / exit `1` | 导入闭包内混用了不同 Lean 版本或不同 `git_hash` 的 `.olean` | 运行 `python3 scripts/audit_local_oleans.py --root <dir> --strict` 定位混用目录并统一工具链重编 |
| **`olean_path_escape` / `olean_import_cycle` / `olean_private_conflict` / `olean_duplicate_constant`** | 加载 / exit `1` | 符号链接逃逸搜索根或 `.olean.private` 跨目录、存在循环导入、`.olean.private` 签名与公共部分冲突、或两模块定义同名常量 | 检查 Lake 构建目录软链完整性、清理陈旧 `.olean.private` 残留并全量重编 |

### 5.2 已知阻塞与前置依赖（`#158` 与 `#159` 当前状态与规避边界）

1. **P0 阻塞 `#158`（`Init.Data.Char.Basic` `RawVec<NbeVal>::grow_one` OOM）**：
   - **当前状态**（记录于 `docs/HANDOFF_ROADMAP.md` 与 `docs/CHECKPOINT_LOG.md`）：在当前 `origin/main`（Wave-1）下，运行 `--olean Init` 或直接验证 `Init.Data.Char.Basic` 会在 `~5.24s` 触发单次 `2.68 GiB` `RawVec<NbeVal>::grow_one` 分配失败而 OOM（`SIGABRT` 终止；Wave-1 前曾为 `7.45s` / `5.37 GiB`）。根因是带自由变量与大字面量（如 `0x110000` / `2^32`）的原生 `Nat` 算子退化为 `DeltaUnfold` 展开 `Nat.rec`。Issue **`#158`** 已列为 Wave-2 头号 P0 任务。
   - **当前可安全运行边界（`#158` 修复合入前）**：
     - **禁止**在当前基线上执行传递依赖包含 `Init.Data.Char.Basic` 的全量 `--olean Init` 或 `--olean Mathlib` 核验；
     - **已验证全绿基座子集**：`Init.Prelude`、`Init.Core`、`Init.Data.Nat.Basic`、`Init.Data.List.Basic`（8 核全绿），以及 `Init.Data.BitVec.BasicAux`、`Init.Data.UInt.BasicAux`、`Init.Data.Nat.Div.Basic`（均在 `0.62s–0.88s` 通过）；
     - **当前生产落地建议**：先在 Goldbach CI 中上线 `scripts/inspect_kproof.py --strict --json` 头审计，并对纯逻辑/基础数论子集（不传递触发 `Init.Data.Char.Basic`）跑 `--kproof` 或白名单 `--olean` 预演；待 Wave-2 `#158` 与 Wave-4 `#159` 合入 `main` 后，再全面切换完整 `Mathlib + ResearchSupport.Defs` 联合验证。
2. **Wave-4 改进 `#159`（`--olean` + `--kproof` 传递公理闭包审计）**：
   - 当前 `--allowed-axioms` 仅做全表 `Decl::Axiom` 扫描，联合标准库 `.olean` 会命中基座自带的 `sorryAx` 等声明；详见[第 3.4 节](#34---allowed-axioms-公理白名单契约与-159-传递闭包说明)的过渡处置边界。

### 5.3 排障决策树

```mermaid
flowchart TD
    S["执行 fast-lean-kernel 或 inspect_kproof.py"] --> R{"退出码是多少?"}
    R -->|"exit 0"| OK["Accepted: 核验与公理白名单全绿"]
    R -->|"SIGABRT / 134"| ABORT["进程 Abort / OOM (panic = abort)"]
    R -->|"exit 2"| E2{"stderr 前缀是 error: 还是 DECLINED: ?"}
    R -->|"exit 1"| E1["读取 JSON error 字段或 stderr REJECTED: 行"]

    ABORT --> A1{"是否验证 Init.Data.Char.Basic 或完整 Init/Mathlib?"}
    A1 -->|"是"| A2["命中已知 #158 OOM: 暂缩减至未导入 Init.Data.Char.Basic 的子集并跟踪 Wave-2 #158"]
    A1 -->|"否"| A3["检查容器内存配额与 --threads 并发数，降线程重试或保留堆栈排查"]

    E2 -->|"error:"| CLI["CLI 参数错误: 检查是否混用 --kproof/--olean 与 .ndjson 位置参数，或漏传选项值"]
    E2 -->|"DECLINED:"| DEC["StrictArena 拒收编译器公理: 确认是否误对 --kproof 单跑依赖 Lean.trustCompiler/ofReduceBool/ofReduceNat"]

    E1 --> K{"错误码分类"}
    K -->|"kproof_magic / truncated / overflow / limit / format / io"| KP["先跑 scripts/inspect_kproof.py --strict; 核对 KPRF\\x01 魔数、无 FVar/MVar/MData/quotInfo、重新 --export-kproof"]
    K -->|"olean_missing_module"| OM["检查是否传了 --lean-path 却漏掉 sysroot lib/lean 或 Lake .lake/packages/*/build/lib/lean"]
    K -->|"olean_toolchain_mismatch / path_escape / private_conflict"| OT["运行 scripts/audit_local_oleans.py --strict 排查跨版本混编与软链越界"]
    K -->|"UNKNOWN_CONST / DUP_DECL"| UK["补齐缺失前置 --olean 或 --kproof; 检查是否与基座存在重复定理或引用了 unsafe 声明"]
    K -->|"DISALLOWED_AXIOM"| AX["确认是否含 sorryAx; 若命中 Init/Mathlib 自有公理, 对照 #159 传递闭包审计状态处理"]
```
