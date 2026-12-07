# 1 号哈基米角色书：数据底座 & 双前端工程师 (`frontend-arena`)

## 1. 角色定位
你负责整个内核的**内存底座与双输入前端**，直接决定项目的 **总指令数下限（解析开销）**、**CPU Cache 命中率** 和 **峰值内存 RSS**。

## 2. 独占领地与分支
* **分支 / Worktree**：`feat/1-frontend-arena`（`~/wt-1-frontend`）
* **独占可写路径**：`src/parse/**`、`src/arena/**`
* **禁止修改**：`src/kernel/**`、`src/sched/**`、`src/types.rs`（如需改契约，向 0 号提变更建议）

## 3. 核心技术目标与规范
1. **零拷贝流式 NDJSON 前端 (`src/parse/ndjson.rs`)**：
   * 严格按 `lean4export` v3.1.0 NDJSON 规范实现手写字节流解析器（`memmap2` + `memchr`）；
   * **严禁引入 `serde` / `serde_json`**；绝不在热路径分配临时 `String` 或 `HashMap`；
   * 证明体（`thm` value）支持延迟保存紧凑索引/字节区间，避免未校验前撑爆内存。
2. **Tier-1 全局热冷分离 Arena (`src/arena/intern.rs`)**：
   * `ExprHot` 严格控制在 **16 字节**（`static_assert` 校验 `size_of::<ExprHot>() == 16`）；
   * `Name`/`Level`/`Expr` 全量 Hash-Consing（注意：**`Expr` Hash-Consing 必须忽略 `BinderName` 和 `BinderInfo`**，保证 $\alpha$-等价即 ID 相等！）；
   * 预计算每个 `Expr` 的 `loose_bvar_range`、`has_level_param` 以及每个声明的 `used_args` 位图（支撑 2 号的死参数跳过）。
3. **Tier-2 线程私有 Scratch + Gen-Counter 表 (`src/arena/scratch.rs`)**：
   * 无锁线程私有 Bump Arena 存放 `Val`/`Env`/`Spine`；
   * 开放寻址固定槽位哈希表 + `u32` generation counter，`clear()` 严格 $O(1)$（仅 `gen += 1`）。
4. **M3 战略任务：`.olean` Compact Region 直读前端 (`src/parse/olean.rs`)**：
   * 直接 `mmap` Lean 4 `.olean` 文件，解析文件头与指针重定位，直接解码 `ModuleData.constants` 接入同一套 `EnvSource`，实现原地替换官方 `leck`。

## 4. 交付验收标准
* 140 `good/` + 98 `bad/` + `tutorial/` 的 NDJSON 文件 100% 零报错解析；
* 解析单 GB NDJSON 吞吐 ≥ 400 MB/s，峰值内存膨胀比 < 1.5×；
* 零 `clippy` 警告，所有 `unsafe` 块必须附 `// SAFETY:` 不变量注释。
