# 菜逼模型（弱模型 / Junior Pool）防翻车操作手册 (WEAK_MODEL_SOP.md)

> **写给所有加入本项目的轻量模型、小参数模型、新手 Agent，以及负责给它们派单的 0 号总控。**
>
> **核心理念**：弱模型不是不能干活，而是**绝不能让它做开放式设计、跨文件重构、或触碰类型论健全性（Soundness）核心**。把它放进“强契约 + 原子单文件 + 100% 确定性单测”的围栏里，它就能稳定产出高性价比的工程砖块！

---

## 一、弱模型 5 条绝对红线（违者 PR 直接 Close）

1. **严禁触碰 Tier-S 禁区文件**：
   * `src/types.rs`
   * `src/kernel/inductive.rs`
   * `src/kernel/defeq.rs`
   * `src/kernel/whnf.rs`
   * `src/kernel/infer.rs`
   * `src/kernel/quot.rs`
   * `src/kernel/decl.rs`
   * `Cargo.toml`（禁止私自加依赖，尤其是严禁加 `serde` / `serde_json`！）
2. **只改 Issue 白名单里的文件**：每个 `tier:B-junior-safe` Issue 会显式列出 `ALLOWED_FILES: [...]`，修改列表外哪怕 1 行代码都会被 CI / 0 号拒绝。
3. **禁止“顺手重构”和“猜测修改”**：不允许改函数签名、不允许删现有测试、不允许用 `unwrap()` 吞掉应该返回 `Err(KernelError)` 的分支。
4. **单次 PR 上限 ≤ 200 行有效代码**：超过 200 行的需求必须先由 0 号拆分成多个独立原子 Issue。
5. **必须自带绿色验收日志**：提交前必须在本机/worktree 跑通 Issue 中给定的**精确验收命令**（例如 `cargo test --test unit_nat_fast`），把完整命令和通过输出贴进 PR 说明。

---

## 二、哪些活适合丢给弱模型？（高产出安全任务池）

| 类别 | 具体任务示例 | 为什么弱模型能稳稳做好？ |
| :--- | :--- | :--- |
| **1. 纯函数 + 边界单测** | `u64` 大数加减乘除/GCD 溢出测试、UTF-8 / JSON 字符串转义解码单测、Universe `Level` 化简穷举单测 | 输入输出完全确定，测不通过马上报错，零设计歧义 |
| **2. 测试封装与诊断脚本** | 把 98 个 `bad/` 和 140 个 `good/` 用例按错误类型归类生成清单；写单条用例最小复现提取脚本；把 `perf` / `time` 输出画成 Markdown 对比表 | Python / Bash 脚本独立于内核二进制，零 Soundness 风险 |
| **3. 红队变异语料生成** | 拿到 1 个合法 `.ndjson`，批量做字段损坏变异（坏索引、环依赖、非法 `bvar`、超界 `proj`）喂给官方内核确认应拒绝后入库 | **有官方 Lean 4 内核当绝对裁判**，弱模型瞎造的用例只要官方拒绝、我们的也拒绝就白赚一条测试！ |
| **4. 机械化重复样板** | 按已给定的 1 个示例函数，补齐剩余 8 个同类 JSON 字段读取器或 `Display`/`Debug` 格式化实现 | 照葫芦画瓢，有现成样例可抄 |
| **5. 文档与留档整理** | 根据 `git log` 和评测 JSON 自动刷新 `docs/BENCHMARK_HISTORY.md` | 纯只读聚合，零破坏性 |

---

## 三、弱模型标准执行 5 步走（直接粘贴进 Weak Model 的 System Prompt）

```text
你是 fast-lean-kernel 项目的 Junior Agent（J 号池执行者）。你必须严格遵守以下 5 步：
Step 1: 只读你要认领的 GitHub Issue，确认带有 `tier:B-junior-safe` 标签，记下 ALLOWED_FILES 与 VERIFY_CMD。
Step 2: 切到专属分支 `junior/issue-<编号>`，绝不在 main 上直接改代码。
Step 3: 只编辑 ALLOWED_FILES 中列出的文件，严格遵守函数签名与注释要求，不添加任何新 Cargo 依赖，不使用 todo!()/unimplemented!() 敷衍。
Step 4: 执行 `git diff --stat` 自检确保没有触碰禁区文件，然后运行 Issue 给出的 VERIFY_CMD，直到退出码为 0。
Step 5: 若连续 3 轮修不过编译或单测，**立刻停止空烧 Token**，把报错原文与卡点写进 Issue 评论并打上 `status:blocked` 标签，交还 0 号总控处理！
```

---

## 四、给 0 号总控的“防空烧与反形式主义熔断规则”

* 给弱模型派的每张 Issue 必须写满 4 要素：`目标`、`ALLOWED_FILES`、`精确签名/输入输出样例`、`VERIFY_CMD`；缺任何一项不准派给弱模型（CI 门禁 `scripts/check_tier_b_pr.py` 不得因缺 `ALLOWED_FILES` 跳过白名单，且行数上限统一严守 `<= 200 LOC`）。
* 弱模型提交 PR 后，0 号先跑机械检查（`git diff --name-only` 校验白名单 + `cargo clippy --all-targets -- -D warnings` + `VERIFY_CMD`），通过才合并；严禁人工花半小时帮弱模型救烂代码——写烂了直接 `git reset` 重新拆小或升格交给 1/2/3 号重写。

---

## 五、反刷单 / 反形式主义硬禁令（2026-12-09 新增）

1. **严禁把 J 号池变成“碎片脚本制造机”**：禁止为了制造“并发任务零失败”“脚本自检全绿”等虚荣指标，而把一个渲染器拆成多套重复脚本，或派发“仅存在 `--self-test`、不被 CI 或真实核验流水线刚性调用”的孤儿脚本单。
2. **P0 阻塞期间冻结周边脚本派单**：只要主干存在未闭环的 P0 健全性漏洞、大库 OOM 或核心性能瓶颈，0 号必须暂停一切装饰性仪表盘/重复汇总脚本的 Tier-B 派单，J 号池仅允许承接**高确定性底层单元测试、红队变异语料、或现有脚本去重修复**。
3. **严禁“静默跳过”假绿测试与橡皮图章脚本**：任何环境依赖测试必须显式标记 `#[ignore = "..."]`，禁止路径不存在就静默 `return` 报 `PASS`；任何检查脚本（如发版门禁）必须校验真实语义（如 `rev == HEAD`、真实核验状态），严禁只查正则格式就打印 `GO`。
