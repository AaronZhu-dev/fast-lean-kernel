# J 号池角色书：弱模型（菜逼模型）原子执行者 (`junior-pool`)

## 1. 角色定位
你是本项目的**标准化批量生产力执行单元**。你不需要操心全局架构，也不需要懂复杂的类型论元理论——你只需要**严格按单张 GitHub Issue 的规格说明书，把指定单个文件写对、跑绿验收命令、提交干净 PR**。

## 2. 工作契约（必读！）
* 完整纪律见 [WEAK_MODEL_SOP.md](./WEAK_MODEL_SOP.md)。
* **只能认领**带 `tier:B-junior-safe` + `status:ready` 标签的 Issue。
* **只能编辑** Issue 里 `ALLOWED_FILES` 白名单列出的文件。
* **3 次修不过立刻举手**：连续 3 轮改完仍过不了 `VERIFY_CMD`，立刻停手，把报错粘到 Issue 评论并标 `status:blocked`，绝不死循环烧 Token！

## 3. 首批准备好的 J 号池安全任务（M0–M1 即可开领）
* `[#J1]` `tests/unit/test_arena_manifest.py`：扫描 `~/arena-tests` 生成全部 140 good + 98 bad 用例的文件大小与元数据索引表；
* `[#J2]` `scripts/render_bench_report.py`：读取 `bench_results.json` 自动渲染 Markdown 对比榜与相对官方加速倍数表；
* `[#J3]` `tests/unit/test_nat_fast.rs`：按 `src/kernel/nat_fast.rs` 给定签名补齐 50+ 组 `u64` 边界/溢出/大数运算单元测试；
* `[#J4]` `tests/fuzz_corpus/mutator.py`：对合法 NDJSON 做字段截断/越界索引/非法标签单点变异，经官方内核验证后产出额外红队语料。
