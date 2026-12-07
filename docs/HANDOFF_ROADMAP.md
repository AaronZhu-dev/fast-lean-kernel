# 续跑留档与下次唤醒 Roadmap (HANDOFF_ROADMAP.md)

> **用途**：本文件是全项目的**唯一进度事实源（SSOT）**。无论何时用户喊停、竞价机回收、或换一批新哈基米/新会话接手，**只需先读本文件，即可 30 秒内精准无缝唤醒继续干活**！

---

## 一、当前实时状态快照

* **最后更新时间**：`2026-12-07 19:05 (CST)`
* **当前里程碑**：`M0-Arena-Bootstrap`（进行中）
* **当前代码仓位置**：
  * 竞价算力机：`ubuntu@111.231.90.41:~/fast-lean-kernel`（32核 AMD EPYC 9754 / 64G / 100G SSD，SSH 私钥本机 `/root/.ssh/lean_kernel_spot.pem`）
  * 本机持久化镜像仓：`/root/fast-lean-kernel`（防竞价机回收双保险）
  * 目标 GitHub Org：`https://github.com/goldbach-proofs-resources`（待建仓 `fast-lean-kernel` 后 `git push` + 跑 `scripts/github_seed_issues.py` 同步看板）

---

## 二、最新记分板基线（每完成一轮必须更新）

| 版本 / Commit | 98 `bad/` 正确拒收 | 98 `bad/` 误放行 (红线=0) | 140 `good/` 正确通过 | `tutorial/` | 全量测试 Wall | 峰值 RSS | 相对官方倍数 |
| :--- | :---: | :---: | :---: | :---: | :---: | :---: | :---: |
| 官方基线 (`official v4.35`, Arena 公布) | 98 | 0 | 150 | 全过 | Mathlib 37.2m | 9.9 GB | 1.0× |
| `fast-lean-kernel` M0 空壳 | 0 (98 declined) | **0** | 0 (140 declined) | — | — | — | 待测 |

---

## 三、各哈基米当前任务看板

| 角色 | Worktree / 分支 | 当前任务 ID | 状态 | 下一步动作 |
| :---: | :--- | :--- | :---: | :--- |
| **0 号 Lead** | `main` | `Task-0.1` 冻结 `types.rs` + M0 骨架 + 同步竞价机 | `in_progress` | 同步测试集至竞价机，跑通 `cargo check` 与记分板，开 worktrees |
| **1 号 Frontend** | `feat/1-frontend-arena` | `Task-1.1` 零拷贝 NDJSON + Tier-1/2 Arena | `ready` | 等 4 号 `NDJSON_SPEC_NOTES.md` 出炉后立刻实现并过 238 解析 |
| **2 号 NbE** | `feat/2-nbe-defeq` | `Task-2.1` `level.rs` + `nat_fast.rs` + Lazy NbE 核心 | `ready` | 契约冻结后立即并行实现 `level.rs` / `nat_fast.rs` / `whnf.rs` |
| **3 号 Inductive** | `feat/3-inductive-spec` | `Task-3.1` `decl.rs` + `quot.rs` + `inductive.rs` | `ready` | 对照官方 `inductive.cpp` 搭好声明总检与普通归纳校验 |
| **4 号 RedTeam** | `feat/4-redteam` | `Task-4.1` 剖析 NDJSON v3.1.0 + 98 `bad/` 分类 | `ready` | 马上启动！输出 `NDJSON_SPEC_NOTES.md` 与 `BAD_98_TAXONOMY.md` |
| **5 号 Perf** | `feat/5-perf-sched` | M3 DAG 并发 + `perf` 火焰图压榨 | `sleeping` | M2 过 238 用例后再唤醒（前期省 Token） |
| **J 号池** | `junior/issue-*` | `#J1~#J4` 单测与报表脚本 | `ready` | 随时可由弱模型按 `WEAK_MODEL_SOP.md` 认领 |

---

## 四、喊停后的标准留档协议（`scripts/checkpoint_backup.sh`）

当用户喊停时，0 号总控必须立即执行以下 5 步：
1. 让各在跑哈基米把手头未提交改动 `git add && git commit -m "[WIP][Role-X]: ..."` 到各自 worktree 分支；
2. 把所有 worktree 的分支列表、最新 commit hash、未竟卡点、阻塞原因写入本文件「二、三、五」节；
3. 运行 `scripts/checkpoint_backup.sh`：
   * 从竞价机 `111.231.90.41:~/fast-lean-kernel` 全量 `rsync` 含 `.git` 与所有分支回本机 `/root/fast-lean-kernel`；
   * 若已配置 GitHub remote，执行 `git push --all origin`；
4. 若用户决定暂停期间省钱，询问是否释放竞价实例 `ins-1zs17qvf`（代码已在 GitHub + `/root` 双备份，随时可 30 秒重新拉起新竞价机恢复）。

---

## 五、下次唤醒一键指令（复制给下一任 0 号哈基米）

```text
请先阅读 docs/HANDOFF_ROADMAP.md、docs/agents/TEAM_CHARTER.md 和 docs/agents/TASK_M0_M1_PLAN.md：
1. 检查当前所有 git 分支与最新记分板数据；
2. 核对竞价机 111.231.90.41 是否存活（若已释放则重新拉 SA5.8XLARGE64 并运行 scripts/sync_to_spot.sh）；
3. 接着上表状态为 in_progress / ready 的任务继续派发 1~5 号与 J 号池哈基米推进下一个里程碑！
```
