#!/usr/bin/env python3
"""Seed GitHub Labels, Milestones, and M0-M2 Issues into goldbach-proofs-resources/<repo>.
Requires env var GITHUB_TOKEN with repo scope.
Usage:
  GITHUB_TOKEN=ghp_xxx python3 scripts/github_seed_issues.py goldbach-proofs-resources/fast-lean-kernel
"""
import http.client
import json
import os
import re
import sys

GITHUB_API_HOST = "api.github.com"
REPO_SLUG_RE = re.compile(r"^[A-Za-z0-9_.-]+/[A-Za-z0-9_.-]+$")

LABELS = [
    ("tier:S-critical", "b60205", "高危核心内核任务，严禁弱模型认领"),
    ("tier:A-system", "d93f0b", "强契约系统模块任务"),
    ("tier:B-junior-safe", "0e8a16", "菜逼模型友好：单文件+强单测+白名单安全任务"),
    ("agent:0-lead", "5319e7", "0号总控与集成官"),
    ("agent:1-frontend", "1d76db", "1号底座与双前端哈基米"),
    ("agent:2-nbe", "0052cc", "2号Lazy NbE与DefEq哈基米"),
    ("agent:3-inductive", "006b75", "3号归纳类型攻坚哈基米"),
    ("agent:4-redteam", "e99695", "4号红队破壁与规格考古哈基米"),
    ("agent:5-perf", "fbca04", "5号并发调度与性能赛马哈基米"),
    ("agent:junior-pool", "c2e0c6", "J号池弱模型任务"),
    ("status:ready", "0e8a16", "契约就绪可认领"),
    ("status:in-progress", "fbca04", "执行中"),
    ("status:blocked", "d93f0b", "受阻待0号介入"),
    ("status:needs-redteam", "b60205", "待4号红队审计"),
    ("bug:soundness", "b60205", "P0内核健全性误放行漏洞"),
]

MILESTONES = [
    ("M0-Arena-Bootstrap", "环境初始化、238官方测试集、冻结契约与自动化记分板"),
    ("M1-Core-Prototype", "零拷贝NDJSON + Tier-1/2 Arena + Level + Lazy NbE核心，过tutorial/"),
    ("M2-Demo1-238-Tests", "完整Inductive/Nested/Quot/Eta/K-like，98 bad 0误放行 + 140 good全过"),
    ("M3-Demo2-Mathlib-Olean", "32核DAG并发 + 单调会话缓存 + 直读.olean前端，原地PK官方leck"),
    ("M4-Top3-Race", "多路性能赛马 + 深度红队Fuzz，冲击arena.lean-lang.org Top 1-3"),
]

ISSUES = [
    ("[Role-4][M0] 剖析 lean4export NDJSON v3.1.0 真实协议与 98 bad/ 攻击面分类",
     ["tier:S-critical", "agent:4-redteam", "status:in-progress"], "M0-Arena-Bootstrap",
     "独占文件：`docs/agents/NDJSON_SPEC_NOTES.md`, `docs/audits/BAD_98_TAXONOMY.md`。禁止修改 `src/**`。"),
    ("[Role-1][M1] 实现零拷贝 NDJSON v3.1.0 流式解析器与 Tier-1 16B 热冷 Arena",
     ["tier:A-system", "agent:1-frontend", "status:ready"], "M1-Core-Prototype",
     "独占文件：`src/parse/ndjson.rs`, `src/arena/intern.rs`, `src/arena/scratch.rs`。严禁引入 serde。验收：238 官方测试 100% 零报错解析。"),
    ("[Role-2][M1] 实现 Universe Level (含 imax 情况分裂) 与 u64 Nat 快路径",
     ["tier:S-critical", "agent:2-nbe", "status:ready"], "M1-Core-Prototype",
     "独占文件：`src/kernel/level.rs`, `src/kernel/nat_fast.rs`。验收：`cargo test --lib kernel::level kernel::nat_fast`。"),
    ("[Role-2][M1-M2] 实现显式栈 Lazy NbE 求值器、infer 与 is_def_eq 判定链",
     ["tier:S-critical", "agent:2-nbe", "status:ready"], "M2-Demo1-238-Tests",
     "独占文件：`src/kernel/whnf.rs`, `src/kernel/infer.rs`, `src/kernel/defeq.rs`。要求：显式堆上栈防爆栈、死参数跳过、Proof Irrel、Lazy Delta、Structure-eta。"),
    ("[Role-3][M1-M2] 实现 Decl 总检、Quot 与 Mutual/Nested Inductive 严格正性校验",
     ["tier:S-critical", "agent:3-inductive", "status:ready"], "M2-Demo1-238-Tests",
     "独占文件：`src/kernel/decl.rs`, `src/kernel/quot.rs`, `src/kernel/inductive.rs`。严格对齐 lean4/src/kernel/inductive.cpp，封堵 .proj + nested 漏洞。"),
    ("[Junior][#J1] 编写 Arena 238 测试集索引与体积统计工具",
     ["tier:B-junior-safe", "agent:junior-pool", "status:ready"], "M0-Arena-Bootstrap",
     "ALLOWED_FILES: `scripts/arena_manifest.py`\nVERIFY_CMD: `python3 scripts/arena_manifest.py ~/arena-assets`\n请严格遵守 `docs/agents/WEAK_MODEL_SOP.md`。"),
    ("[Junior][#J2] 编写 Markdown 记分板与相对官方加速比报表渲染器",
     ["tier:B-junior-safe", "agent:junior-pool", "status:ready"], "M1-Core-Prototype",
     "ALLOWED_FILES: `scripts/render_bench_report.py`\nVERIFY_CMD: `python3 scripts/render_bench_report.py --help`\n请严格遵守 `docs/agents/WEAK_MODEL_SOP.md`。"),
    ("[Junior][#J3] 编写 Universe Level & Nat u64/BigUint 边界单测集",
     ["tier:B-junior-safe", "agent:junior-pool", "status:ready"], "M1-Core-Prototype",
     "ALLOWED_FILES: `tests/unit_level_nat.rs`\nVERIFY_CMD: `cargo test --test unit_level_nat`\n请严格遵守 `docs/agents/WEAK_MODEL_SOP.md`。"),
    ("[Role-5][M3] 实现 DAG 依赖就绪多核调度与 32 核 perf 压测框架",
     ["tier:A-system", "agent:5-perf", "status:ready"], "M3-Demo2-Mathlib-Olean",
     "独占文件：`src/sched/**`, `benches/**`。M2 过 238 用例后唤醒。"),
    ("[Role-1][M3] 实现 .olean Compact Region 零拷贝直读前端 (drop-in 替代官方 leck)",
     ["tier:A-system", "agent:1-frontend", "status:ready"], "M3-Demo2-Mathlib-Olean",
     "独占文件：`src/parse/olean.rs`。直接 mmap 读取 ModuleData.constants，跳过 lean4export。"),
]


def parse_repo_slug(raw: str):
    if not REPO_SLUG_RE.fullmatch(raw) or ".." in raw:
        raise ValueError(f"Invalid GitHub repo slug (expected owner/repo): {raw!r}")
    owner, name = raw.split("/", 1)
    return owner, name


def gh_req(token: str, method: str, path: str, body=None):
    if not path.startswith("/repos/") or ".." in path or "//" in path or "@" in path:
        raise ValueError(f"Invalid GitHub API path: {path!r}")
    data = json.dumps(body).encode("utf-8") if body is not None else None
    headers = {
        "Authorization": f"Bearer {token}",
        "Accept": "application/vnd.github+json",
        "Content-Type": "application/json",
        "User-Agent": "fast-lean-kernel-seeder",
        "X-GitHub-Api-Version": "2022-11-28",
    }
    conn = http.client.HTTPSConnection(GITHUB_API_HOST, timeout=15)
    try:
        conn.request(method, path, body=data, headers=headers)
        resp = conn.getresponse()
        raw = resp.read().decode("utf-8", errors="replace")
        if 200 <= resp.status < 300:
            return resp.status, json.loads(raw) if raw else {}
        return resp.status, raw
    finally:
        conn.close()


def main():
    if len(sys.argv) < 2:
        print("Usage: GITHUB_TOKEN=... python3 scripts/github_seed_issues.py org/repo")
        sys.exit(1)
    token = os.environ.get("GITHUB_TOKEN")
    if not token:
        print("Error: GITHUB_TOKEN not set", file=sys.stderr)
        sys.exit(1)
    try:
        owner, repo_name = parse_repo_slug(sys.argv[1])
    except ValueError as e:
        print(f"Error: {e}", file=sys.stderr)
        sys.exit(1)
    base_path = f"/repos/{owner}/{repo_name}"

    for name, color, desc in LABELS:
        st, _ = gh_req(token, "POST", f"{base_path}/labels", {"name": name, "color": color, "description": desc})
        print(f"Label {name}: HTTP {st}")

    ms_map = {}
    st, existing = gh_req(token, "GET", f"{base_path}/milestones?state=all")
    if st == 200:
        for m in existing:
            ms_map[m["title"]] = m["number"]
    for title, desc in MILESTONES:
        if title not in ms_map:
            st, r = gh_req(token, "POST", f"{base_path}/milestones", {"title": title, "description": desc})
            if st in (200, 201):
                ms_map[title] = r["number"]
            print(f"Milestone {title}: HTTP {st}")

    for title, labels, ms, body in ISSUES:
        payload = {"title": title, "labels": labels, "body": body}
        if ms in ms_map:
            payload["milestone"] = ms_map[ms]
        st, r = gh_req(token, "POST", f"{base_path}/issues", payload)
        print(f"Issue {title[:40]}...: HTTP {st}")


if __name__ == "__main__":
    main()
