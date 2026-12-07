## 关联 Issue 与角色
- Fixes #
- 提交角色：`agent:X-...` | 安全等级：`tier:S` / `tier:A` / `tier:B`

## 变更范围自检 (`git diff --stat`)
- [ ] 所有改动均位于本角色独占目录 / Issue `ALLOWED_FILES` 白名单内
- [ ] 未引入 `serde`/`serde_json` 或未经批准的新依赖
- [ ] 未泄露任何 AK/SK、私钥或敏感凭据

## 验收与性能实测
- [ ] `cargo test` 全绿
- [ ] `98/98 bad` 误放行 = **0**
- [ ] 性能实测（Tier-A/S 必填）：Wall Time / Instructions / Max RSS 对比基线数据
