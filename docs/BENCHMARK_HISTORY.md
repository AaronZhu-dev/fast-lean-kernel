# `fast-lean-kernel` Benchmark History (SSOT Ledger)

> Canonical data source: `bench_data/history.jsonl`. Every entry is measured on real hardware with `bad.UNSOUND_FALSE_ACCEPT == 0`.

## Arena 238 & `.olean.private` Milestone Ledger

| Timestamp (UTC) | Label | Commit | Host | Arena 238 (`bad`/`unsound`/`good`) | Arena Wall | `p50` / `p90` | `Init.Prelude` (8T vs `leck --fresh`) | `Init.Core` (8T vs `leck --fresh`) |
| :--- | :--- | :---: | :--- | :---: | ---: | :---: | :---: | :---: |
| `2026-12-08T03:15:00Z` | `M3-Demo2-48c-baseline` | `93dcc35` | `48c-linux-x86_64` | `98 / 0 / 140` ✅ | `60.04s` | `5.04ms / 1042.7ms` | `0.109s` vs `0.72s` (**6.61×**) | `0.176s` vs `1.05s` (**5.97×**) |
| `2026-12-08T04:11:12Z` | `M4-Infra-Flywheel-48c` | `cedc9a1` | `dm-xbqssddl-2707150-5f9569556d-57mpw` | `98 / 0 / 140` ✅ | `62.53s` | `4.89ms / 1222.0ms` | — | — |
| `2026-12-08T06:31:01Z` | `M4-Wave1-48c` | `a3d5954` | `dm-xbqssddl-2707150-5f9569556d-57mpw` | `98 / 0 / 140` ✅ | `62.60s` | `2.15ms / 180.9ms` | — | — |
| `2026-12-08T10:30:13Z` | `M4-Wave2a-48c` | `96990a9` | `48c-linux-x86_64` | `98 / 0 / 140` ✅ | `26.46s` | `2.33ms / 28.7ms` | `0.068s` vs `0.715s` (**10.51×**) | `0.112s` vs `1.064s` (**9.50×**) |
| `2026-12-08T15:38:32Z` | `M4-Wave2b-32c` | `239e9ca` | `32c-sa5-8xlarge64-linux-x86_64` | `98 / 0 / 140` ✅ | `8.59s` | `1.24ms / 12.8ms` | — | — |
| `2026-12-08T15:38:32Z` | `M5-Checkpoint08-32c` | `d394fd4` | `32c-sa5-8xlarge64-linux-x86_64` | `98 / 0 / 140` ✅ | `8.78s` | `1.28ms / 11.5ms` | — | — |
