---
nav_title: Logistics benchmarks
parent: Reference
nav_order: 55
---

# Logistics benchmarks

Numbers are produced by `cargo benchmarks logistics`. Large multi-spec rate-shop workspaces on the research ladder (1050 / 6300 / 18900 / 126000 rate cells).

## Methodology

- Embedded ladder: `cargo bench -p lemma-engine --bench logistics` (embedded table). One `load` and `plan`, then 1 warmup + 10 measured eval (`shipment inputs` + `Plan::evaluate` → `cheapest`; catalog already in the plan). Loaded heap is `stats_alloc` net bytes retained by the loaded engine.
- External catalog: same bench (external table) with empty keyed lists in source and catalog rows held as JSON. Timed eval = `catalog_inputs` + `Plan::evaluate` (1 warmup + 10 measured); that includes JSON parse, unlike embedded eval. Load measures the skeleton only. Each rung must match embedded `rate_shop.cheapest`.

## Environment

- Host: `Linux 7.2.15-1-omarchy x86_64`
- Lemma git SHA: `adae559ceb5b3b5b94be0e7e4c2111ef62d0abf0`
- Generated (UTC): `2026-12-29T22:51:11Z`
- Rustc:

```
rustc 1.92.0 (ded5c06cf 2025-12-08)
binary: rustc
commit-hash: ded5c06cf21d2b93bffd5d884aa6e96934ee4234
commit-date: 2025-12-08
host: x86_64-unknown-linux-gnu
release: 1.92.0
LLVM version: 21.1.3
```

## Load and eval (embedded catalog)

Multi-spec rating workspace: `rates_*` cards with 1050 list rows each (`-> key` / `find`), `zones_*` with 900 ZIP3 rows per service, fuel brackets as range-keyed lists, one quote pipeline per carrier and service, and a `rate_shop` that `uses` every quote. Eval median is shipment inputs + `run` to `cheapest` (catalog already planned). Every `uses` has its own copy of the tables it imports, so each quote of a carrier holds the zone tables of all its services. Load and loaded heap grow with the rows of all copies. An evaluation checks and indexes the keys of the tables it reads.

| Profile | Rate cells | Source | Load | Loaded heap | Eval median |
|---------|-----------:|-------:|-----:|------------:|------------:|
| `logistics_ground` | 1050 | 0.1 MiB | 26.904 ms | 5.7 MiB | 7.237 ms |
| `logistics_carrier` | 6300 | 0.5 MiB | 412.453 ms | 66.4 MiB | 49.258 ms |
| `logistics_d2c` | 18900 | 1.4 MiB | 1521.544 ms | 168.5 MiB | 191.668 ms |
| `logistics_enterprise` | 126000 | 9.4 MiB | 16415.914 ms | 1203.2 MiB | 1410.907 ms |

## Load and eval (external catalog)

Same rate-shop workspace as the embedded ladder, but keyed catalog lists (`cells`, ZIP3 zones, fuel brackets) stay empty in source and arrive as JSON evaluation data on `rate_shop` (`qN.r.cells`, `qN.z.{service}_zones`, `qN.f.brackets`). Eval median is JSON parse + `run` to `cheapest`.

| Profile | Rate cells | Source | Load | Loaded heap | Eval median |
|---------|-----------:|-------:|-----:|------------:|------------:|
| `logistics_ext_ground` | 1050 | 0.0 MiB | 1.136 ms | 0.2 MiB | 10.066 ms |
| `logistics_ext_carrier` | 6300 | 0.0 MiB | 6.043 ms | 1.2 MiB | 65.069 ms |
| `logistics_ext_d2c` | 18900 | 0.0 MiB | 17.545 ms | 3.6 MiB | 214.321 ms |
| `logistics_ext_enterprise` | 126000 | 0.2 MiB | 168.189 ms | 22.1 MiB | 1553.738 ms |

