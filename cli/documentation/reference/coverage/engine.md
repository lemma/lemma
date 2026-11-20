---
nav_title: Engine test coverage
parent: Reference
nav_order: 55
---

# Engine test coverage

Numbers are produced by `cargo coverage engine`.

## Methodology

- Tool: [`cargo-llvm-cov`](https://github.com/taiki-e/cargo-llvm-cov) driving [`cargo-nextest`](https://nexte.st/) on native (non-wasm) targets.
- Scope: `lemma-engine` library unit tests (`engine/src/**`) plus integration tests (`engine/tests/**`) via `cargo llvm-cov nextest -p lemma-engine --lib --tests`.
- Line, function, and region percentages come from LLVM source-based coverage.
- Each run starts with `cargo llvm-cov clean` on the target crate so repeated measurements stay deterministic.
- Tests run single-threaded (`NEXTEST_TEST_THREADS=1`) so coverage counters stay stable across runs.

### Out of scope

- `engine/src/wasm.rs` (built for `wasm32-unknown-unknown` only)
- Fuzz targets under `engine/fuzz/`
- Hex NIF (`lemma_hex`), LSP, OpenAPI, and CLI crates

## Environment

- Host: `Linux 7.2.15-1-omarchy x86_64`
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

## Summary

| Metric | Covered | Total | Percent |
|--------|--------:|------:|--------:|
| Lines | 69029 | 79077 | 87.29% |
| Functions | 5227 | 5862 | 89.17% |
| Regions | 101985 | 117974 | 86.45% |

## Test run

- Total: 4213
- Passed: 4213
- Skipped: 0
- Failed: 0

## Per-module coverage

Sorted by line coverage ascending (weakest first). Only files under `src/` for this crate are listed.

| Module | Line % | Function % | Region % | Lines covered/total |
|--------|-------:|-----------:|---------:|--------------------:|
| `mcp/catalog.rs` | 0.00 | 0.00 | 0.00 | 0/179 |
| `lib.rs` | 6.45 | 9.09 | 6.86 | 4/62 |
| `mcp/error.rs` | 40.91 | 40.00 | 47.22 | 9/22 |
| `api/response.rs` | 51.19 | 83.33 | 48.46 | 43/84 |
| `computation/operation_result.rs` | 56.78 | 56.52 | 57.71 | 67/118 |
| `evaluation/expression.rs` | 60.92 | 66.67 | 67.77 | 53/87 |
| `computation/comparison.rs` | 72.63 | 87.50 | 67.50 | 130/179 |
| `api/value.rs` | 73.76 | 75.00 | 79.28 | 104/141 |
| `computation/bigint/signed.rs` | 76.68 | 72.50 | 74.18 | 217/283 |
| `computation/arithmetic.rs` | 76.83 | 72.55 | 73.40 | 756/984 |
| `documentation/mod.rs` | 77.22 | 76.92 | 78.63 | 61/79 |
| `mcp/tools.rs` | 80.13 | 71.43 | 78.95 | 383/478 |
| `planning/types.rs` | 80.91 | 86.51 | 84.09 | 4509/5573 |
| `planning/semantics.rs` | 81.97 | 84.38 | 81.40 | 5959/7270 |
| `computation/units.rs` | 82.05 | 100.00 | 79.05 | 192/234 |
| `planning/graph.rs` | 83.37 | 87.82 | 83.14 | 9168/10997 |
| `evaluation/mod.rs` | 83.66 | 79.01 | 82.78 | 896/1071 |
| `error.rs` | 83.74 | 83.02 | 78.51 | 443/529 |
| `api/types.rs` | 85.07 | 93.55 | 87.00 | 302/355 |
| `parsing/lexer.rs` | 85.53 | 97.62 | 78.02 | 739/864 |
| `literals.rs` | 85.56 | 82.58 | 85.93 | 776/907 |
| `planning/execution_plan.rs` | 85.61 | 79.02 | 83.26 | 3617/4225 |
| `result_value.rs` | 85.79 | 83.33 | 81.81 | 471/549 |
| `computation/datetime.rs` | 85.90 | 82.42 | 84.40 | 944/1099 |
| `evaluation/narration.rs` | 86.29 | 75.93 | 85.25 | 2002/2320 |
| `api/show.rs` | 87.69 | 84.51 | 88.85 | 819/934 |
| `spec_set_id.rs` | 87.72 | 100.00 | 95.52 | 50/57 |
| `computation/range.rs` | 88.10 | 94.12 | 83.33 | 185/210 |
| `planning/show_expression.rs` | 88.59 | 83.33 | 88.96 | 427/482 |
| `parsing/parser.rs` | 88.63 | 98.87 | 83.66 | 3478/3924 |
| `planning/normalize.rs` | 88.82 | 90.65 | 87.83 | 2726/3069 |
| `parsing/ast.rs` | 88.92 | 92.18 | 85.95 | 1332/1498 |
| `evaluation/tree.rs` | 89.67 | 87.86 | 88.20 | 2562/2857 |
| `planning/ordered_dispatch.rs` | 89.87 | 94.44 | 89.18 | 408/454 |
| `string_distance.rs` | 90.48 | 83.33 | 93.22 | 57/63 |
| `evaluation/list_ops.rs` | 90.75 | 100.00 | 87.89 | 353/389 |
| `api/evaluate_data_json.rs` | 90.76 | 100.00 | 92.16 | 216/238 |
| `planning/discovery.rs` | 91.33 | 97.96 | 92.54 | 1611/1764 |
| `evaluation/explanations.rs` | 91.81 | 91.30 | 90.76 | 661/720 |
| `formatting/mod.rs` | 91.89 | 98.92 | 91.29 | 1167/1270 |
| `parsing/arena.rs` | 92.03 | 88.00 | 92.27 | 254/276 |
| `computation/rational.rs` | 92.27 | 98.55 | 89.33 | 1206/1307 |
| `formatting/expression.rs` | 92.40 | 98.44 | 92.67 | 814/881 |
| `planning/typing.rs` | 92.53 | 98.25 | 90.09 | 1065/1151 |
| `planning/normalize/rewrite.rs` | 92.57 | 97.92 | 92.34 | 1346/1454 |
| `registry.rs` | 92.76 | 97.53 | 94.50 | 999/1077 |
| `parsing/mod.rs` | 92.96 | 99.26 | 89.22 | 2021/2174 |
| `limits.rs` | 93.27 | 100.00 | 83.45 | 97/104 |
| `engine.rs` | 93.38 | 92.41 | 93.24 | 2823/3023 |
| `quality.rs` | 93.96 | 97.80 | 90.60 | 887/944 |
| `planning/spec_value.rs` | 93.99 | 86.67 | 94.55 | 344/366 |
| `evaluation/rows.rs` | 94.38 | 93.33 | 92.50 | 151/160 |
| `planning/mod.rs` | 94.46 | 95.49 | 95.17 | 1740/1842 |
| `evaluation/evaluate_data.rs` | 94.70 | 96.18 | 94.26 | 1857/1961 |
| `planning/spec_set.rs` | 94.80 | 92.31 | 96.57 | 164/173 |
| `planning/unit_family.rs` | 95.56 | 100.00 | 95.18 | 366/383 |
| `computation/bigint/biguint.rs` | 95.62 | 98.63 | 93.28 | 721/754 |
| `evaluation/conversion_trace.rs` | 95.86 | 100.00 | 96.87 | 255/266 |
| `computation/measure_math.rs` | 96.13 | 100.00 | 94.14 | 149/155 |
| `evaluation/response.rs` | 96.21 | 94.59 | 94.87 | 1065/1107 |
| `deps.rs` | 96.23 | 100.00 | 96.47 | 51/53 |
| `computation/decimal_math.rs` | 96.30 | 100.00 | 96.39 | 208/216 |
| `planning/unit_index.rs` | 96.36 | 96.18 | 96.32 | 1324/1374 |
| `evaluation/branch_semantics.rs` | 96.77 | 100.00 | 90.18 | 90/93 |
| `planning/instance_list.rs` | 97.11 | 95.65 | 95.55 | 975/1004 |
| `parsing/source.rs` | 99.20 | 100.00 | 97.30 | 124/125 |
| `computation/bigint/alloc.rs` | 100.00 | 100.00 | 97.37 | 20/20 |
| `planning/explanation.rs` | 100.00 | 100.00 | 100.00 | 16/16 |

## Related docs

- [Engine integration test catalog](../../../engine/tests/README.md) — qualitative map of scenarios and subsystem overlap clusters
- [CLI test coverage](cli.md)
- [Engine benchmarks](../benchmarks/engine.md)
<!-- coverage-input-digest: b1b7dca8988f1772 -->
