---
nav_title: Engine test coverage
parent: Reference
nav_order: 55
---

# Engine test coverage

Numbers are produced by `cargo coverage engine`.

## Methodology

- Tool: [`cargo-llvm-cov`](https://github.com/taiki-e/cargo-llvm-cov) driving [`cargo-nextest`](https://nexte.st/) on native (non-wasm) targets.
- Scope: `lemma-engine` library unit tests (`engine/src/**`) plus integration tests (`engine/tests/**`) via `cargo llvm-cov nextest -p lemma-engine --lib --tests`, without the core.
- Line, function, and region percentages come from LLVM source-based coverage.
- Each run starts with `cargo llvm-cov clean` on the target crate so repeated measurements stay deterministic.
- Tests run single-threaded (`NEXTEST_TEST_THREADS=1`) so coverage counters stay stable across runs.

### Out of scope

- The core (`engine/src/core`) and its unit tests: the Lean proofs cover it
- Fuzz targets and foreign-language bindings
- CLI, LSP, OpenAPI, HTTP server and MCP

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
| Lines | 38270 | 41104 | 93.11% |
| Functions | 3042 | 3209 | 94.80% |
| Regions | 68937 | 75092 | 91.80% |

## Test run

- Total: 4574
- Passed: 4574
- Skipped: 443
- Failed: 0

## Per-module coverage

Sorted by line coverage ascending (weakest first). Only files under `src/` for this crate are listed.

| Module | Line % | Function % | Region % | Lines covered/total |
|--------|-------:|-----------:|---------:|--------------------:|
| `compiler/error.rs` | 71.15 | 100.00 | 55.74 | 111/156 |
| `compiler/lower/keys.rs` | 76.85 | 90.00 | 80.00 | 166/216 |
| `compiler/parsing/lexer.rs` | 86.34 | 97.59 | 78.50 | 733/849 |
| `compiler/lower/row_units.rs` | 87.46 | 96.43 | 86.89 | 293/335 |
| `compiler/lower/vetoes.rs` | 88.41 | 89.47 | 88.73 | 183/207 |
| `compiler/api.rs` | 88.58 | 83.33 | 88.47 | 768/867 |
| `compiler/parsing/ast.rs` | 88.77 | 85.41 | 88.36 | 1399/1576 |
| `runtime/value.rs` | 89.39 | 89.47 | 87.69 | 160/179 |
| `compiler/parsing/parser.rs` | 89.56 | 96.86 | 84.06 | 3611/4032 |
| `compiler/parsing/arena.rs` | 90.07 | 86.00 | 88.92 | 254/282 |
| `compiler/lower/history.rs` | 90.58 | 91.07 | 92.24 | 875/966 |
| `runtime/mod.rs` | 90.85 | 94.37 | 88.27 | 596/656 |
| `compiler/literals.rs` | 90.91 | 87.50 | 91.07 | 360/396 |
| `runtime/representation.rs` | 91.07 | 100.00 | 92.76 | 102/112 |
| `compiler/api/answer/format.rs` | 91.11 | 95.38 | 89.37 | 728/799 |
| `runtime/codec.rs` | 91.49 | 100.00 | 92.43 | 473/517 |
| `compiler/lower/demand.rs` | 91.58 | 100.00 | 95.33 | 337/368 |
| `compiler/api/metadata.rs` | 91.70 | 100.00 | 85.75 | 232/253 |
| `compiler/mod.rs` | 92.31 | 100.00 | 89.13 | 156/169 |
| `runtime/source.rs` | 92.40 | 93.66 | 91.39 | 1155/1250 |
| `runtime/rows.rs` | 92.47 | 95.18 | 90.14 | 970/1049 |
| `compiler/api/answer.rs` | 92.71 | 94.23 | 89.11 | 305/329 |
| `compiler/api/answer/options.rs` | 92.71 | 100.00 | 88.56 | 89/96 |
| `compiler/lower/checks.rs` | 92.96 | 91.43 | 90.72 | 647/696 |
| `compiler/parsing/mod.rs` | 93.10 | 99.29 | 89.40 | 2105/2261 |
| `compiler/lower/globals.rs` | 93.11 | 93.33 | 95.29 | 338/363 |
| `compiler/lower.rs` | 93.46 | 92.63 | 93.27 | 3343/3577 |
| `compiler/lower/rounding.rs` | 93.62 | 100.00 | 93.18 | 44/47 |
| `compiler/formatting/mod.rs` | 93.93 | 100.00 | 92.88 | 1423/1515 |
| `compiler/lower/numbered.rs` | 94.04 | 85.71 | 90.99 | 205/218 |
| `compiler/resolve.rs` | 94.27 | 93.12 | 94.12 | 2288/2427 |
| `compiler/lower/units.rs` | 94.35 | 93.98 | 94.42 | 3092/3277 |
| `compiler/api/rules.rs` | 94.67 | 100.00 | 89.98 | 231/244 |
| `compiler/api/answer/render.rs` | 95.17 | 100.00 | 90.68 | 591/621 |
| `rational.rs` | 95.24 | 94.44 | 94.78 | 80/84 |
| `compiler/lower/string_distance.rs` | 95.74 | 100.00 | 97.78 | 45/47 |
| `compiler/lower/evidence.rs` | 96.09 | 96.25 | 95.88 | 2679/2788 |
| `compiler/api/schema.rs` | 96.15 | 97.44 | 97.40 | 450/468 |
| `compiler/decimal_number.rs` | 96.25 | 95.12 | 96.17 | 308/320 |
| `compiler/formatting/expression.rs` | 96.43 | 98.36 | 94.64 | 838/869 |
| `compiler/api/data/literal.rs` | 96.69 | 100.00 | 96.06 | 117/121 |
| `runtime/input.rs` | 96.72 | 96.97 | 95.56 | 295/305 |
| `compiler/lower/branch_units.rs` | 96.73 | 100.00 | 96.65 | 325/336 |
| `compiler/api/data.rs` | 97.18 | 95.56 | 97.41 | 792/815 |
| `compiler/lower/display.rs` | 97.31 | 98.48 | 96.37 | 651/669 |
| `compiler/lower/cells.rs` | 97.44 | 100.00 | 97.67 | 38/39 |
| `compiler/api/validation.rs` | 97.84 | 100.00 | 98.53 | 181/185 |
| `compiler/api/answer/explain.rs` | 97.93 | 97.96 | 96.99 | 710/725 |
| `runtime/storage.rs` | 98.17 | 100.00 | 96.85 | 1181/1203 |
| `runtime/row_index.rs` | 98.44 | 100.00 | 98.33 | 63/64 |
| `compiler/lower/dates.rs` | 98.67 | 100.00 | 95.24 | 222/225 |
| `compiler/lower/formulas.rs` | 99.01 | 100.00 | 98.95 | 200/202 |
| `compiler/api/dependencies.rs` | 99.28 | 100.00 | 97.30 | 138/139 |
| `compiler/lower/calendar.rs` | 99.71 | 100.00 | 99.59 | 347/348 |
| `allocation.rs` | 100.00 | 100.00 | 100.00 | 13/13 |
| `borrowed.rs` | 100.00 | 100.00 | 100.00 | 6/6 |
| `compiler/analysis.rs` | 100.00 | 100.00 | 97.22 | 30/30 |
| `compiler/api/decimal.rs` | 100.00 | 100.00 | 100.00 | 50/50 |
| `compiler/limits.rs` | 100.00 | 100.00 | 100.00 | 23/23 |
| `compiler/parsing/source.rs` | 100.00 | 100.00 | 99.46 | 125/125 |

## Related docs

- [CLI test coverage](cli.md)
- [Engine benchmarks](../benchmarks/core.md)
<!-- coverage-input-digest: 3b7b751f3b327dfe -->
