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
- Each run clears prior coverage data for the target crate with `cargo llvm-cov clean`.
- Nextest runs tests in parallel by default. Set `NEXTEST_TEST_THREADS` to choose the worker count.
- The Nix nightly toolchain excludes the verified Core from instrumentation with `#[coverage(off)]`.

### Out of scope

- The core (`engine/src/core`) and its unit tests: the Lean proofs cover it
- Fuzz targets and foreign-language bindings
- CLI, LSP, OpenAPI, HTTP server and MCP

## Environment

- Host: `Linux 7.2.15-1-omarchy x86_64`
- Rustc:

```
rustc 1.102.0-nightly (5f4effd57 2026-11-13)
binary: rustc
commit-hash: 5f4effd579500175af844241eb179e756190f1e7
commit-date: 2026-11-13
host: x86_64-unknown-linux-gnu
release: 1.102.0-nightly
LLVM version: 23.1.5
```

## Summary

| Metric | Covered | Total | Percent |
|--------|--------:|------:|--------:|
| Lines | 38071 | 40724 | 93.49% |
| Functions | 3260 | 3435 | 94.91% |
| Regions | 43589 | 48414 | 90.03% |

## Test run

- Total: 4642
- Passed: 4642
- Skipped: 443
- Failed: 0

## Per-module coverage

Sorted by line coverage ascending (weakest first). Only files under `src/` for this crate are listed.

| Module | Line % | Function % | Region % | Lines covered/total |
|--------|-------:|-----------:|---------:|--------------------:|
| `compiler/error.rs` | 72.99 | 100.00 | 54.45 | 100/137 |
| `compiler/lower/keys.rs` | 79.30 | 92.59 | 80.19 | 203/256 |
| `compiler/lower/row_units.rs` | 85.81 | 96.43 | 84.21 | 266/310 |
| `compiler/parsing/lexer.rs` | 87.89 | 97.62 | 75.72 | 813/925 |
| `compiler/parsing/ast.rs` | 88.46 | 85.79 | 87.94 | 1296/1465 |
| `compiler/api.rs` | 89.04 | 83.33 | 87.57 | 780/876 |
| `compiler/parsing/parser.rs` | 89.72 | 96.88 | 77.68 | 3578/3988 |
| `runtime/value.rs` | 89.82 | 89.47 | 82.69 | 150/167 |
| `compiler/literals.rs` | 90.03 | 87.50 | 89.38 | 343/381 |
| `compiler/api/metadata.rs` | 90.61 | 100.00 | 78.49 | 222/245 |
| `runtime/representation.rs` | 90.74 | 100.00 | 91.87 | 98/108 |
| `runtime/codec.rs` | 90.83 | 100.00 | 88.00 | 416/458 |
| `compiler/api/answer/format.rs` | 90.92 | 95.45 | 86.61 | 691/760 |
| `compiler/lower/history.rs` | 90.95 | 87.10 | 90.94 | 834/917 |
| `compiler/lower/vetoes.rs` | 90.96 | 89.47 | 91.48 | 171/188 |
| `runtime/mod.rs` | 91.09 | 94.37 | 85.99 | 583/640 |
| `compiler/lower/demand.rs` | 91.83 | 100.00 | 93.69 | 326/355 |
| `runtime/rows.rs` | 92.21 | 93.20 | 86.24 | 983/1066 |
| `compiler/api/answer.rs` | 92.31 | 94.23 | 90.03 | 288/312 |
| `runtime/source.rs` | 92.57 | 92.47 | 88.46 | 1097/1185 |
| `compiler/lower/globals.rs` | 92.74 | 93.75 | 92.83 | 332/358 |
| `compiler/api/answer/options.rs` | 92.93 | 100.00 | 81.25 | 92/99 |
| `compiler/lower/rounding.rs` | 93.18 | 100.00 | 91.23 | 41/44 |
| `compiler/mod.rs` | 93.18 | 100.00 | 88.84 | 164/176 |
| `compiler/lower/checks.rs` | 93.20 | 91.43 | 89.08 | 630/676 |
| `compiler/parsing/arena.rs` | 93.36 | 86.27 | 91.45 | 253/271 |
| `compiler/lower.rs` | 93.45 | 94.31 | 91.03 | 3269/3498 |
| `compiler/lower/numbered.rs` | 93.78 | 86.36 | 87.55 | 196/209 |
| `compiler/lower/units.rs` | 93.88 | 94.07 | 91.56 | 2930/3121 |
| `compiler/api/rules.rs` | 93.90 | 100.00 | 86.40 | 200/213 |
| `compiler/resolve.rs` | 94.38 | 94.74 | 91.98 | 2655/2813 |
| `rational.rs` | 95.06 | 94.44 | 92.22 | 77/81 |
| `compiler/api/answer/render.rs` | 95.21 | 100.00 | 87.24 | 576/605 |
| `compiler/lower/string_distance.rs` | 95.74 | 100.00 | 96.55 | 45/47 |
| `compiler/api/schema.rs` | 96.03 | 97.56 | 96.84 | 459/478 |
| `compiler/lower/evidence.rs` | 96.04 | 96.65 | 94.21 | 2597/2704 |
| `compiler/lower/branch_units.rs` | 96.46 | 100.00 | 96.98 | 300/311 |
| `compiler/api/data/literal.rs` | 96.52 | 100.00 | 94.87 | 111/115 |
| `compiler/formatting/expression.rs` | 96.57 | 98.36 | 95.77 | 761/788 |
| `compiler/formatting/mod.rs` | 96.62 | 100.00 | 95.90 | 1429/1479 |
| `runtime/input.rs` | 96.69 | 96.97 | 94.44 | 292/302 |
| `compiler/lower/display.rs` | 96.75 | 98.51 | 95.48 | 595/615 |
| `compiler/instances.rs` | 96.89 | 100.00 | 97.21 | 249/257 |
| `compiler/api/data.rs` | 97.13 | 95.83 | 96.15 | 778/801 |
| `compiler/decimal_number.rs` | 97.19 | 95.12 | 96.59 | 311/320 |
| `compiler/parsing/mod.rs` | 97.27 | 99.30 | 96.30 | 2205/2267 |
| `compiler/lower/cells.rs` | 97.37 | 100.00 | 98.00 | 37/38 |
| `compiler/api/answer/explain.rs` | 97.62 | 97.17 | 95.05 | 657/673 |
| `runtime/storage.rs` | 98.16 | 100.00 | 98.41 | 1175/1197 |
| `compiler/lower/formulas.rs` | 98.36 | 100.00 | 98.19 | 180/183 |
| `compiler/api/validation.rs` | 98.37 | 100.00 | 97.41 | 242/246 |
| `compiler/lower/dates.rs` | 98.62 | 100.00 | 94.84 | 214/217 |
| `compiler/api/dependencies.rs` | 99.24 | 100.00 | 96.43 | 131/132 |
| `compiler/lower/calendar.rs` | 99.71 | 100.00 | 99.28 | 343/344 |
| `allocation.rs` | 100.00 | 100.00 | 100.00 | 13/13 |
| `borrowed.rs` | 100.00 | 100.00 | 100.00 | 6/6 |
| `compiler/analysis.rs` | 100.00 | 100.00 | 96.15 | 30/30 |
| `compiler/api/decimal.rs` | 100.00 | 100.00 | 100.00 | 46/46 |
| `compiler/limits.rs` | 100.00 | 100.00 | 100.00 | 23/23 |
| `compiler/parsing/source.rs` | 100.00 | 100.00 | 99.28 | 126/126 |
| `runtime/row_index.rs` | 100.00 | 100.00 | 98.77 | 63/63 |

## Related docs

- [CLI test coverage](cli.md)
- [Engine benchmarks](../benchmarks/core.md)
<!-- coverage-input-digest: 059358349df424c3 -->
