---
nav_title: CLI test coverage
parent: Reference
nav_order: 56
---

# CLI test coverage

Numbers are produced by `cargo coverage cli`.

## Methodology

- Tool: [`cargo-llvm-cov`](https://github.com/taiki-e/cargo-llvm-cov) driving [`cargo-nextest`](https://nexte.st/) on native targets.
- Scope: `lemma` CLI crate library unit tests, integration tests (`cli/tests/**`), and the `lemma` binary entrypoint via `cargo llvm-cov nextest -p lemma --lib --tests --bin lemma`.
- Line, function, and region percentages come from LLVM source-based coverage.
- Each run starts with `cargo llvm-cov clean` on the target crate so repeated measurements stay deterministic.
- Tests run single-threaded (`NEXTEST_TEST_THREADS=1`) so coverage counters stay stable across runs.

### Out of scope

- `lemma-engine` source (see [Engine test coverage](engine.md); CLI integration tests exercise engine code but engine line coverage is authoritative there)
- WASM npm package, Hex NIF, LSP, and OpenAPI crates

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
| Lines | 4441 | 7285 | 60.96% |
| Functions | 347 | 603 | 57.55% |
| Regions | 6758 | 10921 | 61.88% |

## Test run

- Total: 331
- Passed: 331
- Skipped: 0
- Failed: 0

## Per-module coverage

Sorted by line coverage ascending (weakest first). Only files under `src/` for this crate are listed.

| Module | Line % | Function % | Region % | Lines covered/total |
|--------|-------:|-----------:|---------:|--------------------:|
| `mcp/http.rs` | 7.37 | 9.52 | 9.23 | 25/339 |
| `server.rs` | 20.99 | 19.70 | 34.20 | 148/705 |
| `unit_value_prompt.rs` | 46.90 | 58.82 | 48.31 | 174/371 |
| `interactive.rs` | 55.13 | 47.68 | 53.11 | 1165/2113 |
| `error_formatter.rs` | 62.69 | 100.00 | 64.71 | 42/67 |
| `main.rs` | 65.32 | 74.19 | 61.14 | 501/767 |
| `workspace.rs` | 74.03 | 68.00 | 76.27 | 456/616 |
| `install.rs` | 78.79 | 68.18 | 75.74 | 416/528 |
| `mcp/server.rs` | 83.00 | 80.83 | 82.30 | 1191/1435 |
| `formatter.rs` | 84.76 | 80.00 | 86.05 | 89/105 |
| `data_json.rs` | 96.67 | 80.00 | 93.88 | 29/30 |
| `doc_fences.rs` | 97.92 | 100.00 | 97.98 | 188/192 |
| `output.rs` | 100.00 | 100.00 | 100.00 | 17/17 |

## Related docs

- [CLI integration test catalog](../../../cli/tests/README.md)
- [Engine test coverage](engine.md)
- [CLI benchmarks](../benchmarks/cli.md)
<!-- coverage-input-digest: e6145445eda3ba23 -->
