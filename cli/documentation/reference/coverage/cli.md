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
- WASM and Elixir packages and editor extensions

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
| Lines | 10348 | 14149 | 73.14% |
| Functions | 909 | 1259 | 72.20% |
| Regions | 16085 | 21772 | 73.88% |

## Test run

- Total: 526
- Passed: 526
- Skipped: 0
- Failed: 0

## Per-module coverage

Sorted by line coverage ascending (weakest first). Only files under `src/` for this crate are listed.

| Module | Line % | Function % | Region % | Lines covered/total |
|--------|-------:|-----------:|---------:|--------------------:|
| `error_formatter.rs` | 0.00 | 0.00 | 0.00 | 0/47 |
| `lsp/stdio.rs` | 0.00 | 0.00 | 0.00 | 0/13 |
| `lsp/workspace_files.rs` | 0.00 | 0.00 | 0.00 | 0/16 |
| `mcp/http.rs` | 7.18 | 9.52 | 8.92 | 25/348 |
| `server/http.rs` | 21.69 | 21.88 | 32.27 | 141/650 |
| `lsp/server.rs` | 46.39 | 34.94 | 46.83 | 450/970 |
| `unit_value_prompt.rs` | 48.79 | 60.61 | 49.72 | 182/373 |
| `catalog.rs` | 64.15 | 70.59 | 65.52 | 102/159 |
| `mcp/quality.rs` | 64.36 | 78.26 | 61.11 | 177/275 |
| `main.rs` | 66.67 | 50.00 | 70.59 | 6/9 |
| `interactive.rs` | 66.86 | 71.84 | 62.25 | 821/1228 |
| `commands.rs` | 68.09 | 76.92 | 64.49 | 367/539 |
| `mcp/tools.rs` | 68.29 | 56.41 | 73.70 | 196/287 |
| `lsp/mod.rs` | 74.19 | 80.00 | 77.78 | 23/31 |
| `lsp/completion.rs` | 75.17 | 82.86 | 76.16 | 975/1297 |
| `mcp/error.rs` | 75.68 | 75.00 | 81.54 | 28/37 |
| `lsp/definition.rs` | 75.98 | 77.46 | 76.04 | 699/920 |
| `workspace.rs` | 77.34 | 69.23 | 79.94 | 471/609 |
| `install.rs` | 80.96 | 67.92 | 79.50 | 438/541 |
| `lsp/workspace.rs` | 84.05 | 88.06 | 87.09 | 627/746 |
| `mcp/server.rs` | 84.23 | 79.83 | 83.51 | 1079/1281 |
| `lsp/semantic_tokens.rs` | 88.74 | 94.29 | 89.39 | 583/657 |
| `deps.rs` | 89.02 | 81.82 | 90.00 | 73/82 |
| `lsp/textmate_drift.rs` | 89.80 | 100.00 | 91.43 | 88/98 |
| `data_json.rs` | 92.00 | 75.00 | 92.31 | 23/25 |
| `evaluation.rs` | 92.56 | 91.67 | 91.08 | 448/484 |
| `mcp/catalog.rs` | 93.30 | 85.71 | 95.27 | 167/179 |
| `lsp/zed_drift.rs` | 94.83 | 100.00 | 96.43 | 55/58 |
| `openapi/document.rs` | 94.85 | 94.44 | 94.90 | 534/563 |
| `openapi.rs` | 96.07 | 95.83 | 96.15 | 1002/1043 |
| `lsp/diagnostics.rs` | 96.62 | 100.00 | 94.04 | 286/296 |
| `documentation.rs` | 97.47 | 92.31 | 92.31 | 77/79 |
| `doc_fences.rs` | 97.92 | 100.00 | 97.98 | 188/192 |
| `output.rs` | 100.00 | 100.00 | 100.00 | 17/17 |

## Related docs

- [CLI integration tests](../../../tests/integrations/)
- [Engine test coverage](engine.md)
- [CLI benchmarks](../benchmarks/cli.md)
<!-- coverage-input-digest: 2e81005ad7542b7d -->
