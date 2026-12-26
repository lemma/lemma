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
- Each run clears prior coverage data for the target crate with `cargo llvm-cov clean`.
- Nextest runs tests in parallel by default. Set `NEXTEST_TEST_THREADS` to choose the worker count.
- The Nix nightly toolchain excludes the verified Core from instrumentation with `#[coverage(off)]`.

### Out of scope

- `lemma-engine` source (see [Engine test coverage](engine.md); CLI integration tests exercise engine code but engine line coverage is authoritative there)
- WASM and Elixir packages and editor extensions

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
| Lines | 10552 | 14066 | 75.02% |
| Functions | 930 | 1283 | 72.49% |
| Regions | 11329 | 14950 | 75.78% |

## Test run

- Total: 532
- Passed: 532
- Skipped: 0
- Failed: 0

## Per-module coverage

Sorted by line coverage ascending (weakest first). Only files under `src/` for this crate are listed.

| Module | Line % | Function % | Region % | Lines covered/total |
|--------|-------:|-----------:|---------:|--------------------:|
| `error_formatter.rs` | 0.00 | 0.00 | 0.00 | 0/49 |
| `lsp/stdio.rs` | 0.00 | 0.00 | 0.00 | 0/13 |
| `lsp/workspace_files.rs` | 0.00 | 0.00 | 0.00 | 0/16 |
| `mcp/http.rs` | 7.10 | 9.30 | 10.00 | 24/338 |
| `server/http.rs` | 22.35 | 21.88 | 29.41 | 133/595 |
| `lsp/server.rs` | 49.03 | 36.47 | 44.75 | 457/932 |
| `unit_value_prompt.rs` | 49.59 | 60.61 | 51.84 | 181/365 |
| `catalog.rs` | 62.59 | 70.59 | 66.46 | 92/147 |
| `mcp/quality.rs` | 64.39 | 78.26 | 59.53 | 170/264 |
| `mcp/tools.rs` | 65.80 | 57.50 | 64.75 | 177/269 |
| `commands.rs` | 66.32 | 76.92 | 61.78 | 323/487 |
| `main.rs` | 66.67 | 50.00 | 66.67 | 6/9 |
| `interactive.rs` | 68.98 | 71.84 | 67.45 | 834/1209 |
| `lsp/mod.rs` | 74.19 | 80.00 | 73.08 | 23/31 |
| `lsp/definition.rs` | 75.17 | 76.39 | 76.97 | 660/878 |
| `workspace.rs` | 77.71 | 69.23 | 78.28 | 481/619 |
| `lsp/completion.rs` | 78.06 | 83.62 | 79.41 | 1039/1331 |
| `mcp/error.rs` | 80.00 | 75.00 | 85.11 | 28/35 |
| `install.rs` | 82.41 | 69.09 | 77.70 | 417/506 |
| `mcp/server.rs` | 84.85 | 79.83 | 83.50 | 1064/1254 |
| `lsp/workspace.rs` | 88.11 | 88.06 | 87.63 | 630/715 |
| `deps.rs` | 89.29 | 81.82 | 85.54 | 75/84 |
| `evaluation.rs` | 91.47 | 92.31 | 88.80 | 429/469 |
| `data_json.rs` | 91.67 | 75.00 | 87.10 | 22/24 |
| `lsp/semantic_tokens.rs` | 93.06 | 94.44 | 93.35 | 925/994 |
| `mcp/catalog.rs` | 93.18 | 85.71 | 95.94 | 164/176 |
| `openapi/document.rs` | 94.33 | 94.59 | 95.95 | 499/529 |
| `documentation.rs` | 97.33 | 92.86 | 91.95 | 73/75 |
| `lsp/textmate_drift.rs` | 97.53 | 100.00 | 97.59 | 79/81 |
| `lsp/diagnostics.rs` | 97.55 | 100.00 | 97.26 | 279/286 |
| `doc_fences.rs` | 97.87 | 100.00 | 97.55 | 184/188 |
| `openapi.rs` | 98.65 | 95.71 | 98.83 | 1023/1037 |
| `lsp/zed_drift.rs` | 100.00 | 100.00 | 100.00 | 44/44 |
| `output.rs` | 100.00 | 100.00 | 100.00 | 17/17 |

## Related docs

- [CLI integration tests](../../../tests/integrations/)
- [Engine test coverage](engine.md)
- [CLI benchmarks](../benchmarks/cli.md)
<!-- coverage-input-digest: eb2e63028dc1e1e0 -->
