# CLI integration tests

Black-box tests for `lemma`. Entry: [integration.rs](integration.rs) → `integrations/`.

Run:

```bash
cargo nextest run -p lemma --tests
```

Run LSP tests only:

```bash
cargo nextest run -p lemma --test integration integrations::lsp
```

## Modules

| File | Focus | Mechanism |
|------|--------|-----------|
| [integrations/evaluate.rs](integrations/evaluate.rs) | `lemma evaluate`, formatter flags, temp specs | `assert_cmd` + `tempfile` |
| [integrations/lists.rs](integrations/lists.rs) | stdin (`-`) JSON lists, JSON numbers rejected, CLI/GET list key rejected, HTTP POST, MCP | `assert_cmd` + `reqwest` |
| [integrations/mcp.rs](integrations/mcp.rs) | MCP tools (`specs`, `show`, `evaluate`, `add_spec`, …) | JSON-RPC over stdio |
| [integrations/mcp_http.rs](integrations/mcp_http.rs) | MCP Streamable HTTP (`lemma mcp --http`) | `reqwest` against `POST /mcp` |
| [integrations/lsp.rs](integrations/lsp.rs) | `lemma lsp` over stdio (initialize, diagnostics, formatting, semantic tokens) | Content-Length framed JSON-RPC via [lsp_session.rs](integrations/lsp_session.rs) |
| [integrations/server.rs](integrations/server.rs) | HTTP evaluate/list endpoints; SIGTERM exits 0 | `reqwest` against local server |
| [integrations/examples.rs](integrations/examples.rs) | Fixture `.lemma` under `integrations/examples/` | Same as evaluate; golden paths |
| [integrations/documentation_examples.rs](integrations/documentation_examples.rs) | Shipped `cli/documentation/mcp/examples/` specs | In-process `Engine` |
| [integrations/documentation_fences.rs](integrations/documentation_fences.rs) | Every `` ```lemma `` fence in repo `*.md` / `*.txt` | Parse + load + evaluate; fence bodies must match `format_source` |
| [integrations/documentation_formatting.rs](integrations/documentation_formatting.rs) | Format round-trip of documentation examples | `format_source` + `parse` |

Unit tests in `cli/src/formatter.rs` and `cli/src/mcp/server.rs` cover private formatting/MCP helpers.

## Test boundaries

CLI tests assert exit codes, rendered output, JSON shapes and protocol behavior. The [engine integration cases](../../engine/tests/integration_examples.rs) evaluate the same [example files](integrations/examples) through the public Rust API.

Registry tests use [FixtureTransport](support/fixture_transport.rs) and [local fixtures](../../engine/tests/registry_fixtures) without network access.

## Benchmarks

Run `cargo benchmarks cli` for the [HTTP](../benches/http_evaluate.rs) and [engine profile](../benches/engine_profile.rs) benchmarks.
