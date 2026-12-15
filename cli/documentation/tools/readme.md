---
nav_title: Tools & SDKs
nav_order: 50
---

# Tools & SDKs

Ways to run Lemma, from embedding the engine in your app to driving it from the command line.

## Lemma SDKs

Embed Lemma directly in your language:

- [Rust](rust.md)
- [Elixir](elixir.md)
- [JavaScript / TypeScript](javascript.md)
- [Python](python.md) (coming soon)

More SDKs are on the way. Precompiled binaries make each new one straightforward to add.

## Command line & servers

- [Lemma CLI](../reference/cli.md): `lemma evaluate`, `show`, `specs`, `format`, `install`, plus `server`, `lsp`, and `mcp`
- [Lemma MCP](mcp.md): connect Claude, Gemini CLI, or Cursor to your specs over the Model Context Protocol
- [LemmaBase](../reference/registry.md): install shared repositories via `@owner/name` imports on `uses`

## Planning and evaluation

Resolve repository imports before planning. The CLI can install registry
dependencies. Embedded applications provide the source documents to the engine.
A prepared plan can evaluate multiple independent requests.

The [Rust API](rust.md) exposes explanations on demand. The CLI renders
explanations with `--explain`. The [VS Code extension](../installation.md)
starts `lemma lsp` for editor support.
