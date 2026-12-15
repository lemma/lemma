# Lemma CLI distributions and editor support

The [npm package](npm/README.md) distributes the CLI. The editor extensions launch its language server.

- **vscode/**: VS Code / Cursor extension: syntax highlighting, language configuration, and LSP client (runs `lemma lsp`).
- **zed/**: Zed extension: lexical tree-sitter grammar (highlighting, brackets, outline), semantic token rules, and a launcher for `lemma lsp`. See [zed/README.md](zed/README.md).

The VS Code extension runs `lemma lsp` and requires the `lemma` CLI (`npm install -g lemma` or `cargo install lemma`). When the workspace root is the Lemma repo, it auto-detects `target/release/lemma` or `target/debug/lemma`. Override with **Lemma: Lsp Server Path** (`lemma.lspServerPath`).

Other editors: point your LSP client at `lemma` with argument `lsp` and stdio transport.
