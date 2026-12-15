# Native and browser bindings

This private Cargo workspace supplies the [Elixir NIF](../elixir), [JavaScript package](../npm) and [browser language server](lsp/src/browser.rs). Its Rust crates are build inputs for these distributions.

For the public Rust API and feature selection, see [Lemma Engine](../../README.md). For the native language server and OpenAPI tools, see the [CLI](../../../cli/README.md).

Run the binding tests from the repository root in the Nix shell.

```bash
cargo nextest run --manifest-path engine/packages/bindings/Cargo.toml -p engine-old
```
