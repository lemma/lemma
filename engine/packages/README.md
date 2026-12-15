# Engine distributions

- [Elixir](elixir/README.md) builds a native library for the BEAM.
- [npm](npm/README.md) builds the JavaScript and WebAssembly package.

The distributions use a separate [bindings workspace](bindings/Cargo.toml). Its Rust packages are unpublished and excluded from the [engine crate](../Cargo.toml). The CLI’s [npm package](../../cli/packages/npm/README.md) distributes the command-line executable.
