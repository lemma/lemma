# Verifying the Lemma IR

From the repository root, run `nix develop -c cargo run -p xtask -- verified`.

The unpublished [extraction harness](extraction/Cargo.toml) compiles [the engine’s IR source](../src/core/lib.rs) directly. The gate checks that source path before running Charon and Aeneas. Lean checks the translation against the [specification](lean/Specification) using the [proofs](lean/Proofs).

See the [verified contract](VERIFIED.md) for guarantees and assumptions. The [runtime](../documentation/runtime.md) and [compiler](../README.md) have separate conformance tests. The [roadmap](../documentation/ROADMAP.md#runtime-verification) describes the runtime verification scope.
