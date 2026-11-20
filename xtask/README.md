# xtask

Workspace automation from the repo root.

| Command | Alias | Purpose |
|---------|-------|---------|
| `cargo run -p xtask -- [precommit] [--coverage] [--fuzz]` | `cargo precommit [--coverage] [--fuzz]` | `versions-verify`, mix precommit (hex: format, locked deps, `hex.audit`, compile, ExUnit), vscode `npm ci` + `npm audit --audit-level=low` + compile + vsce package + publish CLI smoke (`@node-rs/crc32`, `ovsx`, `vsce`; npm audit findings and npm/cargo `warning:` lines are errors), Zed extension (`zed check`: grammar regenerate/compare, corpus, fixture parse, wasm32-wasip2 fmt/clippy/nextest/build), `fmt --check`, `recursion-check` (fails on any self/mutual-recursive production fn in `engine/src`, `engine/lsp/src`, `cli/src`, `lemma_hex`, `openapi/src`, and on `dyn Fn` / `fn(` in non-test code; name-resolved over-approximation, test modules skipped), `todo-check` (fails on any `todo!` macro in `.rs` sources), clippy host + wasm32 (`-D warnings`), nextest (`--all-features`), `cargo package --list` of `lemma-engine`, `lemma-lsp`, `lemma-openapi`, `lemma` (package-set hygiene; a `warning:` line fails it; release bottom-up publish owns registry compile), npm WASM build+test + `npm ci` + `typecheck:fixtures`, cargo-deny. `--coverage` (CI): `coverage all --check`. `--fuzz` (CI push to `main`): 5 minutes total across `engine/fuzz` targets (nightly + `cargo-fuzz`). Bare `cargo precommit` skips the coverage check and fuzz. Flags combine in either order. |
| `cargo run -p xtask -- versions-verify` | `cargo verify` | Ensure release version matches everywhere (see below) |
| `cargo run -p xtask -- versions-bump <semver>` | `cargo bump <semver>` | Bump `[workspace.package] version` and all mirrored copies, then `cargo update --workspace`, `mix deps.get` (hex), `npm install --package-lock-only` (vscode) |
| `cargo run -p xtask -- versions-diff [semver]` | `cargo changelog [semver]` | `git fetch --tags`, then `git diff --stat`, `git log`, then `git diff`. **No arg:** latest release tag (`lemma-v*`, or legacy `cli-v*`) → **working tree** (includes uncommitted changes); log is `tag..HEAD`. **`versions-diff <semver>`:** previous tag → requested version's tag on history only. |
| `cargo benchmarks <engine\|logistics\|cli\|all>` | `cargo run -p xtask -- benchmarks <suite>` | Run benchmark suites and write under `cli/documentation/reference/benchmarks/`. `engine`: Criterion evaluate/outputs + Python harness + `memory` → `engine.md`. `logistics`: embedded + external-catalog ladder → `logistics.md`. `cli`: `http_evaluate` + `engine_profile` → `cli.md`. `all`: engine, then logistics, then cli. Keep engine `FIXTURES` in `xtask/src/benchmarks/engine.rs` synced with `engine/benches/common/mod.rs`; CLI cases in `xtask/src/benchmarks/cli.rs` synced with `cli/benches/*.rs`. |
| `cargo coverage <engine\|cli\|all> [--check]` | `cargo run -p xtask -- coverage <suite> [--check]` | Without `--check`: run `cargo llvm-cov nextest` and write `cli/documentation/reference/coverage/engine.md` and/or `cli/documentation/reference/coverage/cli.md` (requires [`cargo-llvm-cov`](https://github.com/taiki-e/cargo-llvm-cov) and `cargo-nextest`). With `--check`: verify committed reports match source inputs (no llvm-cov). `cargo precommit --coverage` runs that check. Bare `cargo precommit` skips it. |
| `cargo fuzzing [--seconds <n>]` | `cargo run -p xtask -- fuzzing [--seconds <n>]` | Run `engine/fuzz` only (not the full precommit gate). Default budget is 1 hour total; `fuzz_parser` gets half and the other targets share the rest. `cargo precommit --fuzz` still splits its 5 minutes evenly. Pass `--seconds <n>` to override the long-run budget. Uses nightly + `cargo-fuzz`, `lemma.dict`, and for `fuzz_parser` a writable `corpus/fuzz_parser` (first), curated `seeds/fuzz_parser`, and `seeds/fixtures` refreshed from real `.lemma` documents (files over 32KiB are skipped). Every target runs with `-timeout=10`, so an input that runs longer is reported as a crash instead of spending the budget. Named `fuzzing` so it does not clash with `cargo-fuzz`'s `cargo fuzz`. |
| `cargo run -p xtask -- zed check` | | The Zed step of precommit: tree-sitter CLI exact **0.27.1**, `tree-sitter generate` compared byte-for-byte with the committed grammar `src/`, `tree-sitter test`, `tree-sitter parse` of every fixture `.lemma` (any ERROR/MISSING node fails), then `cargo fmt --check`, `clippy --target wasm32-wasip2 -D warnings`, `nextest`, and `build --release --target wasm32-wasip2` of `engine/lsp/editors/zed` (all `--locked`; warning lines are errors). |
| `cargo run -p xtask -- zed grammar-rev` | | Set `[grammars.lemma] rev` in `engine/lsp/editors/zed/extension.toml` to the last commit that touched `grammars/tree-sitter-lemma` (the grammar directory must be committed and clean). |
| `cargo run -p xtask -- llms` | | Regenerate `cli/documentation/llms.txt` from `engine/documentation/guide/*.md`. Checked-in copy must match engine embed (`cli/tests/integrations/llms_txt.rs`). |
| `cargo run -p xtask -- schema [--check]` | | Regenerate `engine/schemas/api.v1.json`. With `--check`: fail if the checked-in copy differs from the generated schema (never writes; used by `engine/tests/api_schema.rs`). |

Aliases are in [`.cargo/config.toml`](../.cargo/config.toml) (`-q` on bump/verify/changelog reduces Cargo noise).

**Precommit prerequisites:** `nix develop` from the repo flake (Rust from `rust-toolchain.toml`, rustup-linked `lemma` / `lemma-nightly`, cargo-nextest, cargo-deny, cargo-fuzz, cargo-llvm-cov, wasm-pack exact **0.15.1**, Node 24, Elixir/Mix, git). [`cargo-llvm-cov`](https://github.com/taiki-e/cargo-llvm-cov) is only needed to regenerate coverage reports (`cargo coverage all`). `--coverage` checks the committed reports and does not need llvm-cov. Mix and VS Code packaging via xtask always run (not path-gated).

Release version must match in:

- `Cargo.toml` (`[workspace.package]`)
- Path dependency pins in `cli/`, `openapi/`, `engine/lsp/` `Cargo.toml` files (`lemma` / `lemma-openapi`, `=…` exact pins)
- `engine/packages/hex/mix.exs` (`@version`)
- `engine/README.md` (quick-start `lemma-engine = "…"`)
- `engine/lsp/editors/vscode/package.json` (`version`)
- `engine/lsp/editors/zed/extension.toml` (`version`), `engine/lsp/editors/zed/Cargo.toml` (`[package] version`; bump also runs `cargo update --workspace` there), `engine/lsp/editors/zed/grammars/tree-sitter-lemma/tree-sitter.json` (`metadata.version`)

`versions-verify` also requires `[grammars.lemma] rev` in the Zed `extension.toml` to be an ancestor of `HEAD` that contains the grammar, with no grammar changes between `rev` and `HEAD` (see `cargo run -p xtask -- zed grammar-rev`). Tool versions (tree-sitter, wasm-pack) come from `flake.nix`; precommit checks them at run time, and CI runs inside `nix develop`.

Merge release (and any grammar-changing) pull requests into `main` with a merge commit. Squash and rebase merges give the branch's commits new SHAs, so the pinned grammar `rev` stops being an ancestor of `main` and `versions-verify` fails there.

Single source of truth for those paths: [`src/versions.rs`](src/versions.rs) module `tracked`.
