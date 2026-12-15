---
nav_title: Contributing
parent: Community
nav_order: 10
---

# Contributing

Open issues, propose language changes, improve docs, or build examples around real rules. Pull requests are welcome.

## Setup

Install [Nix](https://nixos.org/download/), then:

```bash
git clone https://github.com/lemma/lemma
cd lemma
nix develop
cargo nextest run --workspace
```

`nix develop` provides the full toolchain (Rust, Node, Elixir, wasm-pack, cargo-nextest, cargo-deny, cargo-fuzz, cargo-llvm-cov). Do not mix host mise/pacman/`cargo install` toolchains. With [direnv](https://direnv.net) and [nix-direnv](https://github.com/nix-community/nix-direnv), the checked-in `.envrc` (`use flake`) enters the shell on `cd` and keeps it safe from Nix garbage collection. CI runs every toolchain step inside `nix develop` too. `cargo install --path cli` inside the shell installs to `~/.cargo/bin`. See [AGENTS.md](../../../AGENTS.md) (Toolchain) and [flake.nix](../../../flake.nix).

### Optional pre-push hook

To run bare `cargo precommit` (via `nix develop`) before every `git push`:

```bash
git config core.hooksPath .githooks
```

That is per-repo and opt-in. There is no skip env var. CI still runs `cargo precommit --coverage --fuzz` (PRs to `main`) and `--coverage` (push to `main`).

## Making changes

1. Write a test first
2. Make your changes
3. Run before submitting (from repo root):

   ```bash
   cargo precommit
   ```

   That is the local gate. Pull requests to `main` run `cargo precommit --coverage --fuzz`. Push to `main` runs `cargo precommit --coverage`. The gate: versions-verify, Hex `mix precommit`, VS Code `npm ci` + `npm audit --audit-level=low` + package, fmt, clippy (`--all-features`), nextest (including ignored benches), WASM npm build+test, cargo-deny. `cargo package --list` of the crates.io crates fails on a `warning:` line (package-set hygiene; release bottom-up publish owns registry compile). `--coverage` runs `cargo coverage all --check`. `--fuzz` runs 5 minutes total across `engine/packages/bindings/fuzz` targets. All tools come from `nix develop`. Regenerate coverage with `cargo coverage all` when engine or CLI sources change. `cargo nextest` alone is Rust tests only.

### Release version (maintainers)

The workspace release is `[workspace.package] version` in the root `Cargo.toml`. The same number must appear in path-dep pins, Hex `mix.exs`, `engine/README.md` Cargo example, and the VS Code extension `package.json` (see `xtask/src/versions.rs` module `tracked`).

- **`cargo bump <semver>`**: update all locations, then refresh `Cargo.lock` (`cargo generate-lockfile`), Hex `mix.lock` (`mix deps.get`), and VS Code `package-lock.json` (`npm install --package-lock-only`).
- **`cargo verify`**: confirm everything matches (`versions-verify` is also the first step of `cargo precommit`).

Do not hand-edit those copies unless you keep them in sync.

## Pull requests

A pull request to `main` runs `cargo precommit --coverage --fuzz`. Push to `main` runs `cargo precommit --coverage`. That must pass.

## Project structure

The release publishes two Cargo packages.

- `engine/` contains `lemma-engine`. The layers in `src/core`, `src/runtime` and `src/compiler` correspond to its Cargo features.
- `engine/verification/extraction` points Charon at `engine/src/core/lib.rs`. The Lean specification and proofs live in `engine/verification/lean`.
- `engine/packages/` contains the Elixir and npm distributions and their unpublished binding workspace.
- `cli/` contains `lemma`, including the HTTP server, MCP, LSP and OpenAPI.
- `cli/packages/` contains the npm CLI distribution and VS Code and Zed extensions.
- `xtask/` owns build checks, verification and release tooling.

## Testing

### Unit and integration tests

```bash
cargo nextest run --workspace
```

Hex NIF (ExUnit):

```bash
cd engine/packages/elixir && mix test
```

See [engine/packages/bindings/tests/README.md](https://github.com/lemma/lemma/blob/main/engine/packages/bindings/tests/README.md) (catalog + semantics audit) and [cli/tests/README.md](https://github.com/lemma/lemma/blob/main/cli/tests/README.md).

### Fuzz testing

Pull requests to `main` check committed coverage reports, then run 5 minutes of fuzz total:

```bash
cargo precommit --coverage --fuzz
```

Requires nightly Rust and `cargo-fuzz`. Local long campaign (1 hour total, half of it on `fuzz_parser`, from repo root):

```bash
cargo fuzzing
# or: cargo fuzzing --seconds 300
```

Manual single-target run:

```bash
cd engine/packages/bindings/fuzz
cargo +nightly fuzz list
mkdir -p corpus/fuzz_parser
cargo +nightly fuzz run fuzz_parser corpus/fuzz_parser seeds/fuzz_parser -- -max_total_time=60 -dict=lemma.dict -max_len=65536
```

### WASM build and test

`cargo precommit` runs these from `engine/packages/npm` automatically. To run manually:

```bash
cd engine/packages/npm
node build.js   # wasm-pack → lemma.bindings.js; copies entrypoints and lsp-client
node test.js
```
