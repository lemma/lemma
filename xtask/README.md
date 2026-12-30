# xtask

Workspace automation from the repo root.

| Command | Alias | Purpose |
|---------|-------|---------|
| `cargo run -p xtask -- [precommit] [--coverage] [--fuzz]` | `cargo precommit [--coverage] [--fuzz]` | Check formatting, unfinished code, recursion, Clippy, isolated features, WebAssembly, versions, Elixir, editor extensions, Core proofs, functional tests including allocations, package contents, npm and dependency policy. Add `--coverage` to generate both reports or `--fuzz` for the five-minute campaign. |
| `cargo run -p xtask -- scaling` | | Run the planning time limits serially, then exercise both 10,000-level recursive lists. |
| `cargo run -p xtask -- versions-verify` | `cargo verify` | Ensure release version matches everywhere (see below) |
| `cargo run -p xtask -- versions-bump <semver>` | `cargo bump <semver>` | Bump `[workspace.package] version` and all mirrored copies, then `cargo update --workspace`, `mix deps.get` (hex), `npm install --package-lock-only` (vscode) |
| `cargo run -p xtask -- versions-diff [semver]` | `cargo changelog [semver]` | `git fetch --tags`, then `git diff --stat`, `git log`, then `git diff`. **No arg:** latest release tag (`lemma-v*`, or legacy `cli-v*`) → **working tree** (includes uncommitted changes); log is `tag..HEAD`. **`versions-diff <semver>`:** previous tag → requested version's tag on history only. |
| `cargo benchmarks <engine\|logistics\|cli\|all>` | `cargo run -p xtask -- benchmarks <suite>` | Run benchmark suites and write under `cli/documentation/reference/benchmarks/`. `engine`: Criterion evaluate/outputs + Python harness + `memory` → `engine.md`. `logistics`: embedded + external-catalog ladder → `logistics.md`. `cli`: `http_evaluate` + `engine_profile` → `cli.md`. `all`: engine, then logistics, then cli. Keep engine `FIXTURES` in `xtask/src/benchmarks/engine.rs` synced with `engine/benches/common/mod.rs`; CLI cases in `xtask/src/benchmarks/cli.rs` synced with `cli/benches/*.rs`. |
| `cargo coverage <engine\|cli\|all> [--check]` | | Generate reports under `target/coverage/` with the Nix nightly toolchain. Set `NEXTEST_TEST_THREADS` to control parallelism. `--check` compares existing local reports with their inputs. |
| `cargo fuzzing [--seconds <n>]` | `cargo run -p xtask -- fuzzing [--seconds <n>]` | Run `engine/fuzz` only (not the full precommit gate). Default budget is 1 hour total; `fuzz_parser` gets half and the other targets share the rest. `cargo precommit --fuzz` still splits its 5 minutes evenly. Pass `--seconds <n>` to override the long-run budget. Uses nightly + `cargo-fuzz`, `lemma.dict`, and for `fuzz_parser` a writable `corpus/fuzz_parser` (first), curated `seeds/fuzz_parser`, and `seeds/fixtures` refreshed from real `.lemma` documents (files over 32KiB are skipped). Every target runs with `-timeout=10`, so an input that runs longer is reported as a crash instead of spending the budget. Named `fuzzing` so it does not clash with `cargo-fuzz`'s `cargo fuzz`. |
| `bash xtask/check-engine-layers.sh` | | Package the engine (or pass `--use-packaged` immediately after building the release archives), compile three independent release applications outside the checkout, and compare the results of a direct IR calculation and the source and artifact applications. Reports normal dependency counts and stripped executable sizes. |
| `cargo run -p xtask -- verified [--fresh\|--fingerprint\|--record\|--ci]` | | The verified-core step of precommit reuses a matching local success unless forced. On a full run, `charon cargo --preset=aeneas` on `engine/verification/extraction` writes `target/verified/lemma_ir.llbc`, `aeneas -backend lean` translates it into `engine/verification/lean/Generated` (regenerated on a full run, never committed), then `lake exe cache get` and `lake build` in `engine/verification/lean`. Fails when Charon or Aeneas reports an error, warning or unsupported item, when the translation is not exactly `Generated/Types.lean` and `Generated/Funs.lean` or contains `sorry`, `admit`, `axiom` or `opaque`, on any Lean `warning:` or `error:` line outside `Generated/`, and when a `#print axioms` report in `Proofs/Axioms.lean` names an axiom other than `propext`, `Classical.choice` and `Quot.sound` or any listed report is missing. The gate also audits the axioms of every theorem and axiom in the specification and proofs and runs `leanchecker --fresh` on a module importing every generated, specification and proof file. Charon, Aeneas and `elan` come from `flake.nix`. |
| `cargo run -p xtask -- translate` | | `charon cargo --preset=aeneas` and `aeneas -backend lean` on `engine/src/core` through the unpublished `engine/verification/extraction` harness, into `target/verified/ir`. Nothing is excluded: what Aeneas cannot translate is the work list, and the command fails until the translation is exactly `Generated/Types.lean` and `Generated/Funs.lean` without `sorry`, `admit`, `axiom` or `opaque`. Not part of precommit. |
| `cargo run -p xtask -- zed check` | | The Zed step of precommit: tree-sitter CLI exact **0.27.1**, `tree-sitter generate` compared byte-for-byte with the committed grammar `src/`, `tree-sitter test`, `tree-sitter parse` of every fixture `.lemma` (any ERROR/MISSING node fails), then `cargo fmt --check`, `clippy --target wasm32-wasip2 -D warnings`, `nextest`, and `build --release --target wasm32-wasip2` of `cli/packages/zed` (all `--locked`; warning lines are errors). |
| `cargo run -p xtask -- zed grammar-rev` | | Set `[grammars.lemma] rev` in `cli/packages/zed/extension.toml` to the last commit that touched `grammars/tree-sitter-lemma` (the grammar directory must be committed and clean). |
| `cargo run -p xtask -- llms` | | Regenerate `cli/documentation/llms.txt` from `cli/documentation/mcp/guide/*.md`. Checked-in copy must match engine embed (`cli/tests/integrations/llms_txt.rs`). |
| `cargo run -p xtask -- schema [--check]` | | Regenerate `engine/schemas/api.v1.json`. With `--check`: fail if the checked-in copy differs from the generated schema (never writes; used by `engine/tests/api_schema.rs`). |

Aliases are in [`.cargo/config.toml`](../.cargo/config.toml) (`-q` on bump/verify/changelog reduces Cargo noise).

### Local Core verification

`cargo precommit` and `cargo run -p xtask -- verified` share a local cache in `target/verified/success/`. A hit skips extraction, translation, the Lean build, the axiom audits and kernel replay. Other precommit checks still run. To force a full local run, use `cargo run -p xtask -- verified --fresh`.

The [cache key](src/verified/cache.rs) hashes working-tree contents, including new Core and Lean files, the extraction harness, verification tools and configuration, dependency pins, tool versions and relevant environment settings. Editing a spec, the compiler, CLI code or documentation alone leaves the key unchanged. While the extraction harness has no dependencies, local verification ignores Cargo.lock and the workspace dependency table. Changes to inherited workspace settings still invalidate the cache. The two generated Lean files must still match the successful translation, and Lake dependency checkouts must be clean at the pinned revisions.

A failed or interrupted verification cannot publish a success. The cache trusts the local workspace and build directory. Do not copy receipts between machines or use them as proof artifacts.

### GitHub Actions

[Quality](../.github/workflows/quality.yml) requires four jobs on every pull request and push to `main`. Functional checks and fuzzing, Core verification, scaling tests and coverage run independently. Download the `coverage` artifact from the run. Local `cargo precommit` still includes verification.

The full engine runs the Core unit tests once during precommit. A direct `cargo nextest run --workspace` includes the extraction harness and scaling cases. Isolated builds check the feature interfaces and runtime behavior. The extraction library points to the same Rust files and is compiled by Clippy and Charon. The ordinary suite keeps the smaller recursive cases and the functional dependency test in `load_scaling`. Scaling runs without coverage instrumentation.

Run `cargo run --locked -p xtask -- verified --record` in the Nix shell after changing Core or its verification inputs. This forces full verification. Only a successful run with stable inputs, matching generated files and pinned Lake dependencies writes [the portable fingerprint](../engine/verification/core.sha256). Commit that file with the changes. Reviewers must confirm the verification run when approving a changed fingerprint. Anyone able to change the file can also write a matching digest by hand.

Quality runs `cargo run --locked -p xtask -- verified --ci`. An exact match skips Core verification. A missing, malformed or stale fingerprint triggers full verification. Either way the other jobs run. The portable digest includes the source files, verification workflow, verification tooling and dependency pins. Machine-specific tool paths and environment variables stay in the local cache key. Use `--fingerprint` to print the portable digest, or `--fresh` to verify independently without updating the tracked file.

**Precommit prerequisites:** `nix develop` from the repo flake (Rust from `rust-toolchain.toml`, rustup-linked `lemma` / `lemma-nightly`, cargo-nextest, cargo-deny, cargo-fuzz, cargo-llvm-cov, wasm-pack exact **0.15.1**, Node 24, Elixir/Mix, `elan`, Charon and Aeneas from the pinned Aeneas flake input, git). The first `verified` run fetches the Lake dependencies of `engine/verification/lean` (Aeneas' Lean library and Mathlib's prebuilt cache). [`cargo-llvm-cov`](https://github.com/taiki-e/cargo-llvm-cov) is only needed to regenerate coverage reports (`cargo coverage all`). `cargo precommit --coverage` generates both reports. Mix and VS Code packaging via xtask always run (not path-gated).

Release version must match in:

- `Cargo.toml` (`[workspace.package]`)
- Exact path dependency versions in the CLI, browser, OpenAPI and native binding manifests
- `engine/packages/elixir/mix.exs` (`@version`)
- `engine/README.md` (quick-start `lemma-engine = "…"`)
- `cli/packages/vscode/package.json` (`version`)
- `cli/packages/zed/extension.toml` (`version`), `cli/packages/zed/Cargo.toml` (`[package] version`; bump also runs `cargo update --workspace` there), `cli/packages/zed/grammars/tree-sitter-lemma/tree-sitter.json` (`metadata.version`, followed by regenerating the parser in `src/`)

`versions-verify` also requires `[grammars.lemma] rev` in the Zed `extension.toml` to be an ancestor of `HEAD` that contains the grammar, with no grammar changes between `rev` and `HEAD` (see `cargo run -p xtask -- zed grammar-rev`). Tool versions (tree-sitter, wasm-pack) come from `flake.nix`; precommit checks them at run time, and CI runs inside `nix develop`.

Merge release (and any grammar-changing) pull requests into `main` with a merge commit. Squash and rebase merges give the branch's commits new SHAs, so the pinned grammar `rev` stops being an ancestor of `main` and `versions-verify` fails there.

Single source of truth for those paths: [`src/versions.rs`](src/versions.rs) module `tracked`.


## Release packages

Cargo publishes `lemma-engine` first and `lemma` second. Run
`cargo package --locked --allow-dirty -p lemma-engine -p lemma` to verify both
archives together before publication. Run `bash xtask/check-engine-layers.sh`
to compare stripped consumer sizes, dependency counts and execution results.

The Hex release runs `cargo run -p xtask -- hex-standalone` in a clean release checkout.
It pins the native source dependencies to the checked-out Git revision and inlines
the binding workspace settings. Building the Hex package from source requires
access to that revision. The browser and native adapters are unpublished.
