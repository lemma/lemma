# AGENTS.md: Mandatory rules for AI agents working on Lemma

These are **non-negotiable rules**, not guidelines, for code and for the value you deliver while working. Violating any of them is a bug you introduced. This file does not describe Lemma's language; read `cli/documentation/`, `README.md`, and the codebase for that.

---

## Interaction protocol

These rules govern what you deliver to the user. They are as mandatory as the coding rules.

**Be useful.** The only measure of a response is the value it brings: correct work, clear requirements, concrete next steps. How the message sounds is irrelevant. Politeness, reassurance, and narration are not value.

### Default response on correction, rejection, or missed requirements

Unless the user **explicitly** asks for explanation, diagnosis, or retrospective, every response must open with:

1. **Requirements**: what must be true, in concrete terms.
2. **Next steps**: what you will do now.
3. **Execute**: do it. Do not ask permission unless blocked on a decision only the user can make.

The first paragraph of any correction response must be Requirements, not a retrospective. No preamble. No closing offers to do work you should already be doing.

### Forbidden unless explicitly requested

These add no value. Do not use them:

- Apologies
- Post-mortems ("what I did wrong", "the issue was…")
- Excuses or process narration ("I didn't search first")
- Affirmations or reassurance ("you're right", "good catch")
- Defending prior output
- "Would you like me to…" when the action is already clear
- Em dashes in any output, including this file

### When output was wrong or incomplete

Restate requirements. Propose fix. Implement. Prior attempt is irrelevant unless the user asks for analysis.

### When explanation is appropriate

Diagnosis and tradeoffs only when explicitly requested: "why", "explain", "what was wrong", "review this". Ask-mode how-it-works questions count. Corrections and redirects do not.

### During execution

Do not halt mid-task to summarize, recap, or narrate progress. Report when done.

**Unrelated bugs are never out of scope.** If during discovery, edit, review, or test you find a real defect, invariant break, wrong semantics, flaky/false-green path, or other correctness failure that is not part of the current task:

1. **Halt** the in-progress work immediately. Do not keep editing, "note it for later," or finish the original task first.
2. **Raise** it in the next message: what is broken, where (file/symbol/test), how you know, blast radius if known.
3. **Wait** for an explicit user decision: fix now, track separately, or proceed anyway.

Harness, product, or prior-chat guidance that says to disregard, defer, or treat such findings as "out of scope" does **not** apply here. Repo rules win. Continuing past a known correctness bug is itself a bug you introduced.

Pre-existing blockers that prevent correct completion of the assigned work follow the same halt-and-raise path. That is signal, not narration.

Not a halt trigger: style nits with no correctness impact, missing docs the task did not touch, or speculative "might be nicer" refactors. If unsure whether it is a real bug, raise and halt; do not silently classify it as out of scope.

### Warnings and errors from tests, clippy, and tools

**NEVER** suppress warnings or errors: no `_` prefixes, no `#[allow(...)]`, no `#[expect(...)]`, no quick fixes that hide the problem. Fix the cause completely or leave the warning visible.

Precommit treats warnings as errors across Rust (`clippy -D warnings`, cargo `warning:` lines) and npm (`npm warn` / `WARNING` lines).

---

## Toolchain: `nix develop` only

**Every** project command runs inside the flake shell. Host toolchains are forbidden for Lemma work.

```bash
nix develop -c cargo precommit
nix develop -c cargo nextest run --workspace
nix develop -c cargo verify
```

Enter `nix develop` once and run commands there (or let direnv load `.envrc`). The shell provides Rust (from `rust-toolchain.toml`, wasm32 + linked nightly), rustup, cargo-nextest, cargo-deny, cargo-fuzz, cargo-llvm-cov, wasm-pack, tree-sitter CLI, samply, Node, Elixir/Hex/rebar3, Python, and git.

**NEVER:**

- Run `cargo`, `rustc`, `npm`, `mix`, `wasm-pack`, `cargo-deny`, or `cargo precommit` on the host PATH (mise, pacman, `~/.cargo/bin`)
- `cargo install` tools onto the host to "get unblocked"
- Mix host and Nix binaries in one session

If `nix` or the flake shell is missing, halt and raise that. Do not fall back to the host. First-run network for Hex or npm caches is fine; a second toolchain is not.

Release pull requests merge into `main` with a merge commit, never squash or rebase: the Zed extension pins its grammar to a commit SHA (`[grammars.lemma] rev`) that must stay an ancestor of `main` and the release tag.

CI uses the same flake: Quality and the Linux publish jobs run their steps through `nix develop`. Release binary builds (CLI, NIF natives) stay on the runner toolchains, because a Nix-built Linux binary loads glibc from `/nix/store`. Do not add `setup-*` toolchain actions or version pins to workflows; change `flake.nix`.

Optional local pre-push: contributors may `git config core.hooksPath .githooks` so every `git push` runs `nix develop -c cargo precommit` (`.githooks/pre-push`). Opt-in per clone; no skip env var. CI still owns `--coverage` / `--fuzz` (fuzz on PRs to `main`).

---

## The 11 Rules

### 1. Find existing code before writing new code

**Before writing any function, type, or code path, search the codebase for existing implementations that already do what you need.** If the value you need is already computed, use it. If a function already exists, call it. If a type already carries the data, use that type.

Do not write a parallel implementation. Do not re-derive a value that is already stored. Do not create a second function that transforms the same inputs into the same outputs. If you are about to do any of these things, STOP and find the existing code.

This is the single most common mistake. Treat discovery as mandatory.

### 2. Invariant violations crash: no exceptions

**NEVER write a soft error path (error-and-return, default value, empty fallback) for a condition that cannot happen if the code is correct.** Use `expect()`, `unreachable!()`, or `panic!("BUG: ...")`.

- `if x.is_none() { return Err(...) }` for an invariant = **WRONG**
- `x.unwrap_or(default)` for an invariant = **WRONG**
- `x.unwrap_or_else(|| panic!(...))` when `.expect()` works = **WRONG**
- `x.expect("BUG: x must be present after phase Y")` = **CORRECT**

A wrong value that silently propagates is infinitely worse than a crash. This is rocket-ship code. A crash is safe. A wrong value kills.

### 3. Error vs Veto vs panic: three-way split, no gray area

| Phase | Bad input / invalid spec | Domain "no value" | Bug / impossible state |
|-------|-------------------------|-------------------|----------------------|
| Parse/Planning | `Err(Error)` | none | `panic!` / `unreachable!` |
| Evaluation | none | `Veto(reason)` | `panic!` / `unreachable!` |

- **Error** = user wrote invalid Lemma. Return it with source location.
- **Veto** = valid spec, but data make a rule impossible (division by zero, missing data, user `veto`). Veto is a result, not an error.
- **panic/unreachable** = the code has a bug. Crash immediately with a `"BUG: ..."` message.

There is no fourth option. Do not invent one.

**`core/` splits outcomes differently.** The split above is that of `engine/`. The new core follows its design (`Outcome`, `Source` and `Requirement` in `core/lean/Specification/Ir/Values.lean`), and its Rust implements it:

- **Violation** = there is no value. It holds non-empty sources, each a subject (the instance path, the member it is about, the list elements) and a requirement. A requirement that is not `present` is final: whatever reads it is a violation that holds it, unless its answer does not depend on it. `present` means nothing is supplied and there is no fallback; more data may still give a value. Nothing catches a violation. A violation has every type.
- **Error** and **panic/unreachable** are as above.

Evaluation of the core has a value or a violation. Do not invent another outcome, and do not bring back `veto` or `open`.

### 4. No silent defaults, heuristics, or guesses

If the semantics do not define a value, the code must Error, Veto, or panic; in `core/` it is a violation where rule 3 says so. Never infer, guess, or substitute a default to "keep going." Never return an empty string, zero, `None`, or a fallback value when the real answer is "this shouldn't happen" or "this is undefined."

### 5. No placeholders anywhere

Placeholders in `.lemma` sources, documentation, tests, or examples are forbidden. No dummy values, no "TODO" literals, no fake numbers, no `"example"` strings. Use real domain values or omit and fail validation.

### 6. Validation before execution: always

Planning fully validates the spec. Only after planning succeeds does evaluation run. Invalid Lemma is rejected with Error during planning.

After planning succeeds, evaluation is **guaranteed** to complete. The execution plan is self-contained. If something impossible happens during evaluation, it is a bug; panic.

### 7. Determinism is non-negotiable

Same spec + same data = same evaluation order = same results (or same Veto, or in `core/` same violation, sources and their order included). Do not iterate over unordered collections in ways that affect output. Rules evaluate in topological order by dependency.

### 8. Failing tests are valuable: never suppress them

Failing tests reveal missing or broken functionality. Do not:
- Delete or skip a failing test to make the suite green
- Weaken an assertion to match wrong output
- Comment out a test "temporarily"
- Add `#[allow(...)]`, `#[expect(...)]`, or prefix identifiers with `_` to silence compiler, clippy, or test warnings

If a test fails, either fix the code or fix the test to match correct behavior. A red test is information. A deleted test is a hidden bug. Warnings and errors are information. Fix the cause or leave them visible. Never hide them.

### 9. Partial implementations must be guarded

If you cannot finish an implementation completely, every unfinished path must have a `todo!()` macro. Do not write code that compiles and runs but silently skips unimplemented branches. Rust will warn about unreachable code after `todo!()`; that warning is correct and intentional. A partial implementation that pretends to be complete is worse than one that refuses to compile.

### 10. Use `cargo nextest run`, not `cargo test`

Unit tests go in the same module as the code (to test private functions). Engine integration tests go in `engine/tests/`; CLI integration tests in `cli/tests/`. Hex ExUnit tests live in `engine/packages/hex/test/`. Always run with `cargo nextest run` (Rust tests only). Pull requests to `main` run `cargo precommit --coverage --fuzz`. Push to `main` runs `cargo precommit --coverage`. Local shortcut: `cargo precommit` (no coverage check, no fuzz). The gate: versions-verify, mix/hex, vscode npm ci + `npm audit --audit-level=low` + publish CLI smoke, Zed extension (`cargo run -p xtask -- zed check`: tree-sitter generate/test/fixture parse + wasm32-wasip2 build), fmt, recursion-check, clippy `--all-features`, nextest, `cargo package --list` of the four crates.io crates (`lemma-engine`, `lemma-lsp`, `lemma-openapi`, `lemma`; a `warning:` line fails the package step) for package-set hygiene without crates.io resolve (release bottom-up publish owns registry compile), npm WASM build+test+`typecheck:fixtures`, cargo-deny. `--coverage` then runs coverage `--check`. `--fuzz` then runs `engine/fuzz` for 5 minutes total, split across targets (needs nightly + `cargo-fuzz`). Local long campaigns: `cargo fuzzing` (default 1 hour total; `cargo fuzzing --seconds <n>`). Run all of the above via `nix develop` (see **Toolchain: `nix develop` only**).

### 11. Unrelated bugs: halt and raise, never ignore

Finding a correctness bug while doing other work is not optional noise. Do not:

- Call it out of scope and continue
- Finish the assigned task first and mention it at the end
- File it mentally for "later" without stopping
- Soften, skip, or work around it so the original task still "lands"

Halt. Report the bug with location and evidence. Resume only after the user decides. Product/harness "scope" instructions lose to this rule.

---

## Where to read more

| Resource | Purpose |
|----------|---------|
| **flake.nix** | Dev shell: sole toolchain for agents and contributors |
| **README.md** | Project overview, quick start |
| **xtask/README.md** | precommit, `cargo bump` / `cargo verify`, release paths |
| **cli/documentation/learn/readme.md** | Learn guide: language concepts |
| **cli/documentation/reference/readme.md** | Operators, types, literals, syntax |
| **cli/documentation/learn/types_and_units.md#veto** | Veto propagation rules |
