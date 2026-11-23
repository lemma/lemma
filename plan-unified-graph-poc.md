# Plan: the new core

The new core replaces the engine. Lean is the specification, Rust is the implementation, and Aeneas connects the two: Charon and Aeneas translate the Rust to Lean, and proofs show that the translation refines the specification.

Branch: `poc/unified-graph`, in the main worktree. Nothing is pushed without being asked for.

## Principles

1. **The specification is the minimal semantics of the IR** (`core/CORE.md`, `core/lean`). The front end lowers surface constructs (`core/SUGAR.md`).
2. **The engine is never evidence.** Authority is the specification, the user's decisions, and correctness.
3. **The whole new engine complies with what Charon and Aeneas translate.** There is one crate, `core`. No part of it is excluded or marked opaque to get a translation, and it ends with no external dependencies.
4. **Failures stay visible.** A code step starts from a theorem about its part that fails, and ends when `xtask verified` passes for that part. Translation failures of code that no step has reached yet are left alone. `xtask translate`, the translation of the whole crate, is not run until the plan is done: it is the final check.
5. **Complying is not proven.** A part is proven when a theorem about its translation is proven.
6. **Proofs use no axiom** beyond `propext`, `Classical.choice` and `Quot.sound`, and no `sorry`.

## Layout

Now:

| Path | What it is |
|---|---|
| `core/lean` | The specification. The theorems are stated in `Statements.lean`, not proven. |
| `core/ir` | Crate `lemma-ir`: program, checker and demand analysis, in the subset Aeneas translates. No evaluator. |
| `core/verified` | The Lake package for the proofs linking the Rust to the specification. Empty: the proofs against the old specification were removed, and step 4 writes the new ones. |
| `core/src` | Crate `lemma-core`: parser, elaborator, queries, and its own checker and evaluator. Not proven, and does not use `core/ir`. |
| `engine/`, `compare/` | The current engine, and the comparison of the two. |

Target: `core/src` (one crate, `core/ir` folded in), `core/lean`, `core/verified`, with `core/tests`, `core/benches` and `core/documentation`. `cli`, `openapi`, the LSP and the language packages are shells around it: files, HTTP, JSON, editors.

## Steps

| # | Step | State |
|---|---|---|
| 1 | Design in `CORE.md`, `SUGAR.md` and the user documentation | Written, findings in the Lean and `CORE.md` open |
| 2 | Lean definitions in `core/lean` | Written and building, six findings open |
| 3 | Prove the theorems of the specification | Not started |
| 4 | Fold `core/ir` into `core/src`; checker against the new specification; proof 2 | Not started |
| 5 | Bring `spec-ir` into this branch | Done |
| 6 | The front end uses the proven checker; delete the old `core/src/check.rs` | Not started |
| 7 | Evaluator and request evaluation; proof 3; delete the old `core/src/eval.rs` | Not started |
| 8 | Primitives; proof 4 | Not started |
| 9 | Surface model in Lean, compliant elaborator; proof 5 | Not started |
| 10 | Compliant parser and request intake | Not started |
| 11 | Delete `engine/` and `compare/` | Not started |

### Lean first

Until step 3 is done, work is in `core/lean` only, with `core/CORE.md` where the two must agree. No Rust changes, and neither Charon, Aeneas, `xtask verified` nor `xtask translate` runs. The check is `lake build` in `core/lean`: no warnings, no `sorry`, only the standard axioms.

The refinement proofs (2 to 5) are about the Lean that Aeneas generates, so they come after, from step 4.

### Steps 1 and 2: finish the specification

The consistency review at `7fd0d67` confirmed 28 findings (`../lemma-wt/consistency-findings.json`). Its verifiers refuted none, so each finding is checked again before it is fixed. Six are about the Lean and `CORE.md`, and come before the proofs:

- L1: `Termination` is false as stated: the Lean ranking exempts the root binding of an implicit, so it accepts a program whose evaluation does not end (`Typing.lean:842`). `CORE.md` 6.2 is right.
- L2: theorem 1 does not cover the elements of list results and the fields of instance results.
- L3: `ChangePoints` says nothing about an evaluation that is `stuck`.
- L4: the lemma of sites leaves out request rows.
- L5: `CORE.md` and the Lean analyse a request list of ranges differently.
- L6: `CORE.md` and the Lean differ in the occurrence a projection of a result demands.

The 14 findings on `SUGAR.md` belong to steps 6 and 9. Eight of them are about the row lowering, which is redesigned there. Version coverage follows the documentation: a consumer in force on dates when a spec it uses unpinned does not exist is a planning error. The documentation findings are fixed when the new engine replaces the old one; those in `engine/documentation` are reported, not fixed.

### Step 3: the theorems

Type soundness with its corollaries, termination, veto provenance, explanation faithfulness, stability and intake, change points, range order, the lemma of sites (determinism holds by construction). Each has an example that shows its hypotheses can be met.

### Step 4: one crate, and the checker

`core/ir` moves into `core/src` before proof 2 is redone, because the move renames everything in the generated Lean. The checker is extended to the new specification: ranges, origins in types, unit sets, every rejection reported, and it is proven sound and complete. `xtask verified` passes again at the end of this step.

### Steps 6 to 10: code

Each step adds its part to what `xtask verified` translates (Charon can start from one module), states its theorem, and makes both pass. Code that a step replaces is deleted in that step.

- **Evaluator:** loops over an explicit work stack. Proof 3 also covers explanation.
- **Primitives:** rationals, big integers, dates, approximate functions.
- **Elaborator:** proven to preserve the meaning that the surface model gives a spec.
- **Parser and intake:** text as bytes and names as ids, since Aeneas treats `String` as opaque. `chrono`, `rust_decimal`, `serde` and `indexmap` leave `core`.

### Step 11: deletion

`cli`, `openapi`, the LSP, Hex and the fuzz targets depend on `lemma-engine`. `engine/` can only be deleted once they no longer do; moving them is out of scope of this plan.

## First translation

Measured at `7fd0d67`. Charon translates all of `core/src`, without its warnings-as-errors flag. Aeneas does not: it reports over 2,500 errors and crashes, so the list is incomplete. Causes seen: returns, breaks and continues out of loops (24 functions), function-pointer types, trait objects, a closure in a recursive group, iterator adapters, lifetime constraints, and items of the standard library and `serde`. Module by module, 14 of 21 were run and none translated cleanly. The measurement is not repeated until the plan is done.

## Out of scope

- A theorem for the parser. The parser complies (step 10) and is tested.
- Where the parts of `engine/` that stay move to, and the published name of `core`.

Deferred: bounded pins, the branch name, `AGENTS.md` after the switch.

## Rules

- Every command runs through `nix develop`.
- `engine/` is not changed. A bug found in it is reported.
- Invalid input returns `Err` with a span, a missing value is a veto, an impossible state panics with `BUG:`. An unfinished path is `todo!()`.
- Commits go on this branch only, without attribution lines.

## History

This file was the plan of the proof of concept, in phases. Comments in `core/src` refer to its phases 1 (core implementation), 2 (queries) and 4 (elaboration), which were implemented in `core/src`. The differential oracle of that plan was deleted: the Aeneas proofs take its place.
