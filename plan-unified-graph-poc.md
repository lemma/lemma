# Plan: the new core

Replaced by `plan-core.md`. Kept because comments in the old `core/src` refer to it.

The new core replaces the engine. Lean is the specification, Rust is the implementation, and Aeneas connects the two: Charon and Aeneas translate the Rust to Lean, and proofs show that the translation refines the specification.

Branch: `poc/unified-graph`, in the main worktree. Nothing is pushed without being asked for.

## Principles

1. **The specification is the minimal semantics of the IR** (`core/CORE.md`, `core/lean`). The front end lowers surface constructs (`core/SUGAR.md`).
2. **The engine is never evidence.** Authority is the specification, the user's decisions, and correctness.
3. **The whole new engine complies with what Charon and Aeneas translate.** There is one crate, `core`. No part of it is excluded or marked opaque to get a translation, and it ends with no external dependencies.
4. **First the theorem, then the implementation.** The theorem is written first, without a proof and before any Rust. The implementation is then written to match it, and is done when the theorem is proven for its translation.
5. **Complying is not proven.** A part is proven when a theorem about its translation is proven.
6. **Proofs use no axiom** beyond `propext`, `Classical.choice` and `Quot.sound`, and no `sorry`.

## Guards

They keep the work on a clean proof of the new IR, instead of a proof of old code.

1. **Clean start.** The Rust of the new IR is written from `CORE.md` in its own, empty directory, and uses nothing from today's `core/src` or from `engine/`. Old code is never converted until it translates: it is replaced, then deleted. The gate fails when a translation refers to anything outside the new code.
2. **Rule for rule.** Every type and function of the new Rust names the rule of `CORE.md` it implements, and every rule is implemented once. A check in `xtask` compares both directions.
3. **Size limit.** The new Rust and its proofs each have a limit on lines, checked by the gate. The user sets the numbers before step 4 starts.
4. **Statements first.** The user approves every theorem that links Rust to the specification, as a short sentence, before code or proof is written for it.
5. **Smallest slice first.** Step 4 starts with literals, parameters, one operator, `choose` and veto, from Rust to a finished theorem. The user looks at it before another construct is added.
6. **No side products.** No second evaluator, oracle or comparison with the engine, and no new directory or crate without the user's word. Tests are not evidence for the specification.
7. **`xtask translate`** runs only when the old code is gone and the plan is done.

## Layout

Now:

| Path | What it is |
|---|---|
| `core/lean` | The specification. The theorems are stated in `Statements.lean`, not proven. |
| `core/verified` | The Lake package for the proofs linking the Rust to the specification. Empty: the proofs against the old specification were removed, and step 4 writes the new ones. |
| `core/src` | Crate `lemma-core`: parser, elaborator, queries, and its own checker and evaluator. Not proven, and written against the old specification. |
| `engine/`, `compare/` | The current engine, and the comparison of the two. |

Target: `core/src` (one crate), `core/lean`, `core/verified`, with `core/tests`, `core/benches` and `core/documentation`. `cli`, `openapi`, the LSP and the language packages are shells around it: files, HTTP, JSON, editors.

## Steps

| # | Step | State |
|---|---|---|
| 1 | Design in `CORE.md`, `SUGAR.md` and the user documentation | Written, findings in the Lean and `CORE.md` open |
| 2 | Lean definitions in `core/lean` | Written and building, six findings open |
| 3 | Write the theorems | Written, for the user to approve: `Statements.lean` and `Implementation.lean` |
| 4 | New checker, to match its theorem; proof 2 | Not started |
| 5 | Bring `spec-ir` into this branch | Done |
| 6 | The front end uses the proven checker; delete the old `core/src/check.rs` | Not started |
| 7 | Evaluator and request evaluation; proof 3; delete the old `core/src/eval.rs` | Not started |
| 8 | Primitives; proof 4 | Not started |
| 9 | Surface model in Lean, new elaborator; proof 5 | Not started |
| 10 | New parser and request intake | Not started |
| 11 | Delete `engine/` and `compare/` | Not started |

### Lean first

Step 3 is Lean only: no Rust changes, and neither Charon, Aeneas, `xtask verified` nor `xtask translate` runs. The check is `lake build` in `core/lean`, without warnings.

### Steps 1 and 2: finish the specification

The consistency review at `7fd0d67` confirmed 28 findings (`../lemma-wt/consistency-findings.json`). Its verifiers refuted none, so each finding is checked again before it is fixed. Six are about the Lean and `CORE.md`, and come before the proofs:

- L1: `Termination` is false as stated: the Lean ranking exempts the root binding of an implicit, so it accepts a program whose evaluation does not end (`Typing.lean:842`). `CORE.md` 6.2 is right.
- L2: theorem 1 does not cover the elements of list results and the fields of instance results.
- L3: `ChangePoints` says nothing about an evaluation that is `stuck`.
- L4: the lemma of sites leaves out request rows.
- L5: `CORE.md` and the Lean analyse a request list of ranges differently.
- L6: `CORE.md` and the Lean differ in the occurrence a projection of a result demands.

The 14 findings on `SUGAR.md` belong to steps 6 and 9. Eight of them are about the row lowering, which is redesigned there. Version coverage follows the documentation: a consumer in force on dates when a spec it uses unpinned does not exist is a planning error. The documentation findings are fixed when the new engine replaces the old one; those in `engine/documentation` are reported, not fixed.

### Step 3: write the theorems

Two sets, both as statements:

- **About the implementation.** They quantify over an implementation (a checker, an evaluator, primitives), so they can be written before one exists: the checker returns on every program and accepts exactly the accepted programs; the evaluator returns the analysis that the specification gives, on every accepted program and well-formed request; its explanation is the demanded set; the primitives satisfy the primitive contract, in three sentences: exact arithmetic is exact; approximate functions return the exact value when it is rational and otherwise the nearest multiple of `10^-28` (28 decimal places, not significant digits); order, equality, dates and the calendar follow `CORE.md` 8.1 and 8.4.
- **About the specification** (`Statements.lean`): type soundness and its corollaries, termination, veto provenance, explanation faithfulness, stability and intake, change points, range order, the lemma of sites. Written. Through the first set they hold of the implementation.

The user approves the statements of the first set (guard 4). Proofs are written when the implementation that they are needed for is written.

### Step 4: the checker

The checker is written anew, in the subset Aeneas translates, against the new specification: ranges, origins in types, unit sets, every rejection reported. It is proven sound and complete, under the guards above, smallest slice first. The hard part is proven once, between the specification and an algorithm stated in Lean; the translation of the Rust is then proven to compute that algorithm. `xtask verified` is pointed at it and passes at the end of this step.

The old `core/ir` implemented the old IR and was removed, as were its proofs. `89089b8` holds `core/ir`, for technique; its combinators (`analysis.rs`) are the part most likely to be reused.

### Steps 6 to 10: code

Each step adds its part to what `xtask verified` translates (Charon can start from one module), states its theorem, and makes both pass. Code that a step replaces is deleted in that step.

- **Evaluator:** loops over an explicit work stack. Proof 3 also covers explanation.
- **Primitives:** rationals, big integers, dates, approximate functions.
- **Elaborator:** new, from `SUGAR.md`, proven to preserve the meaning that the surface model gives a spec.
- **Algebraic simplification:** part of the front end, not of the IR. `SUGAR.md` lists the rewrites. Proven separately from the elaborator: every rewrite preserves the exact real value, the domain, every veto and every data dependency. It applies to data too, keeping the domain check, and across rules, so that splitting an expression into rules never changes its value.
- **Parser and intake:** new, from the grammar: text as bytes and names as ids, since Aeneas treats `String` as opaque. `chrono`, `rust_decimal`, `serde` and `indexmap` leave `core`.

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
