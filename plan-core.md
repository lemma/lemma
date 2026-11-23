# Plan: the new core, theorem first

Replaces `plan-unified-graph-poc.md`.

## Goal

A small Rust implementation of the Lemma IR of `core/CORE.md`, proven. Aeneas generates Lean from that Rust, and every theorem is about the generated functions. It replaces the engine.

## How it works

1. **Skeleton.** The IR's data types and function signatures in Rust, with `todo!()` bodies.
2. **Generate.** Charon and Aeneas translate it to Lean. A `todo!()` becomes a function that fails.
3. **Laws.** Every rule of `CORE.md` becomes one law about the generated function. For example: `eval` of `choose` is the last branch whose condition is true, else the default. Every law fails at first.
4. **Implement.** Replace one `todo!()` at a time, until its laws are proven.

The Rust is the only implementation. There is no evaluator, checker or other model in hand-written Lean: the hand-written Lean states laws and theorems, defines only what they need to be stated, and proves them.

## Rules

1. **Statements first.** The user approves the laws of a slice, as sentences and in Lean, before any body of that slice is written.
2. **One slice at a time.** The user looks at a finished slice before the next one starts.
3. **Nothing is copied.** The new Rust is written from `CORE.md`. `engine/` and the old `core/src` are never its source, and are never made to translate.
4. **Rule for rule.** Every Rust function names the rule of `CORE.md` it implements. Every rule has one law.
5. **`CORE.md` is settled first.** A slice starts from the final text of its rules. If the text turns out wrong, work stops and the user decides.
6. **Nothing on the side.** No oracle, no comparison with the engine, no new directory or crate without the user's word. Tests do not replace a law.
7. **Clean proofs.** No `sorry`, no axiom beyond `propext`, `Classical.choice` and `Quot.sound`, no warning. Nothing is excluded from the translation or marked opaque. No external dependencies.
8. **Size.** The user sets a limit on the lines of Rust and of proof per slice. Reaching it stops the work.
9. **Aeneas runs on the new code only.** `xtask verified` is the command. `xtask translate` stays, and is not used until the plan is done.
10. **Every command runs through `nix develop`.** Commits stay on `poc/unified-graph`, without attribution lines. Nothing is pushed without being asked for. `engine/` is not changed.

## Slices

Each slice covers the checker and the evaluator for its part of the grammar. The answer of `eval` has its final shape from the first slice: value or veto with its reason, open keys, asked keys, and the explanation. Adding them later would change every law.

| # | Slice | `CORE.md` |
|---|---|---|
| 1 | Literals, open parameters of a request, `add` on numbers, `choose`, `veto` | 5.2, 7.4, 7.6 to 7.8, 10 |
| 2 | Exact arithmetic, comparison, `and`, `or`, `not`, `is_veto` | 7.5, 7.7, 8.1, 8.2 |
| 3 | Definitions, results, applications, projections, defaults, refinements | 5.1, 5.3, 6, 7.8, 7.9 |
| 4 | Lists and their operators, request rows | 5.5, 7.10 |
| 5 | Measures: families, units, unit sets, owners and origins | 3.3, 4, 6.3, 7.11 |
| 6 | Ranges, dates, times and the calendar, texts | 3.4, 7.12, 8.4 |
| 7 | Implicit parameters and providers | 5.4, 9 |
| 8 | Approximate functions | 8.3 |
| 9 | Change points | 10.4 |

## Theorems over the whole

Stated with the slice that first makes sense of them, extended with every slice, proven when the last slice they need is done.

1. The checker always answers.
2. The checker accepts exactly the programs that `CORE.md` 6 accepts, and reports every premise that fails.
3. The evaluator always answers, for an accepted program and a well-formed request.
4. The value of a term has the type the checker gave it.
5. Every veto has a source that `CORE.md` 3.2 names.
6. Without open keys, more data never changes the outcome. Without asked keys, more data never turns a veto into a value.
7. The explanation is exactly what evaluation demanded, with the same outcomes.
8. Units and owners never mix.
9. Exact arithmetic is exact. An approximate function gives the exact value when it is rational, otherwise the nearest multiple of `10^-28`.
10. Between two change points, results do not change.

Determinism needs no theorem: the generated functions are functions.

## Steps

| # | Step | State |
|---|---|---|
| 1 | Decide the open points below | Open |
| 2 | Settle the text of `CORE.md` for slice 1 | Not started |
| 3 | Skeleton of slice 1, and its first translation | Not started |
| 4 | Laws of slice 1, approved | Not started |
| 5 | Implement and prove slice 1 | Not started |
| 6 | Slices 2 to 9, each as steps 2 to 5 | Not started |
| 7 | The theorems over the whole | Not started |

The front end (parser, elaborator, request and response layer) and the deletion of `engine/` come after this plan, in a plan of their own.

## Decided

- `SUGAR.md`, its open findings and the row lowering wait for the front end. So does algebraic simplification: front end, proven separately, on data and across rules, with every domain check, veto and data dependency kept.
- Precision: exact rationals with the limit of 32,768 bits; 28 decimal places for approximate functions. `++` vetoes beyond 2^20 elements. `text_length` counts Unicode code points.
- Versions and types: `../lemma-wt/version-design.md`.

## Open

1. **Where the new code lives.** Recommended: an empty `core/src`. The old one implements the old IR, and 57% of its lines are identical to the engine's. `compare/` depends on it and goes with it. Both stay in git.
2. **What happens to `core/lean`.** Recommended: the laws replace `Eval.lean`, `Implementation.lean`, `Analysis.lean` and the uncommitted `Proofs`. `Typing.lean` and the primitive definitions in `Basic.lean` are restated on generated types as slices reach them, and removed then.
3. **The size limits** of slice 1.

## Risks

Slice 1 is there to meet them while little depends on it:

- whether Aeneas translates `todo!()`, and recursive terms, in a form that laws can be stated over;
- whether evaluation is written with recursion, which reads like the rules, or with an explicit stack, which cannot overflow;
- how long proofs of laws get.

Slice 8 has one of its own: refining digits stops only when a value is known to be irrational, which the proof must show.
