# Plan and progress

This file tracks the work on the new proven core. It is removed with `CORE.md` when the Lean is right. `CORE.md` records the decisions about the IR, `VERIFIED.md` records what is proven. Nothing here is committed unless the user asks.

States: **proven**, **in progress**, **blocked** (a statement or rule is wrong or insufficient, the user decides), **waiting** (nothing started).

## Steps

### 1. Statements of the IR in Lean (`core/lean/Specification/Ir`): done

All files build. The reports of `plan` are per spot (program, measure, definition, member expression, unit size).

### 2. Proofs (`core/lean/Proofs`)

| Theorem | State |
|---|---|
| Determinism (3) | proven (`Determinism.lean`) |
| A final violation is final (10) | proven, sharpened to the text (`FinalIsFinal.lean`) |
| Provenance (4): reads or fails, passed on in the order of 7.3, exactly when none fails, the order of a supplied `given` (7.8), found, present | proven (`Provenance`, `Raised`, `Defined`, `PassedOn`, `PassedSupplied`, `SuppliedSources`, `ProvenanceTheorem`); `Raises` is gone, `Fails` is the one notion |
| Explanation faithfulness (5) | proven (`Explains.lean`) |
| `reportsComplete` | proven (`ReportsComplete.lean`) |
| Primitive contract (8): soundness, exact arithmetic, approximate functions | proven (`PrimitiveSound.lean`) |
| Primitive contract (8): flatness | statement to be restored in the Lean (decision 1 decided) |
| Type soundness (1) | proven (`Proofs/TypeSound/Main5`, `typeSoundness`) for violations |
| The bound (2) | proven (`Bound.lean`, `BoundCover*`, `BoundInstances*`, `BoundTotals*`, `BoundAssemble*`): any answer in which every entry is swept or read later has at most `Program.bound` entries |
| Answer exists (2) | proven (`RankFinal.lean`, `answerExists_final`; `AnswerExtend`, `AnswerAssign`, `AnswerFinal`, `ReadsSupExists`, `Progress*`, `Rank*`) |
| Answering (0) | waiting: a property of the Rust functions |
| Range order, list keys (9), stability (7) | proven (`RangeOrder`, `ListKeys`, `Stability`, `FramesSited`) for swept answers |
| Units (6) | proven (`Units.lean`, `Units2.lean`): the units of one measure, dimensions, products, sizes of units and of supplied amounts, linked tables |

#### Type soundness: the parts

- **Written by me** (`Proofs/TypeSound/Main1` to `Main3`): `stepSound` and `stepFramed` (combine the local lemmas by form of expression), `soundIn_take` (soundness along an answer), `framed_reads`, `framed_root`.
- **Statements** of every lemma are in `Proofs/TypeSound/Spec.lean` and `Spec2.lean`. The agents' proofs are in `P_*.lean` (infrastructure) and `F_*.lean` (one family of expression forms each).
- **Proven by the first workflow:** value subsumption, length monotonicity, frame dependence, frames of instances and extension, occurrence definition and lengths, given root, occurrences of definitions, well-formedness of types, instance finding, supplied values, and the local lemmas for the families leaf, read, unit, seek, iter, fold, logic.
- **Blocked** (the statement or rule is wrong or insufficient): `apply` and `prim` (decision 2 and the literal places, decision 6), keyed (decision 3), forcing a thunk (decision 4), occurrences are typed (decisions 2 and 5). The `given` family is proven again for the new `given`.
- **Waiting:** the framing lemmas for the 11 families (the places a rule reads have a typed frame), the swept places, the induction over the answer, the final statement. Some name clashes between agent files (`Expr.parts_of_bodyOp` in `P_OccA` and `P_OccB`) must be removed when the files are put together.

### 3. Rust of the new design (`core/src`): waiting

No recursion, a stack machine. Only `core/src/math` may be reused, and only as a whole. Then the Aeneas link and the proofs that the Rust meets the laws of the functions.

### 4. Cleanup: waiting

Remove `core/lean-old`, rewrite `VERIFIED.md`, make `cargo run -p xtask -- verified` pass, remove `CORE.md` and this file.

## Changes to the specification, with the user's decision

| Change | Decision |
|---|---|
| The bound counts the elements of a list over all rows (linear total) | decided |
| Dates, times and the calendar are not in the IR, the front end lowers them (`SUGAR.md` 6.4) | decided |
| `plan` reports per spot (6.6). Reading: "every expression" is the expression of a member or the size of a unit, not every sub-expression | not confirmed |
| A supplied range does not read its second end when the first end is a veto (7.8) | decided |
| `row(D)` is the exact instance `Instance.mk D (path ++ [label, position]) []` (7.13). Written in `CORE.md` and `Soundness.lean`, builds | decided, done |
| `given` is an expression, not a definition. Constraints are removed from `given`: a check is an expression of another member, and the front end makes every read go through it (5.4, 7.8). Written in `CORE.md`, `SUGAR.md` (the two-member lowering) and the Lean; the proofs and the `given` family follow it | decided, done |
| `PrimitiveFlat` was restated without a typed-operand hypothesis and the sentence in 7.13 was edited | wrong, to be restored, see decision 1 |
| Applications in constraints must be closed | superseded by the `given` decision, removed from `CORE.md` and the Lean |
| Internal to the type-soundness statement: the occurrence carries the lengths of its binders, `InstanceAt.row` reads the member's own place, `Evidence.Agrees` is an iff | not asked, to be reported to the user |

## Decisions waiting for the user

1. **The flatness sentence in 7.13.** Decided and written in `CORE.md`. The Lean statement becomes the original one with the hypothesis that the operands are typed values: not done yet.
2. **Veto arguments of an application.** Decided: a `veto` argument has a type at or below the member's type. Written in `CORE.md` 6.3. The Lean typing rule `apply` is not changed yet.
3. **Key order.** Decided: text and boolean get a key order, texts by code points and `false` before `true`, used for the parts of keys only. Written in `CORE.md` 8.1. The Lean `Sc.cmp` is not changed yet.
4. **`ThunkTy.veto`** (waiting: the example in the explanation was wrong, the correct one is `Shipping(price: veto("no shipping to this country", number))`) has no occurrence and no typing of its veto expression, so forcing a typed thunk and framing the places read cannot be proven. Proposed: it carries an `Occ` and the well-formedness of its type.
5. **`Occ.body`** accepts a wider element type than the one the typing rule used, so the body has no type in that scope. Proposed: it carries the typing of the body in its own scope.
6. **The literal places.** `SoundIn` allows a memo to hold a wrong value for a literal such as `2`, which `pow x 2` needs. Proposed: `LocalHyp` asks that literal places hold their literal, which every answer satisfies.
7. **The `given` family.** Decided and done: the Lean, `SUGAR.md` and the proofs follow `CORE.md` 5.4 and 7.8, `Checked` is gone, `F_Given` is proven for the new `given`.

## Violations (RFC-violations.md), decided

Decided on 2026-11-28: sections 3, 4 and 9 of `RFC-violations.md` are adopted now; sections 5 to 7 (`may`, `must`, queries) wait until after the plan. `veto` and `open` become one outcome `violation(S)`; `Expr.veto` becomes `Expr.violate`; members declare `about` (a field of the IR); duplicate sources are one source; a fold stops at its first failing step; `and(violated, false)` is `false` (the answer does not depend on the violation); a `present` operand hides a final fault beside it in `and`, `or`, `any`, `all`; optional keys in a query wait.

Done (2026-11-28): `CORE.md` and `SUGAR.md` follow the RFC (sections 3, 4, 9). The Lean statements in `Specification/Ir` are rewritten and build: `Outcome` is `val` or `violation (sources) (nonempty)`; `Requirement`, `Source`, `Subject`; frames carry the positions of the list elements and the member whose expression they evaluate (`Frame.mk instance binders owner`, `Frame.extend f t j`), so a subject is `(path, about of the owner, positions)`; an application inside a list operator takes the positions into its path; members carry `about` (checked by `MemberOk` 7); strict operators read every operand (`Gets`); `Step.violate`; the statements `Provenance`, `FinalIsFinal`, `Extends` and `Stability` are restated. The theorem on stability dropped the exception for `and`/`or` (final sources come from settled operands).

Done: the proofs follow the statements and all build (`determinism`, `finalIsFinal`, `provenance`, `explains`, `reportsComplete`, `primitiveSound`, `typeSoundness`; axioms: `propext`, `Classical.choice`, `Quot.sound` only). Earlier plan for the order of work: the type-soundness files `P_*` and `F_*` (agents, parallel), `Determinism`, `FinalIsFinal`, `Provenance`, `Raised`, `Defined`, `ProvenanceTheorem`, `Explains`, then `FR_*` and `Main1` to `Main5`. `PrimitiveSound` and `ReportsComplete` build.

Decided 2026-11-30: a source raised by a rule and one held by a read is one source (a source is a subject and a requirement), so "raised" and "passed on" are not exclusive. Theorem 4 says every source is held by a read or fails at the place, the sources that do not fail are in the order of 7.3, with none failing exactly those 7.3 selects, and a supplied `given` has the exact order of 7.8 (items in order, lo then hi, an amount's paths then the sizes, a failing part giving its own source at its place). Written in `CORE.md` 7.8 and 12.4, the Lean and the proofs follow.

Also done since 2026-11-29 (audit of `CORE.md` against the Lean, fixes A1 to A9): a subject's binders are the list operators that bind the elements (`Frame.extend f op t j`); shape carries the member type; a supplied amount is `mul(n, product of sizes)`; unit sizes are places that raise `scalePositive` in the size frame, read by `unit` and supplied amounts for every instance that is a value; the bound counts the rows of a root that a request makes (`RequestRows`, `OpenTo`); a keyed table is read as the list of its rows (`keyed ≼ list`); theorem 10 sharpened (deciding operand gives that value, else a non-final source). Decided 2026-11-30, the Lean follows `CORE.md` (no permission needed, `CORE.md` is the only thing to ask about): a row member's fallback is the empty list (5.5, `MemberOk`); `TooLarge` counts expressions and scopes for the program and a `choose` by its branches (6.6); the size of a derived unit is `unit fs'` or `n × unit fs'` over the factors of its measure (3.3, 6.4, `FactorSize`); the bound counts a size twice (the expression and the place `sizeOf` that checks it, 6.6); `Program.OpenTo` is an inductive predicate that includes the members of the rows of an open member (5.3, 7.2, 6.6); `Ranked.body` carries the typing of the body at the ranking's binder type. In `CORE.md` 6.2 a projection, `self.l` included, reads a lower rank, and the named-units clause is a condition on the request value, not on the program; the units bullet of theorem 6 and 6.6 are as the Lean.

Decided and done 2026-11-30 (continued): the program lists definitions, measures and units in any order, the plan finds the order (`Program.Acyclic`, `Program.dnum`, `MadeOf`; a cycle is a rejection of scope); the plan produces the site evidence (`Evidence.ofPlan`, `Ctx.ann`; `Setup` has `planned`, `ann`, `intake`); the unit-table clause is a scope premise on the least type of the factor's instance expression (`Typed.Least`, `Program.InScope`); the range test is `Expr.member` and the name of a member is `Expr.name`, as in `CORE.md` 5.2; `stepPositive` carries its step; `keyLen` is partial; theorem 8 covers every primitive (`arithmeticDefined`, `roundingDefined`, `comparisonsDefined`, `simpleOperatorsDefined`, `approximateIsDefined`, `orderingIsTotalPreorder`, `primitiveRequirements`, `primitiveRanges`, `primitiveFlat`); `Answering` says the explanation agrees with `eval` and `sweep` (`explainAgrees`, `explainOutcomes`). A request key for a list whose value is not a row count makes the amount that names a row of it have the shape of no type (7.2); a unit combination has no factor with exponent 0 (6.3).

Decided 2026-11-29: a request value that names an instance the request does not make (a row beyond the row count of its list) has the wrong shape, so it is a `shape` violation where read (`CORE.md` 7.2). This closes the case in which the proof of the answer exists found a `given` without a rule. The theorems range order, list keys and stability are stated for the swept answers of a setup (reachable places); for a bare `IsAnswer` they are false.

Not yet done: `SUGAR.md` still has to be checked against the Lean when the front end is written.

Deferred: `may`, `must`, the query with a partial request, and the theorems covering, shrinking, done and unavoidable.

## Order of the next work

First the violations (above): Lean statements, then the proofs again. Then, as before: build the `RowOf` change, rewrite the Lean `given`, fix the blocked statements, rerun the blocked proofs, prove the framing lemmas, assemble type soundness, then the bound, answer exists, answering, the open part of provenance, stability, list keys, units and the range order.
