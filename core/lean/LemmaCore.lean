import LemmaCore.Basic
import LemmaCore.Analysis
import LemmaCore.Eval
import LemmaCore.Stability
import LemmaCore.Invariants
import LemmaCore.Examples
import LemmaCore.Soundness
import LemmaCore.Termination
import LemmaCore.Provenance

/-!
# Lemma core: the mechanized semantics of `CORE.md`

- `LemmaCore.Basic`: terms, definitions, programs, values, outcomes and analyses.
- `LemmaCore.Analysis`: the combinators of `core/src/eval.rs` (`strict`, `dependent`,
  `junction`, `choose`, `find`, `is_veto`) and their stability lemmas.
- `LemmaCore.Eval`: evaluation, one `step` per term, iterated with fuel.
- `LemmaCore.Stability`: theorem 7 of `CORE.md`.
- `LemmaCore.Invariants`: invariants of one evaluation.
- `LemmaCore.Soundness`: theorem 1 of `CORE.md`, with the typing of terms and values.
- `LemmaCore.Termination`: theorem 2 of `CORE.md`, with the ranking of terms and values.
- `LemmaCore.Provenance`: theorem 4 of `CORE.md`, with the justification of veto reasons.

Modeled: measures with their owners (`CORE.md` 3.3: literals, conversions, measure
arithmetic and folds, request measures, literals sized by the instance they bind; a
`sum`, `avg`, `min` or `max` over values of origin several has no owner and a literal
unit), ordered keys (a `sort` key and the elements of `min` and `max` have an ordered
type, `OrdTy`),
literals, `veto`, parameters (arguments, request values, defaults, lists and
rows, refinements), results, element binders, implicit parameters with providers and
root bindings (`?now`, `?effective`, globals), projection, application, version
selection, primitive operators, `and`, `or`, `choose`, `is_veto`, list literals,
`map`, folds, `filter`, `sort`, `top`, `find`, `first`, `last`, `append`.

Not modeled yet: ranges of measures.

Proven (`CORE.md` 12), with no axioms beyond Lean's standard ones:
- 1, type soundness: `LemmaCore.type_soundness`. For a well-typed program
  (`WTProgram`: every definition's parameters, defaults, predicate bounds, results and
  providers are typed in its context, every implicit's root binding is typed, the root
  names a definition), primitives that keep their contract (`PrimSound`: an operator
  applied to values of its argument types returns a value of its result type or a
  computation veto, never `bug`; `place` keeps kinds; `ofNat` is a number) and a
  request instant of the date kind (`RootOK`), every well-typed term (`Typed`) in a
  well-typed frame (`FrameOK`), for every fuel and every request, never vetoes with
  `bug`, and its value has the term's type (`HasTy`). Out of fuel is the definitive
  veto `outOfFuel`, and a request value that does not fit its parameter's type is read
  as the definitive veto `badRequest` (the Rust request layer rejects such requests
  before evaluation, `CORE.md` 7.2), so the theorem covers every fuel and every request.
  `LemmaCore.evaluate_sound` applies it to the root's results;
- 2, termination: `LemmaCore.termination`. For a ranked program (`Ranked`: ranks on
  parameters, results and implicits such that every member's terms, and every binding of
  an implicit, read only members of lower rank, except a field of a request row and a
  field of a pass-through global's outer binding, which may have the reader's rank;
  heights on definitions that every application lowers; every term smaller than a width
  `W`), primitives that return booleans and scalars (`PrimFlat`) and a request whose rows
  lie at most `L` segments deep, every ranked term (`Bnd`) in a ranked frame (`FrameR`)
  gives the same analysis for every fuel above its measure, and never vetoes with
  `outOfFuel` there. `LemmaCore.evaluate_terminates` applies it to the root's results;
- 3, determinism: `eval` is a function;
- 4, veto provenance: `LemmaCore.veto_provenance`. For primitives that return booleans and
  scalars, every outcome of a term whose `veto` messages are the program's, in a justified
  frame, for every fuel and request, is justified: a missing key is unprovided, an
  invalid-data or bad-request key is provided, a user message is a message of the
  program's `veto` terms, and missing reasons merge by the union of their keys.
  `LemmaCore.evaluate_provenance` applies it to the root's results;
- 7, stability and intake: `LemmaCore.stability`, `LemmaCore.intake`;
- the asked keys of every term are among its open keys (`CORE.md` 10.3), which
  `Analysis::new` in `core/src/value.rs` asserts: `LemmaCore.ask_sub_opn`.

- 6, dimension soundness: `LemmaCore.dimension_soundness`. In a well-typed program the
  measure values a sum, difference or comparison combines are of one family; a
  conversion is within one family by its typing. `LemmaCore.fold_dimension_soundness`:
  the measure values a fold over measures combines are of the result's family.

To prove: origin soundness (`CORE.md` 12.6); 5 and 8 are proven with proof 3
(`core/VERIFIED.md`).

Build with `nix develop -c lake build` in this directory.
-/
