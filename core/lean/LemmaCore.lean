import LemmaCore.Basic
import LemmaCore.Analysis
import LemmaCore.Eval
import LemmaCore.Stability
import LemmaCore.Invariants
import LemmaCore.Examples
import LemmaCore.Soundness
import LemmaCore.Termination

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

Modeled: literals, `veto`, parameters (arguments, request values, defaults, lists and
rows, refinements), results, element binders, implicit parameters with providers and
root bindings (`?now`, `?effective`, globals), projection, application, version
selection, primitive operators, `and`, `or`, `choose`, `is_veto`, list literals,
`map`, folds, `filter`, `sort`, `top`, `find`, `first`, `last`, `append`.

Not modeled yet: measures with scale environments and date arithmetic with measures
(`MeasureLiteral`, `As`, `InUnit`).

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
- 2, termination, for programs without structural recursion (`CORE.md` 5.6):
  `LemmaCore.termination`. For a ranked program (`Ranked`: ranks on parameters, results
  and implicits such that every member's terms, and every binding of an implicit, read
  only members of lower rank, and every term is smaller than a width `W`) and primitives
  that return booleans and scalars (`PrimFlat`), every ranked term (`Bnd`) in a ranked
  frame (`FrameR`), for every request, gives the same analysis for every fuel of at least
  `ρ * W + size + 1`, and never vetoes with `outOfFuel` there.
  `LemmaCore.evaluate_terminates` applies it to the root's results;
- 3, determinism: `eval` is a function;
- 7, stability and intake: `LemmaCore.stability`, `LemmaCore.intake`;
- the asked keys of every term are among its open keys (`CORE.md` 10.3), which
  `Analysis::new` in `core/src/value.rs` asserts: `LemmaCore.ask_sub_opn`.

To prove: 2 with structural recursion over rows (which also needs the request's
finiteness), 4 (veto provenance), 6 (dimension soundness).

Build with `nix develop -c lake build` in this directory.
-/
