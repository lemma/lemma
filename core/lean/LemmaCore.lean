import LemmaCore.Basic
import LemmaCore.Analysis
import LemmaCore.Eval
import LemmaCore.Stability
import LemmaCore.Invariants
import LemmaCore.Examples
import LemmaCore.Soundness
import LemmaCore.Termination
import LemmaCore.Provenance
import LemmaCore.Origin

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
- `LemmaCore.Origin`: origin soundness (`CORE.md` 12.6), with the origin judgment of
  `CORE.md` 6.3.

Modeled: measures with their owners (`CORE.md` 3.3: literals, conversions, measure
arithmetic and folds, request measures, literals sized by the instance they bind; a
`sum`, `avg`, `min` or `max` over values of origin several has no owner and a literal
unit), ranges of measures (`Value.mrange`, `Ty.mrange`: construction, `lower`,
`upper`, membership, request ranges, range literals sized by the instance they bind,
spans as conversions of the difference of the ends; ends stored in order,
`range_ordered`, `reqMRangeA_ordered`), ordered keys (a `sort` key and the elements of
`min` and `max` have an ordered type, `OrdTy`; ranges are not ordered), literals, `veto`, parameters (arguments, request values, defaults, lists and
rows, refinements), results, element binders, implicit parameters with providers and
root bindings (`?now`, `?effective`, globals), projection, application, version
selection, primitive operators, `and`, `or`, `choose`, `is_veto`, list literals,
`map`, folds, `filter`, `sort`, `top`, `find`, `first`, `last`, `append`.

Not modeled yet: the range refinements of `CORE.md` 4.3 (`lower` / `upper` bounds, span
`minimum` / `maximum`) and open-ended date ranges (`SUGAR.md` G8).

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
  measure values a sum, difference, comparison, range construction or range membership
  combines, and the ends of the ranges among them, are of one family; a conversion, and
  so a span, is within one family by its typing. `LemmaCore.range_dimension_soundness`:
  a range construction builds a range whose ends are of its type's family.
  `LemmaCore.fold_dimension_soundness`: the measure values a fold over measures combines
  are of the result's family.

- 6, origin soundness: `LemmaCore.origin_soundness`. For a ranked program (as for 2) whose
  origins are judged (`OrigOK`: every result body, default, provider and global is judged
  by the origin judgment `Og` of `CORE.md` 6.3 at its declared origin, a request measure is
  sized as its parameter's declared origin says, and declared origins are paths of the
  instance), primitives that return booleans and scalars and a request whose rows lie at
  most `L` segments deep: a ranked term of origin `o` in a ranked frame that keeps the
  claims of origins (`FrameO`), at every fuel at or above its termination bound, has as a
  measure value an owner that `o` allows: none for `·` (`origin_dot`) and for `several`
  (`origin_several`: values of several origins are combined only by a `loose` result, in
  a literal unit without an owner), the frame's instance for `one(self)` (`origin_self`),
  and for `one(π)` exactly the instance `π` evaluates to in the same frame at every fuel at
  or above its bound (`origin_term`). Declared origins claim an origin for every measure
  of a member's type (`OrigOK.res_measured`, `par_measured`), so a measure result always
  has one of these three origins. A `keep` over
  operands of one origin `one(π)` or `one(self)` keeps the owner they all share
  (`keep_owner_term`, `keep_owner_self`). A range has the join of its ends' origins, and
  `lower`, `upper` and a span the range's (`Og.range`, `Og.rangeEnd`, `og_span`); both
  ends of a range value have an owner its origin allows (`origin_soundness_range`).
  `LemmaCore.origin_root` applies it to the root's
  results, and `LemmaCore.shop_price_owner` to a program with a dynamic unit and an origin
  term (`shopProgram`, ranked by `shop_ranked`, judged by `shop_origins`). The conditions on
  providers and globals hold of a program with a global instance that a definition also
  provides (`globalProgram`, judged by `global_origins`). A loose result is in its unit,
  which has a literal scale, without an owner, or it is the zero of an empty loose sum
  (`loose_literal_unit`, `loose_fold_literal_unit`). A kept operand or kept fold is never judged
  at `several` (`kept_not_several`, `loose_kept_not_several`); a join weakens its operands
  (`loose_join`). A veto binds every parameter, and a read or a projection of a result whose
  body is a veto has every origin (`Og.apply`, `Og.resultFlat`, `FlatField`; `veto_arg`,
  `veto_read`, `veto_project`). An empty sum of measures is its zero literal in the family's
  fallback unit (`ZeroLit`, `Family.fallback`, `empty_sum_fallback`). Measure implicits have origin
  type `·` in a static family and `several` otherwise, and a result is judged at `several`
  (`looseProgram`, judged by `loose_origins`).

`LemmaCore.Examples.shopRangeProgram` is a program with a range of measures in a dynamic
family, well typed (`shopRange_wt`), evaluated on concrete requests (`shop_band`,
`shop_allowanceLow`, `order_low`), with a loose sum in the literal unit (`shop_total`,
`shop_total_literal`). `boxProgram` sums an empty list in the fallback unit (`box_typed`,
`box_empty`, `box_fallback`).

5 and 8 are proven with proof 3 (`core/VERIFIED.md`).

Build with `nix develop -c lake build` in this directory.
-/
