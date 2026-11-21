import LemmaCore.Basic
import LemmaCore.Analysis
import LemmaCore.Eval
import LemmaCore.Stability
import LemmaCore.Invariants

/-!
# Lemma core: the mechanized semantics of `CORE.md`

- `LemmaCore.Basic`: terms, definitions, programs, values, outcomes and analyses.
- `LemmaCore.Analysis`: the combinators of `core/src/eval.rs` (`strict`, `dependent`,
  `junction`, `choose`, `find`, `is_veto`) and their stability lemmas.
- `LemmaCore.Eval`: evaluation, one `step` per term, iterated with fuel.
- `LemmaCore.Stability`: theorem 7 of `CORE.md`.
- `LemmaCore.Invariants`: invariants of one evaluation.

Modeled: literals, `veto`, parameters (arguments, request values, defaults, lists and
rows, refinements), results, element binders, implicit parameters with providers and
root bindings (`?now`, `?effective`, globals), projection, application, version
selection, primitive operators, `and`, `or`, `choose`, `is_veto`, list literals,
`map`, folds, `filter`, `sort`, `top`, `find`, `first`, `last`, `append`.

Not modeled yet: measures with scale environments and date arithmetic with measures
(`MeasureLiteral`, `As`, `InUnit`).

Proven (`CORE.md` 12), with no axioms beyond Lean's standard ones:
- 3, determinism: `eval` is a function;
- 7, stability and intake: `LemmaCore.stability`, `LemmaCore.intake`;
- the asked keys of every term are among its open keys (`CORE.md` 10.3), which
  `Analysis::new` in `core/src/value.rs` asserts: `LemmaCore.ask_sub_opn`.

To prove: 1 (type soundness: an accepted program never reaches `Reason.bug`),
2 (termination: an accepted program needs finite fuel), 4 (veto provenance),
6 (dimension soundness).

Build with `nix develop -c lake build` in this directory.
-/
