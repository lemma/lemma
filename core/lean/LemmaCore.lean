import LemmaCore.Basic
import LemmaCore.Analysis
import LemmaCore.Eval
import LemmaCore.Stability

/-!
# Lemma core: the mechanized semantics of `CORE.md`

- `LemmaCore.Basic`: terms, definitions, programs, values, outcomes and analyses.
- `LemmaCore.Analysis`: the combinators of `core/src/eval.rs` (`strict`, `dependent`,
  `junction`, `choose`, `find`, `is_veto`) and their stability lemmas.
- `LemmaCore.Eval`: evaluation, one `step` per term, iterated with fuel.
- `LemmaCore.Stability`: theorem 7 of `CORE.md`.

Modeled: literals, `veto`, parameters (arguments, request values, defaults, lists and
rows, refinements), results, element binders, implicit parameters with providers and
root bindings (`?now`, `?effective`, globals), projection, application, version
selection, primitive operators, `and`, `or`, `choose`, `is_veto`, list literals,
`map`, folds, `filter`, `sort`, `top`, `find`, `first`, `last`, `append`.

Not modeled yet: measures with scale environments and date arithmetic with measures
(`MeasureLiteral`, `As`, `InUnit`).

Proven (`CORE.md` 12), with no axioms beyond Lean's standard ones:
- 3, determinism: `eval` is a function;
- 7, stability and intake: `LemmaCore.stability`, `LemmaCore.intake`.

To prove: 1 (type soundness: an accepted program never reaches `Reason.bug`),
2 (termination: an accepted program needs finite fuel), 4 (veto provenance),
6 (dimension soundness), and that `ask ⊆ opn`, which `core/src/eval.rs` asserts.

Build with `nix develop -c lake build` in this directory.
-/
