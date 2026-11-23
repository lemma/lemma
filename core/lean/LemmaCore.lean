module

public import LemmaCore.Basic
public import LemmaCore.Typing
public import LemmaCore.Eval
public import LemmaCore.Analysis
public import LemmaCore.Statements
public import LemmaCore.Implementation

/-!
# LemmaCore: the Lean specification of the Lemma IR (`core/CORE.md`)

The specification is the minimal semantics of the IR (`CORE.md` 1, 11).

- `LemmaCore.Basic`: labels (`CORE.md` 2); values, bases, outcomes, reasons, families,
  owners, origins and paths (3.1, 3.2, 3.3); types (4.1); programs and terms (5.1, 5.2);
  thunks, implicit bindings, instances and frames (7.1); request values and requests
  (7.2); the primitive interface, its contract and the operator table (8.1, 8.2); the
  numeric primitives (8.2, 8.3).
- `LemmaCore.Typing`: subsumption (4.2); well-formed types (4.3); scopes and indices
  (5.1, 6.1); the ranking and the heights (6.2); the typing judgment, with origins inside
  measure types (6.3); program well-formedness (6.4); acceptance, `Accepted` (6.5);
  instance sites and well-formed requests, `ReqOK` (7.2); the typing of values, thunks,
  instances, implicit bindings and frames (7.13).
- `LemmaCore.Eval`: the fuel-indexed evaluation `eval`, whose result is an analysis, `stuck`
  or `none` (7.1); the root (7.2); the demand order and `stuck` (7.3); the rules of 7.4 to
  7.12; the analysis combinators and the analysis of every term (10.2, 10.3), which is the
  result of `eval`; the judgment `Evals` (7.1); reachable occurrences (7.13); the operator
  table as a decision, proven equal to `OpRow` (8.2).
- `LemmaCore.Analysis`: `Res.demanded` (10.1); `Res.analyzed` (10.2), the open keys and
  the asked keys being the fields `K` and `A` of an analysis; the change points: reads of the root instant, boundary occurrences, continuous
  entries, swept occurrences, refusal and the sweep (10.4).
- `LemmaCore.Statements`: the theorems of section 12, the lemma of range order (12) and the
  lemma of sites (7.2) as propositions, under the names of 13 capitalized (`Sites`,
  `TypeSoundness`, `OriginSoundness`, `ScaleOwner`,
  `KeepOwner`, `RangeOrdered`, `FuelMonotone`, `Termination`, `VetoProvenance`,
  `ExplanationFaithful`, `DimensionSoundness`, `Stability`, `Intake`, `ChangePoints`), with
  their hypotheses `Hyp`. Theorem 3 holds by construction and is not stated (13).
- `LemmaCore.Implementation`: the theorems that link an implementation to the
  specification, as propositions over any implementation: `Implementation.Correct`.

Build with `nix develop -c lake build` in this directory, after
`nix develop -c lake exe cache get` has fetched the Mathlib build.
-/
