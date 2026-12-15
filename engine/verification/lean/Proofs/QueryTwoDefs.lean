module
public import Proofs.Determinism

/-! Part F1 of the finite world (`sim_plan.md` section F), the memo of two runs of one rule
(`mergeMemo`): at a place that both runs read with different outcomes it is a chosen outcome, at
any other place that a run reads it is that run's outcome. -/

@[expose] public section

namespace Lemma.Ir

open Classical

namespace QueryDepthW

namespace QueryTwo

/-- The memo of two runs of one rule, which read `rs₁` from `M₁` and `rs₂` from `M₂`: at a place that
both read with different outcomes, `P` of it; at any other place that the first run reads, its
outcome; at any other place that the second run reads, its outcome; else nothing. -/
noncomputable def mergeMemo (M₁ M₂ : Memo) (rs₁ rs₂ : List Place) (P : Place → Outcome) : Memo :=
  fun r =>
    if r ∈ rs₁ ∧ r ∈ rs₂ ∧ M₁ r ≠ M₂ r then some (P r)
    else if r ∈ rs₁ then M₁ r else if r ∈ rs₂ then M₂ r else none

end QueryTwo

end QueryDepthW

end Lemma.Ir
