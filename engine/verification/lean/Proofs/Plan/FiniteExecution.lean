module
public import Proofs.Plan.Decisions

@[expose] public section

open Aeneas Aeneas.Std Result Lemma.Ir

namespace Lemma.Link

/-- Step and length reports do not prevent the construction of finite answers.
A size report can suppress structural diagnostics, so it cannot be ignored. -/
theorem structural_of_reports (decisions : Decide.reports) {d : PlanData}
    {P : Program} {A : Annotations} {L : Limits}
    (rep : PlanRep d P A L) (hp : P.Representable)
    (ha : Annotations.Representable P A) (hl : L.Representable)
    {rs : alloc.vec.Vec plan.reports.Report}
    (call : plan.reports d.program d.annotations d.limits = ok rs)
    (onlyBounds : ∀ r ∈ rs.val,
      r.rejection = .Steps ∨ r.rejection = .Lengths) :
    Shaped P A ∧ Scoped P A ∧ RankedProgram P A ∧ WellTyped P A := by
  obtain ⟨found, result, -, complete, -⟩ := decisions d P A L rep hp ha hl
  rw [call] at result
  obtain rfl := Result.ok_injective result
  have kinds : ∀ x ∈ Reports P A L, x.kind = .steps ∨ x.kind = .lengths := by
    intro x hx
    obtain ⟨r, hr, -, kind, -⟩ := complete x hx
    rw [← kind]
    rcases onlyBounds r hr with h | h <;> rw [h] <;> simp [rejectionIr]
  apply holds_structural (L := L)
  all_goals
    apply holds_of_no_report failsComplete
    intro r hr
    rcases kinds r hr with h | h <;> simp [h]

end Lemma.Link
