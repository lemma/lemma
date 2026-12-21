module
public import Proofs.Reasons.ScopeEvents

@[expose] public section

open Aeneas Aeneas.Std Lemma.Ir

namespace Lemma.Link

/-- A typing report never copies a borrowed path while emitting the report.
Both path-carrying typing reasons own their payload before insertion. -/
theorem typing_path_owned {P : Program} {A : Annotations} {r : plan.reports.Report} {x : Report}
    (valid : x ∈ Reports P A) (rep : ReportRep r x) (kind : r.rejection = .Typing) :
    reasonPath r.reason = [] := by
  obtain ⟨failure,_,_⟩ := valid
  obtain ⟨_,eq,rep,_⟩ := rep
  rw [kind] at eq
  change Rejection.typing = x.kind at eq
  rw [← eq] at failure
  generalize x.reason = c at failure rep
  generalize x.spot = s at failure
  cases reason : r.reason <;> try rfl
  all_goals
    rw [reason] at rep
    cases c <;> simp only [ReasonRep] at rep
    cases s <;> simp [Spot.Fails,Program.ShapeFails,Program.MeasureFails,
      Program.MemberFails,Program.SizeFails] at failure

end Lemma.Link
