module

public import Proofs.Reports.ReportsCompleteHolds
public import Proofs.Reports.PrimaryWalk

/-! The reports are complete and exact, from the completeness of the causes (`Reports`). -/

@[expose] public section

namespace Lemma.Ir

open Classical

/-- Every cause that holds is reported, but a cause of a walk over an expression alone at a spot
whose evidence does not fit it. -/
theorem reportsExact : ReportsExact := by
  intro P A k s c hf hw
  refine ⟨⟨s, k, c, decide (Spot.Secondary P A k s c)⟩, ⟨hf, hw, ?_⟩, rfl, rfl, rfl⟩
  simp

/-- A missing cause can be hidden by evidence that has not the shape of the expression. Then the
scope reports the shape. -/
theorem holds_of_no_report (hF : FailsComplete) {P : Program} {A : Annotations}
    (k : Rejection) (absent : ∀ r ∈ Reports P A, ¬ (r.kind = k ∨ r.kind = .scope)) (s : Spot) :
    Spot.Holds P A k s := by
  by_contra hn
  obtain ⟨c, hc⟩ := (hF P A k s).mp hn
  by_cases hw : c.WalksExpression → Spot.RootFits P A s
  · obtain ⟨r, hr, -, hk, -⟩ := reportsExact P A k s c hc hw
    exact absent r hr (Or.inl hk)
  · have hfit : ¬ Spot.RootFits P A s := fun hf => hw (fun _ => hf)
    obtain ⟨ns, hns⟩ := Primary.shape_fails hfit
    have hr : (⟨s, .scope, .annotationShape ns, decide
        (Spot.Secondary P A .scope s (.annotationShape ns))⟩ : Report) ∈ Reports P A :=
      ⟨hns, fun h => absurd h (by simp [Reason.WalksExpression]), by simp⟩
    exact absent _ hr (Or.inr rfl)

/-- Acceptance and its reports agree. -/
theorem reportsComplete_of (hF : FailsComplete) : ReportsComplete := by
  intro P A
  constructor
  · intro hp
    ext r
    simp only [Set.mem_empty_iff_false, iff_false]
    intro hr
    have hf : ∃ c, Spot.Fails P A r.kind r.spot c := ⟨r.reason, hr.1⟩
    exact (hF P A r.kind r.spot).mpr hf (accepted_holds hp r.spot r.kind)
  · intro h
    apply accepted_iff_holds.mpr
    intro s k
    exact holds_of_no_report hF k (fun r hr => by simp [h] at hr) s

end Lemma.Ir
