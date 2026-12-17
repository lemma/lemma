module

public import Proofs.Reports.ReportsCompleteHolds
public import Proofs.Reports.PrimaryWalk

/-! The reports are complete and exact, from the completeness of the causes (`Reports`). -/

@[expose] public section

namespace Lemma.Ir

open Classical

/-- Every cause that holds is reported, unless it is in an expression of a program with too many
occurrences. -/
theorem reportsExact : ReportsExact := by
  intro P A L k s c hf hin hw
  refine ⟨⟨s, k, c, decide (Spot.Secondary P A L k s c)⟩, ⟨hf, hin, hw, ?_⟩, rfl, rfl, rfl⟩
  simp

/-- A missing cause can be hidden by a malformed expression or the occurrence
cutoff. In either case the planner reports the obstruction. -/
theorem holds_of_no_report (hF : FailsComplete) {P : Program} {A : Annotations} {L : Limits}
    (k : Rejection) (absent : ∀ r ∈ Reports P A L,
      ¬ (r.kind = k ∨ r.kind = .scope ∨ r.kind = .size)) (s : Spot) :
    Spot.Holds P A L k s := by
  by_contra hn
  obtain ⟨c, hc⟩ := (hF P A L k s).mp hn
  by_cases hocc : P.TooManyOccurrences A
  · have hr : ∃ r ∈ Reports P A L, r.kind = .size := by
      rcases hocc with ho | ho
      · refine ⟨⟨.program, .size, .tooManyOccurrences, decide
          (Spot.Secondary P A L .size .program .tooManyOccurrences)⟩, ⟨ho, ?_, ?_, ?_⟩, rfl⟩
        · intro hi; exact absurd hi (by simp [Reason.InExpression])
        · intro hi; exact absurd hi (by simp [Reason.WalksExpression])
        · simp
      · refine ⟨⟨.program, .size, .tooManyBodyOccurrences, decide
          (Spot.Secondary P A L .size .program .tooManyBodyOccurrences)⟩, ⟨ho, ?_, ?_, ?_⟩,
          rfl⟩
        · intro hi; exact absurd hi (by simp [Reason.InExpression])
        · intro hi; exact absurd hi (by simp [Reason.WalksExpression])
        · simp
    obtain ⟨r, hr, hk⟩ := hr
    exact absent r hr (Or.inr (Or.inr hk))
  · by_cases hw : c.WalksExpression → Spot.RootFits P A s
    · obtain ⟨r, hr, -, hk, -⟩ := reportsExact P A L k s c hc (fun _ => hocc) hw
      exact absent r hr (Or.inl hk)
    · have hfit : ¬ Spot.RootFits P A s := fun hf => hw (fun _ => hf)
      obtain ⟨ns, hns⟩ := Primary.shape_fails (L := L) hfit
      have hr : (⟨s, .scope, .annotationShape ns, decide
          (Spot.Secondary P A L .scope s (.annotationShape ns))⟩ : Report) ∈ Reports P A L :=
        ⟨hns, fun _ => hocc, fun h => absurd h (by simp [Reason.WalksExpression]), by simp⟩
      exact absent _ hr (Or.inr (Or.inl rfl))

/-- Planning and its reports agree. -/
theorem reportsComplete_of (hF : FailsComplete) : ReportsComplete := by
  intro P A L
  constructor
  · intro hp
    ext r
    simp only [Set.mem_empty_iff_false, iff_false]
    intro hr
    have hf : ∃ c, Spot.Fails P A L r.kind r.spot c := ⟨r.reason, hr.1⟩
    exact (hF P A L r.kind r.spot).mpr hf (planned_holds hp r.spot r.kind)
  · intro h
    apply planned_iff_holds.mpr
    intro s k
    exact holds_of_no_report hF k (fun r hr => by simp [h] at hr) s

end Lemma.Ir
