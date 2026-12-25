module
public import Proofs.Query.InspectionScan
public import Proofs.RequiredInputs

@[expose] public section

namespace Lemma.Ir

variable {c : Ctx} {A : Annotations} {π : Place} {k : Key}

theorem negativeProbe_iff {op : Op} {args : List Expr} :
    negativeProbe op args = true ↔ op = .not ∧ ∃ x, args = [.isVeto x] := by
  unfold negativeProbe
  split
  · exact iff_of_true rfl ⟨rfl,_,rfl⟩
  · rename_i h
    exact iff_of_false (by decide) (by rintro ⟨rfl,x,rfl⟩; exact h x rfl rfl)

/-- Every successful request supplies the additional keys required to
settle a veto inspection. All ordinary accepting results are preserved. -/
theorem ReportedRequired.bounds (setup : Setup c A) :
    (RequiredByForm c A π k → ReportedRequired c A π k) ∧ (ReportedRequired c A π k → SemanticRequired c A π k) := by
  obtain ⟨Φ,x⟩ := π
  unfold ReportedRequired
  dsimp only
  split
  · rename_i operand
    have limits := (conditional_bounds (π := ⟨Φ,.isVeto operand⟩) (k := k) setup ∅).2.2
    rw [InspectionScan.refined_iff] at limits
    exact limits
  · rename_i op args
    split
    · rename_i neg
      obtain ⟨rfl,x,rfl⟩ := negativeProbe_iff.mp neg
      refine ⟨fun old => ?_,InspectionRequired.mandatory⟩
      have base := inspection_base_analysis c (c.MayInst A) Φ x
      cases old with
      | strict part required =>
        simp only [Expr.strictParts,List.mem_singleton] at part
        subst part
        exact (base.2 _ required).elim
      | never no =>
        exact (no (.strict trivial (by simpa [Expr.strictParts] using base.1))).elim
    · exact ⟨id,RequiredByForm.required⟩
  · exact ⟨id,RequiredByForm.required⟩

/-- Negating the observation changes its truth value, never the keys
required to determine it. -/
theorem ReportedRequired.negated (Φ : Frame) (x : Expr) :
    ReportedRequired c A ⟨Φ,.prim .not [.isVeto x]⟩ k ↔ ReportedRequired c A ⟨Φ,.isVeto x⟩ k := by
  change InspectionRequired c.prog ⟨Φ,.prim .not [.isVeto x]⟩ k ↔ InspectionRequired c.prog ⟨Φ,x⟩ k
  constructor
  · intro h
    cases h with
    | strict part required =>
      simp [Expr.strictParts] at part
      subst_vars
      cases required with
      | inspect operand => exact operand
      | strict part _ => simp [Expr.strictParts,Expr.bodyOp?] at part
  · exact fun h => .strict (by simp [Expr.strictParts]) (.inspect h)

theorem ReportedRequired.split {c : Ctx} {A : Annotations} {π g : Place} {k : Key}
    {r : GuardResult} (h : ReportedRequired c A π k) : SplitRequired c A g r π k := by
  obtain ⟨Φ,e⟩ := π
  unfold ReportedRequired at h
  dsimp only at h
  split at h
  · exact .inspect h
  · rename_i op args
    split at h
    · rename_i neg
      obtain ⟨rfl,x,rfl⟩ := negativeProbe_iff.mp neg
      have child := (ReportedRequired.negated (c := c) (A := A) (k := k) Φ x).mp h
      exact .strict (p := .isVeto x) (by simp [Expr.strictParts]) (.inspect child)
    · exact .base h
  · exact .base h

/-- The scan is included in every conditional analysis. Both inspection
forms require the same keys even before a shared guard is selected. -/
theorem ReportedRequired.refined {guards : Set Place} (h : ReportedRequired c A π k) :
    RefinedRequired c A π guards k :=
  .of_all fun _ => h.split

theorem ReportedRequired.required (h : ReportedRequired c A π k) (setup : Setup c A) :
    SemanticRequired c A π k := (bounds setup).2 h

end Lemma.Ir
