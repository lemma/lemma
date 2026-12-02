module
public import Proofs.Reasons.SizeProgramReports
public import Proofs.Reasons.Steps
public import Proofs.Reasons.SizeFinal
public import Specification.Link.ReasonsSize

/-! The reasons of the kinds size and steps: `Decide.reasonsSize` and `Decide.reasonsSteps`. The
reasons are of the spot of the program only; no reason is secondary. -/

@[expose] public section

open Aeneas Aeneas.Std Result ControlFlow WP Lemma Lemma.Ir Lemma.Link

namespace Lemma.Link

/-- No cause of the kind size or steps holds at a spot that is not the program. -/
theorem fails_other (P : Program) (A : Annotations) (L : Limits) (k : Rejection)
    (hk : k = .size ∨ k = .steps) (x : Spot) (hx : x ≠ .program) (c : Reason) :
    ¬ Spot.Fails P A L k x c := by
  rcases hk with rfl | rfl <;> cases x <;> simp_all [Spot.Fails]

/-- `size_reasons` gives the reports of the kind size at the spot. -/
theorem reasonsSize_proof : Decide.reasonsSize := by
  intro d P A L hrep hP hA hL sh hsh s x hsx out hroom
  have hin : PlanInputs d.program d.annotations P A :=
    ⟨hrep.1, hrep.2.1, hrep.2.2.1, hrep.2.2.2.1, hP, hA⟩
  unfold plan.reasons.size_reasons plan.size_reasons.size_reports
  have hother : x ≠ .program → ∀ y ∈ Reports P A L, y.kind = .size → y.spot = x → False := by
    intro hx y hy hk hs
    have h := hy.1
    rw [hk, hs] at h
    exact fails_other P A L .size (Or.inl rfl) x hx y.reason h
  cases s with
  | Program =>
    cases x with
    | program =>
      have hQ : ∀ c, RS.QProgTot P A c ↔ Spot.Fails P A L (rejectionIr .Size) .program c ∧
          (c.InExpression → ¬ P.TooManyOccurrences A) ∧
          (c.WalksExpression → Spot.RootFits P A .program) := fun c => Iff.rfl
      have hsec : ∀ c, ¬ Spot.Secondary P A L (rejectionIr .Size) .program c := fun c h => by
        simp [Spot.Secondary] at h
      have hcap := cap_of_room P A L .Size (RS.QProgTot P A) hQ hsec out.val.length hroom
      have hsp := RS.program_reports_spec d.program d.annotations P A L hin sh hsh
        (RS.QProgTot P A) out hcap (fun c h => h)
      obtain ⟨out', hout', new, hnew, hare⟩ := Lemma.Proofs.spec_imp_exists hsp
      obtain ⟨h1, h2, h3⟩ := reports_final P A L .Size new _ hare hQ hsec
      exact ⟨out', new, hout', hnew, h1, h2, h3⟩
    | _ => exact absurd hsx (by simp [SpotRep])
  | Measure m =>
    cases x with
    | measure n =>
      exact ⟨out, [], rfl, by simp, by simp, fun y hy hk hs =>
        (hother (by simp) y hy hk hs).elim, List.Pairwise.nil⟩
    | _ => exact absurd hsx (by simp [SpotRep])
  | Definition m =>
    cases x with
    | definition n =>
      exact ⟨out, [], rfl, by simp, by simp, fun y hy hk hs =>
        (hother (by simp) y hy hk hs).elim, List.Pairwise.nil⟩
    | _ => exact absurd hsx (by simp [SpotRep])
  | Member m l =>
    cases x with
    | member n k =>
      exact ⟨out, [], rfl, by simp, by simp, fun y hy hk hs =>
        (hother (by simp) y hy hk hs).elim, List.Pairwise.nil⟩
    | _ => exact absurd hsx (by simp [SpotRep])
  | Size m n u =>
    cases x with
    | size a b c =>
      exact ⟨out, [], rfl, by simp, by simp, fun y hy hk hs =>
        (hother (by simp) y hy hk hs).elim, List.Pairwise.nil⟩
    | _ => exact absurd hsx (by simp [SpotRep])

/-- `steps_reasons` gives the reports of the kind steps at the spot. -/
theorem reasonsSteps_proof : Decide.reasonsSteps := by
  intro d P A L hrep hP hA hL sh hsh s x hsx out hroom
  have hin : PlanInputs d.program d.annotations P A :=
    ⟨hrep.1, hrep.2.1, hrep.2.2.1, hrep.2.2.2.1, hP, hA⟩
  have hother : x ≠ .program → ∀ y ∈ Reports P A L, y.kind = .steps → y.spot = x → False := by
    intro hx y hy hk hs
    have h := hy.1
    rw [hk, hs] at h
    exact fails_other P A L .steps (Or.inr rfl) x hx y.reason h
  unfold plan.reasons.steps_reasons
  cases s with
  | Program =>
    cases x with
    | program =>
      have hQ : ∀ c, RS.QSteps P A L c ↔ Spot.Fails P A L (rejectionIr .Steps) .program c ∧
          (c.InExpression → ¬ P.TooManyOccurrences A) ∧
          (c.WalksExpression → Spot.RootFits P A .program) := fun c => Iff.rfl
      have hsec : ∀ c, ¬ Spot.Secondary P A L (rejectionIr .Steps) .program c := fun c h => by
        simp [Spot.Secondary] at h
      have hcap := cap_of_room P A L .Steps (RS.QSteps P A L) hQ hsec out.val.length hroom
      have hsp := RS.steps_reports_spec d.program d.annotations P A L hin d.limits hrep.2.2.2.2.2
        sh hsh (RS.QSteps P A L) out hcap (fun c h => h)
      obtain ⟨out', hout', new, hnew, hare⟩ := Lemma.Proofs.spec_imp_exists hsp
      obtain ⟨h1, h2, h3⟩ := reports_final P A L .Steps new _ hare hQ hsec
      exact ⟨out', new, hout', hnew, h1, h2, h3⟩
    | _ => exact absurd hsx (by simp [SpotRep])
  | Measure m =>
    cases x with
    | measure n =>
      exact ⟨out, [], by simp [plan.steps_reasons.steps_reports], by simp, by simp,
        fun y hy hk hs => (hother (by simp) y hy hk hs).elim, List.Pairwise.nil⟩
    | _ => exact absurd hsx (by simp [SpotRep])
  | Definition m =>
    cases x with
    | definition n =>
      exact ⟨out, [], by simp [plan.steps_reasons.steps_reports], by simp, by simp,
        fun y hy hk hs => (hother (by simp) y hy hk hs).elim, List.Pairwise.nil⟩
    | _ => exact absurd hsx (by simp [SpotRep])
  | Member m l =>
    cases x with
    | member n k =>
      exact ⟨out, [], by simp [plan.steps_reasons.steps_reports], by simp, by simp,
        fun y hy hk hs => (hother (by simp) y hy hk hs).elim, List.Pairwise.nil⟩
    | _ => exact absurd hsx (by simp [SpotRep])
  | Size m n u =>
    cases x with
    | size a b c =>
      exact ⟨out, [], by simp [plan.steps_reasons.steps_reports], by simp, by simp,
        fun y hy hk hs => (hother (by simp) y hy hk hs).elim, List.Pairwise.nil⟩
    | _ => exact absurd hsx (by simp [SpotRep])

end Lemma.Link
