module
public import Proofs.Reasons.TypingShapeLoops

/-! The pushes of `definition_reasons`, and the loop over the tables. -/

@[expose] public section

open Aeneas Aeneas.Std Result ControlFlow WP Lemma Lemma.Ir Lemma.Proofs

namespace Lemma.Link

open Classical

variable {R : Reason → Reason → Prop}

/-- `if b then ok out else push (report ...)`: a report for the reason unless `b`. -/
theorem push_unless (sp : plan.reports.Spot) (F : Reason → Prop) (b : Bool)
    (rs : plan.reports.Reason) (c : Reason) (hc : ReasonRep rs c) (hF : ¬ F c)
    (out : alloc.vec.Vec plan.reports.Report) (hroom : out.val.length < Usize.max) :
    ∃ out' new, (if b = true then ok out else do
        let r ← plan.typing_reasons.report sp rs false
        alloc.vec.Vec.push out r) = ok out' ∧ out'.val = out.val ++ new ∧
      TyAre R sp F new (fun c' => c' = c ∧ b = false) ∧ new.length ≤ 1 := by
  cases b with
  | true =>
    refine ⟨out, [], by simp, by simp, ?_, by simp⟩
    exact (TyAre.nil sp F).congr (fun c' => by simp)
  | false =>
    obtain ⟨a, ha, hq⟩ := Spec'.push out
      (⟨sp, plan.reports.Rejection.Typing, rs, false⟩ : plan.reports.Report)
      hroom
    refine ⟨a, [(⟨sp, plan.reports.Rejection.Typing, rs, false⟩ : plan.reports.Report)], ?_, hq, ?_, by simp⟩
    · simp [plan.typing_reasons.report, ha]
    · refine (TyAre.single sp F _ c rfl rfl hc ?_).congr (fun c' => by simp)
      simp only [Bool.false_eq_true, false_iff]
      exact hF

/-- `if b then push (report ...) else ok out`: a report for the reason when `b`. -/
theorem push_when (sp : plan.reports.Spot) (F : Reason → Prop) (b : Bool)
    (rs : plan.reports.Reason) (c : Reason) (hc : ReasonRep rs c) (hF : ¬ F c)
    (out : alloc.vec.Vec plan.reports.Report) (hroom : out.val.length < Usize.max) :
    ∃ out' new, (if b = true then (do
        let r ← plan.typing_reasons.report sp rs false
        alloc.vec.Vec.push out r) else ok out) = ok out' ∧ out'.val = out.val ++ new ∧
      TyAre R sp F new (fun c' => c' = c ∧ b = true) ∧ new.length ≤ 1 := by
  cases b with
  | false =>
    refine ⟨out, [], by simp, by simp, ?_, by simp⟩
    exact (TyAre.nil sp F).congr (fun c' => by simp)
  | true =>
    obtain ⟨a, ha, hq⟩ := Spec'.push out
      (⟨sp, plan.reports.Rejection.Typing, rs, false⟩ : plan.reports.Report)
      hroom
    refine ⟨a, [(⟨sp, plan.reports.Rejection.Typing, rs, false⟩ : plan.reports.Report)], ?_, hq, ?_, by simp⟩
    · simp [plan.typing_reasons.report, ha]
    · refine (TyAre.single sp F _ c rfl rfl hc ?_).congr (fun c' => by simp)
      simp only [Bool.false_eq_true, false_iff]
      exact hF

end Lemma.Link
