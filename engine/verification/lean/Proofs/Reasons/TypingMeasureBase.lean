module
public import Proofs.Reasons.TypingSpecs

/-! One report pushed when a flag holds: the building block of the spots of the program, of a measure
and of a definition. -/

@[expose] public section

open Aeneas Aeneas.Std Result ControlFlow WP Lemma Lemma.Ir Lemma.Proofs

namespace Lemma.Link

/-- The report of the kind typing that `plan::typing_reasons::report` makes. -/
def tyRep (sp : plan.reports.Spot) (rsn : plan.reports.Reason) (sec : Bool) : plan.reports.Report :=
  { spot := sp, rejection := plan.reports.Rejection.Typing, reason := rsn, secondary := sec }

/-- A report is pushed where the flag holds, when the vector has room. -/
theorem cond_push (out : alloc.vec.Vec plan.reports.Report) (hroom : out.val.length < Usize.max)
    (sp : plan.reports.Spot) (rsn : plan.reports.Reason) (b : Bool) :
    ∃ out', (if b = true then
        (do let r ← plan.typing_reasons.report sp rsn false; alloc.vec.Vec.push out r)
      else ok out) = ok out' ∧
      out'.val = out.val ++ (if b = true then [tyRep sp rsn false] else []) ∧
      out'.val.length ≤ out.val.length + 1 := by
  cases b
  · exact ⟨out, by simp, by simp, by simp⟩
  · obtain ⟨o, ho, hv⟩ := Spec'.push out (tyRep sp rsn false) hroom
    refine ⟨o, ?_, by simpa using hv, by simp [hv]⟩
    simp only [↓reduceIte]
    unfold plan.typing_reasons.report
    simp only [bind_ok]
    exact ho

/-- A report is pushed where the flag does not hold, when the vector has room. -/
theorem cond_push_not (out : alloc.vec.Vec plan.reports.Report) (hroom : out.val.length < Usize.max)
    (sp : plan.reports.Spot) (rsn : plan.reports.Reason) (b : Bool) :
    ∃ out', (if b = true then ok out else
        (do let r ← plan.typing_reasons.report sp rsn false; alloc.vec.Vec.push out r)) = ok out' ∧
      out'.val = out.val ++ (if b = true then [] else [tyRep sp rsn false]) ∧
      out'.val.length ≤ out.val.length + 1 := by
  cases b
  · obtain ⟨o, ho, hv⟩ := Spec'.push out (tyRep sp rsn false) hroom
    refine ⟨o, ?_, by simpa using hv, by simp [hv]⟩
    simp only [Bool.false_eq_true, ↓reduceIte]
    unfold plan.typing_reasons.report
    simp only [bind_ok]
    exact ho
  · exact ⟨out, by simp, by simp, by simp⟩

/-- The report pushed where the flag does not hold stands for the reason that holds where `Pb` does. -/
theorem tyAre_cond_not {R : Reason → Reason → Prop} (sp : plan.reports.Spot) (F : Reason → Prop) (rsn : plan.reports.Reason)
    (c0 : Reason) (hrep : ReasonRep rsn c0) (hF : ¬ F c0) (b : Bool) (Pb : Prop)
    (hb : b = true ↔ ¬ Pb) :
    TyAre R sp F (if b = true then [] else [tyRep sp rsn false]) (fun c => c = c0 ∧ Pb) := by
  cases b
  · have hP : Pb := by
      by_contra hn; exact absurd (hb.mpr hn) (by simp)
    simp only [Bool.false_eq_true, ↓reduceIte]
    refine (TyAre.single sp F (tyRep sp rsn false) c0 rfl rfl hrep ?_).congr (fun c => ?_)
    · simp only [tyRep, Bool.false_eq_true, false_iff]; exact hF
    · simp [hP]
  · refine (TyAre.nil sp F).congr (fun c => ?_)
    have : ¬ Pb := hb.mp rfl
    simp [this]

/-- The report pushed where the flag holds stands for the reason that holds where `Pb` does. -/
theorem tyAre_cond {R : Reason → Reason → Prop} (sp : plan.reports.Spot) (F : Reason → Prop) (rsn : plan.reports.Reason)
    (c0 : Reason) (hrep : ReasonRep rsn c0) (hF : ¬ F c0) (b : Bool) (Pb : Prop)
    (hb : b = true ↔ Pb) :
    TyAre R sp F (if b = true then [tyRep sp rsn false] else []) (fun c => c = c0 ∧ Pb) := by
  cases b
  · refine (TyAre.nil sp F).congr (fun c => ?_)
    simp only [Bool.false_eq_true, false_iff] at hb
    simp [hb]
  · have hP : Pb := hb.mp rfl
    simp only [↓reduceIte]
    refine (TyAre.single sp F (tyRep sp rsn false) c0 rfl rfl hrep ?_).congr (fun c => ?_)
    · simp only [tyRep, Bool.false_eq_true, false_iff]; exact hF
    · simp [hP]

end Lemma.Link
