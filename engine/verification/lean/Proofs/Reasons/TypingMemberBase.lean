module
public import Proofs.Reasons.TypingSpecs

/-! The reasons of the typing at the spot of a member: the vector as it grows (`Acc`), the push of a
report that stands for a reason (`Acc.push_if`), and the member that the spot names. -/

@[expose] public section

open Aeneas Aeneas.Std Result ControlFlow WP Lemma Lemma.Ir Lemma.Proofs

namespace Lemma.Link

open Classical

/-- From `out0` to `out` the vector gained reports (at most `n`) that stand for the reasons of `Q`, each
once, at the spot `sp`, flagged by `F`. -/
def Acc (R : Reason → Reason → Prop) (sp : plan.reports.Spot) (F : Reason → Prop) (out0 out : alloc.vec.Vec plan.reports.Report)
    (Q : Reason → Prop) (n : Nat) : Prop :=
  ∃ new, out.val = out0.val ++ new ∧ TyAre R sp F new Q ∧ new.length ≤ n

variable {R : Reason → Reason → Prop}

theorem Acc.refl (sp : plan.reports.Spot) (F : Reason → Prop) (out : alloc.vec.Vec plan.reports.Report) :
    Acc R sp F out out (fun _ => False) 0 :=
  ⟨[], by simp, TyAre.nil sp F, by simp⟩

theorem Acc.congr {sp : plan.reports.Spot} {F : Reason → Prop} {out0 out : alloc.vec.Vec plan.reports.Report}
    {Q Q' : Reason → Prop} {n : Nat} (h : Acc R sp F out0 out Q n) (hQ : ∀ c, Q c ↔ Q' c) :
    Acc R sp F out0 out Q' n := by
  obtain ⟨new, h1, h2, h3⟩ := h
  exact ⟨new, h1, h2.congr hQ, h3⟩

theorem Acc.mono {sp : plan.reports.Spot} {F : Reason → Prop} {out0 out : alloc.vec.Vec plan.reports.Report}
    {Q : Reason → Prop} {n m : Nat} (h : Acc R sp F out0 out Q n) (hn : n ≤ m) :
    Acc R sp F out0 out Q m := by
  obtain ⟨new, h1, h2, h3⟩ := h
  exact ⟨new, h1, h2, by omega⟩

theorem Acc.trans {sp : plan.reports.Spot} {F : Reason → Prop}
    {out0 out1 out2 : alloc.vec.Vec plan.reports.Report} {Q1 Q2 : Reason → Prop} {n1 n2 : Nat}
    (h1 : Acc R sp F out0 out1 Q1 n1) (h2 : Acc R sp F out1 out2 Q2 n2)
    (hd : ∀ c c', Q1 c → Q2 c' → R c c') :
    Acc R sp F out0 out2 (fun c => Q1 c ∨ Q2 c) (n1 + n2) := by
  obtain ⟨new1, e1, a1, l1⟩ := h1
  obtain ⟨new2, e2, a2, l2⟩ := h2
  refine ⟨new1 ++ new2, ?_, a1.append a2 hd, by simp; omega⟩
  rw [e2, e1]; simp

theorem Acc.length {sp : plan.reports.Spot} {F : Reason → Prop}
    {out0 out : alloc.vec.Vec plan.reports.Report} {Q : Reason → Prop} {n : Nat}
    (h : Acc R sp F out0 out Q n) : out.val.length ≤ out0.val.length + n := by
  obtain ⟨new, e, -, l⟩ := h
  rw [e]; simp; omega

/-- The order of the reasons of the typing at the spot of a member. -/
abbrev MemberLt (P : Program) (A : Annotations) (dl ll : Nat) : Reason → Reason → Prop :=
  RLt (rowAt P A .typing (.member dl ll))

/-- A report is pushed when the condition holds. -/
theorem Acc.push_if {sp : plan.reports.Spot} {F : Reason → Prop}
    {out0 out : alloc.vec.Vec plan.reports.Report} {Q : Reason → Prop} {n : Nat}
    (h : Acc R sp F out0 out Q n) (b : Bool) (p : Prop) (hb : b = true ↔ p)
    (r : plan.reports.Reason) (c : Reason) (hrep : ReasonRep r c) (sec : Bool)
    (hf : sec = true ↔ F c) (hord : ∀ c', Q c' → R c' c)
    (hroom : out0.val.length + n + 1 < Usize.max) :
    Spec' (if b = true then (do
        let x ← plan.typing_reasons.report sp r sec
        alloc.vec.Vec.push out x) else ok out)
      (fun out' => Acc R sp F out0 out' (fun c' => Q c' ∨ (c' = c ∧ p)) (n + 1)) := by
  have hl := h.length
  by_cases hbt : b = true
  · simp only [hbt, ↓reduceIte]
    simp only [plan.typing_reasons.report, Std.bind_ok]
    refine Spec'.mono (Spec'.push out _ (by omega)) ?_
    intro out' ho
    obtain ⟨new, e, a, l⟩ := h
    refine ⟨new ++ [⟨sp, plan.reports.Rejection.Typing, r, sec⟩], by rw [ho, e]; simp, ?_, by simp; omega⟩
    have := a.append (TyAre.single sp F ⟨sp, plan.reports.Rejection.Typing, r, sec⟩ c rfl rfl hrep hf)
      (fun c' c'' h1 h2 => h2 ▸ hord c' h1)
    refine this.congr (fun c' => ?_)
    have hp := hb.mp hbt
    constructor
    · rintro (h | h) <;> [exact Or.inl h; exact Or.inr ⟨h, hp⟩]
    · rintro (h | ⟨h, _⟩) <;> [exact Or.inl h; exact Or.inr h]
  · simp only [hbt]
    refine Spec'.of_ok ?_
    obtain ⟨new, e, a, l⟩ := h
    refine ⟨new, e, a.congr (fun c' => ?_), by omega⟩
    constructor
    · exact Or.inl
    · rintro (h | ⟨h, hp⟩)
      · exact h
      · exact absurd (hb.mpr hp) hbt

/-- A report is pushed unless the condition holds. -/
theorem Acc.push_unless {sp : plan.reports.Spot} {F : Reason → Prop}
    {out0 out : alloc.vec.Vec plan.reports.Report} {Q : Reason → Prop} {n : Nat}
    (h : Acc R sp F out0 out Q n) (b : Bool) (p : Prop) (hb : b = true ↔ ¬ p)
    (r : plan.reports.Reason) (c : Reason) (hrep : ReasonRep r c) (sec : Bool)
    (hf : sec = true ↔ F c) (hord : ∀ c', Q c' → R c' c)
    (hroom : out0.val.length + n + 1 < Usize.max) :
    Spec' (if b = true then ok out else (do
        let x ← plan.typing_reasons.report sp r sec
        alloc.vec.Vec.push out x))
      (fun out' => Acc R sp F out0 out' (fun c' => Q c' ∨ (c' = c ∧ p)) (n + 1)) := by
  have hnb : (!b) = true ↔ p := by
    cases b <;> simp at hb ⊢ <;> tauto
  have := Acc.push_if h (!b) p hnb r c hrep sec hf hord hroom
  cases b
  · simpa using this
  · simp only [Bool.not_true] at this
    simp only [↓reduceIte]
    refine Spec'.of_ok ?_
    simp only [Bool.false_eq_true, ↓reduceIte] at this
    obtain ⟨o, ho, hq⟩ := this
    have : o = out := by simpa using ho.symm
    subst this
    obtain ⟨new, e, a, l⟩ := h
    refine ⟨new, e, a.congr (fun c' => ?_), by omega⟩
    constructor
    · exact Or.inl
    · rintro (h | ⟨h, hp⟩)
      · exact h
      · exact absurd hp (by simpa using hb.mp rfl)

end Lemma.Link
