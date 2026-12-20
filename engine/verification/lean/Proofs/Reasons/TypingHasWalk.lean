module
public import Proofs.Reports.ScopeWalk
public import Proofs.Reports.FailsComplete
public import Proofs.Reports.ReportsCompleteOf
public import Proofs.Plan.TypingFormsParts

/-! `Primary.has_walk` of `Proofs/Reports/ReportsPrimary.lean`, copied: that module imports
`PrimaryChain`, which does not build. -/

@[expose] public section

namespace Lemma.Ir

open Classical
open Lemma.Ir.Typing

namespace TyHas

variable {P : Program}

/-- A part of an expression that has a type has a type, in the scope of the step. -/
theorem has_part {Γ Γ' : Scope} {e p : Expr} {i : Nat} (hΓ : Scope.WF P Γ) (h : Typed.Has P Γ e)
    (hs : P.TypeStep Γ e i Γ' p) : Typed.Has P Γ' p := by
  obtain ⟨T, hT⟩ := h
  obtain ⟨hp, hm⟩ := hs
  obtain ⟨T0, h0, -⟩ := Typed.hd hT
  rcases hb : e.bodyOp? with _ | ⟨l, b⟩
  · simp only [hb] at hm
    subst hm
    exact hd_parts h0 hb p (List.mem_of_getElem? hp)
  · simp only [hb] at hm
    have hparts := Lemma.Ir.Expr.parts_of_bodyOp hb
    obtain ⟨E, T', h1, h2⟩ := hd_body h0 hb
    by_cases hi : i = 1
    · simp only [hi, ite_true] at hm
      obtain ⟨E0, hE0, rfl⟩ := hm
      rw [hparts] at hp
      simp [hi] at hp
      subst hp
      exact Typed.has_body_canonical hΓ hT hb hE0
    · simp only [hi, ite_false] at hm
      subst hm
      rw [hparts] at hp
      have hi0 : i = 0 := by
        rcases i with _ | _ | i
        · rfl
        · exact absurd rfl hi
        · simp at hp
      subst hi0
      simp at hp
      subst hp
      exact ⟨_, h1⟩

/-- A typed expression has a type at the end of every walk of the typing. -/
theorem has_walk :
    ∀ (ns : List Nat) (Γ : Scope) (e : Expr) (Γc : Scope) (xc : Expr),
      Walk P.TypeStep ns Γ e Γc xc → Scope.WF P Γ → Typed.Has P Γ e → Typed.Has P Γc xc := by
  intro ns
  induction ns with
  | nil =>
    intro Γ e Γc xc w _ h
    obtain ⟨rfl, rfl⟩ := w
    exact h
  | cons i ns ih =>
    intro Γ e Γc xc w hΓ h
    obtain ⟨Γ1, p1, s, w⟩ := w
    refine ih Γ1 p1 Γc xc w ?_ (has_part hΓ h s)
    exact Scoped.type_walk_wf [i] Γ e Γ1 p1 ⟨Γ1, p1, s, rfl, rfl⟩ hΓ

end TyHas

end Lemma.Ir
