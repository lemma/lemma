module
public import Proofs.Reasons.LengthsFlagTrail
public import Proofs.Reasons.ScopeWalk
public import Proofs.Reasons.TypingNoTypeKids
public import Proofs.Reasons.TypingWalkReach
public import Proofs.Plan.TypingNarrowSub

/-! `FlagLengths`: the walk of the names along a trail, as a function (`nameFollow`), and the sizes
of the evidence along a trail. -/

@[expose] public section

open Lemma.Ir

namespace Lemma.Link

theorem lf_walk_split {C N : Type} (step : C → N → Nat → C → N → Prop) :
    ∀ (a b : List Nat) (c : C) (n : N) (c' : C) (n' : N), Walk step (a ++ b) c n c' n' →
      ∃ c1 n1, Walk step a c n c1 n1 ∧ Walk step b c1 n1 c' n'
  | [], b, c, n, c', n', h => ⟨c, n, ⟨rfl, rfl⟩, h⟩
  | i :: a, b, c, n, c', n', h => by
    obtain ⟨c1, n1, hs, hw⟩ := h
    obtain ⟨c2, n2, h1, h2⟩ := lf_walk_split step a b c1 n1 c' n' hw
    exact ⟨c2, n2, ⟨c1, n1, hs, h1⟩, h2⟩

theorem lf_walk_unique (P : Program) (ns : List Nat) (Γ : Scope) (e : Expr) (Γ1 Γ2 : Scope)
    (x1 x2 : Expr) (h1 : Walk P.NameStep ns Γ e Γ1 x1) (h2 : Walk P.NameStep ns Γ e Γ2 x2) :
    Γ1 = Γ2 ∧ x1 = x2 := by
  have a1 := (SC.walk_name_iff P ns Γ e Γ1 x1).mp h1
  have a2 := (SC.walk_name_iff P ns Γ e Γ2 x2).mp h2
  rw [a1] at a2
  simp only [Option.some.injEq, Prod.mk.injEq] at a2
  exact ⟨a2.1, a2.2⟩

/-- The expression that the walk of the names ends at is the expression of the trail. -/
theorem Trail.walk_expr {rp : ir.program.Program} {nodes : List plan.lengths_reasons.Walked}
    {e0 : Expr} {j : Nat} {e : Expr} {ns ch : List Nat} (h : Trail rp nodes e0 j e ns ch)
    (P : Program) (Γ : Scope) (Γ' : Scope) (x : Expr) (hw : Walk P.NameStep ns Γ e0 Γ' x) :
    x = e := by
  induction h generalizing Γ' x with
  | root => exact hw.2
  | step hw' hj hpar hlt hp hpart he ih =>
    obtain ⟨c1, n1, h1, h2⟩ := lf_walk_split P.NameStep _ _ _ _ _ _ hw
    have := ih c1 n1 h1
    subst this
    obtain ⟨c2, n2, hs, hh, hh2⟩ := h2
    subst hh; subst hh2
    have := (SC.nameStep_iff P c1 _ _ _ _).mp hs
    rw [hpart] at this
    exact (Option.some.inj this.1).symm

theorem Trail.fits {rp : ir.program.Program} {nodes : List plan.lengths_reasons.Walked}
    {e0 : Expr} {j : Nat} {e : Expr} {ns ch : List Nat} (h : Trail rp nodes e0 j e ns ch)
    {a0 : Ann} (hf : Ann.Fits a0 e0) :
    ∃ a', Ann.Fits a' e ∧ ns.length + a'.size ≤ a0.size := by
  induction h with
  | root => exact ⟨a0, hf, by simp⟩
  | step hw hj hpar hlt hp hpart he ih =>
    obtain ⟨a'', hf'', hsz⟩ := ih
    obtain ⟨a', ha', hf'⟩ := fits_idx hf'' hpart
    have := part_size_lt ha'
    exact ⟨a', hf', by simp only [List.length_append, List.length_singleton]; omega⟩

end Lemma.Link
