module
public import Proofs.Plan.ScopeResolves2

/-! The step of `resolves`: what the names of an expression resolving is, by the expression and
the scopes of its parts. -/

@[expose] public section

open Aeneas Aeneas.Std Result ControlFlow WP

namespace Lemma.Ir

/-- An expression with no body: its names and those of its parts resolve. -/
theorem scopeA_res_plain (P : Program) (Γ : Scope) (e : Expr) (h : e.bodyOp? = none) :
    P.Resolves Γ e ↔ P.NameOk Γ e ∧ ∀ p ∈ e.parts, P.Resolves Γ p := by
  rw [scopeA_resolves_iff]
  constructor
  · rintro ⟨h0, h1⟩
    exact ⟨h0, fun p hp => h1 Γ p (.part h hp)⟩
  · rintro ⟨h0, h1⟩
    refine ⟨h0, fun Γc c hc => ?_⟩
    cases hc with
    | part _ hp => exact h1 c hp
    | operand hb => rw [h] at hb; cases hb
    | body hb _ => rw [h] at hb; cases hb

/-- A list operator whose operand has no least element type: no scope for its body. -/
theorem scopeA_res_nobody (P : Program) (Γ : Scope) (e l b : Expr) (h : e.bodyOp? = some (l, b))
    (hn : ∀ E0, ¬ Typed.LeastElem P Γ l E0) :
    P.Resolves Γ e ↔ P.NameOk Γ e ∧ P.Resolves Γ l := by
  rw [scopeA_resolves_iff]
  constructor
  · rintro ⟨h0, h1⟩
    exact ⟨h0, h1 Γ l (.operand h)⟩
  · rintro ⟨h0, h1⟩
    refine ⟨h0, fun Γc c hc => ?_⟩
    cases hc with
    | part hn' _ => rw [h] at hn'; cases hn'
    | operand hb => rw [h] at hb; cases hb; exact h1
    | body hb hl =>
      rw [h] at hb
      obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Option.some.inj hb)
      exact absurd hl (hn _)

/-- A list operator whose operand has the least element type `E0`. -/
theorem scopeA_res_list (P : Program) (Γ : Scope) (e l b : Expr) (E0 : Elem)
    (h : e.bodyOp? = some (l, b)) (hl : Typed.LeastElem P Γ l E0) :
    P.Resolves Γ e ↔ P.NameOk Γ e ∧ P.Resolves Γ l ∧ P.Resolves (Γ.push (.elem E0)) b := by
  rw [scopeA_resolves_iff]
  constructor
  · rintro ⟨h0, h1⟩
    exact ⟨h0, h1 Γ l (.operand h), h1 _ b (.body h hl)⟩
  · rintro ⟨h0, h1, h2⟩
    refine ⟨h0, fun Γc c hc => ?_⟩
    cases hc with
    | part hn' _ => rw [h] at hn'; cases hn'
    | operand hb => rw [h] at hb; cases hb; exact h1
    | body hb hl' =>
      rw [h] at hb
      obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Option.some.inj hb)
      rw [Lemma.Ir.Typing.elemSub_antisymm (hl'.2 _ hl.1) (hl.2 _ hl'.1)]
      exact h2

end Lemma.Ir
