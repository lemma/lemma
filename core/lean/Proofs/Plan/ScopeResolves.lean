module
public import Proofs.Plan.ScopeOk2

/-! `Program.Resolves` is decided one expression at a time (`Program.InScope` has the occurrences
of an expression with the scope of each): the names of an expression resolve when those of the
expression and of the expressions that it has in scope resolve. -/

@[expose] public section

namespace Lemma.Ir

/-- An expression in scope of another, one step: a part of an expression with no body has its
scope; the operand of a list operator has it; the body of a list operator has the scope with a
binder of the least element type of the operand (`Typed.LeastElem`). -/
inductive scopeA_Child (P : Program) : Scope → Expr → Scope → Expr → Prop where
  | part {Γ : Scope} {e p : Expr} (hn : e.bodyOp? = none) (hp : p ∈ e.parts) :
      scopeA_Child P Γ e Γ p
  | operand {Γ : Scope} {e l b : Expr} (hb : e.bodyOp? = some (l, b)) :
      scopeA_Child P Γ e Γ l
  | body {Γ : Scope} {e l b : Expr} {E : Elem} (hb : e.bodyOp? = some (l, b))
      (hl : Typed.LeastElem P Γ l E) : scopeA_Child P Γ e (Γ.push (.elem E)) b

/-- A child of a root has the descendants of the root that the child has. -/
theorem scopeA_inscope_head {P : Program} {Γ Γc Γ' : Scope} {e c u : Expr}
    (hc : scopeA_Child P Γ e Γc c) (h : Program.InScope P Γc c Γ' u) :
    Program.InScope P Γ e Γ' u := by
  revert hc
  induction h with
  | refl =>
    intro hc
    cases hc with
    | part hn hp => exact .part .refl hn hp
    | operand hb => exact .operand .refl hb
    | body hb hl => exact .body .refl hb hl
  | part _ hn hp ih => intro hc; exact .part (ih hc) hn hp
  | operand _ hb ih => intro hc; exact .operand (ih hc) hb
  | body _ hb hl ih => intro hc; exact .body (ih hc) hb hl

/-- The first step to a descendant. -/
theorem scopeA_inscope_first {P : Program} {Γ Γ' : Scope} {e u : Expr}
    (h : Program.InScope P Γ e Γ' u) :
    (Γ' = Γ ∧ u = e) ∨ ∃ Γc c, scopeA_Child P Γ e Γc c ∧ Program.InScope P Γc c Γ' u := by
  induction h with
  | refl => exact Or.inl ⟨rfl, rfl⟩
  | part _ hn hp ih =>
    rcases ih with ⟨rfl, rfl⟩ | ⟨Γc, c, hc, hs⟩
    · exact Or.inr ⟨_, _, .part hn hp, .refl⟩
    · exact Or.inr ⟨Γc, c, hc, .part hs hn hp⟩
  | operand _ hb ih =>
    rcases ih with ⟨rfl, rfl⟩ | ⟨Γc, c, hc, hs⟩
    · exact Or.inr ⟨_, _, .operand hb, .refl⟩
    · exact Or.inr ⟨Γc, c, hc, .operand hs hb⟩
  | body _ hb hl ih =>
    rcases ih with ⟨rfl, rfl⟩ | ⟨Γc, c, hc, hs⟩
    · exact Or.inr ⟨_, _, .body hb hl, .refl⟩
    · exact Or.inr ⟨Γc, c, hc, .body hs hb hl⟩

/-- The names of an expression resolve exactly when those of the expression itself and of what it
has in scope one step down do. -/
theorem scopeA_resolves_iff (P : Program) (Γ : Scope) (e : Expr) :
    P.Resolves Γ e ↔ P.NameOk Γ e ∧
      ∀ Γc c, scopeA_Child P Γ e Γc c → P.Resolves Γc c := by
  constructor
  · intro h
    refine ⟨h Γ e .refl, fun Γc c hc Γ' u hs => h Γ' u (scopeA_inscope_head hc hs)⟩
  · rintro ⟨h0, h1⟩ Γ' u hs
    rcases scopeA_inscope_first hs with ⟨rfl, rfl⟩ | ⟨Γc, c, hc, hs'⟩
    · exact h0
    · exact h1 Γc c hc Γ' u hs'

end Lemma.Ir
