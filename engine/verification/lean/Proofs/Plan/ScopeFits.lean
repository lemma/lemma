module
public import Proofs.Plan.OccParts
public import Proofs.Plan.ScopeNames

/-! Expression tree sizes and agreement of paired operands. -/

@[expose] public section

open Aeneas Aeneas.Std Result ControlFlow WP

namespace Lemma.Link

open Lemma.Ir Lemma.Proofs

/-- The number of nodes of the tree of an expression. -/
inductive scopeA_Cnt : Expr → Nat → Prop where
  | mk {e : Expr} {ns : List Nat} (hl : ns.length = e.parts.length)
      (h : ∀ (i : Nat) (h1 : i < e.parts.length) (h2 : i < ns.length),
        scopeA_Cnt e.parts[i] ns[i]) : scopeA_Cnt e (1 + ns.sum)

theorem scopeA_Cnt.pos {e : Expr} {n : Nat} (h : scopeA_Cnt e n) : 1 ≤ n := by
  cases h; omega

theorem scopeA_Cnt.inv {e : Expr} {n : Nat} (h : scopeA_Cnt e n) :
    ∃ ns : List Nat, n = 1 + ns.sum ∧ List.Forall₂ scopeA_Cnt e.parts ns := by
  cases h with
  | mk hl h =>
    rename_i ns
    refine ⟨ns, rfl, ?_⟩
    rw [List.forall₂_iff_get]
    exact ⟨hl.symm, fun i h1 h2 => by simpa using h i h1 h2⟩

theorem scopeA_fits_iff {x : Ann} {e : Expr} :
    Ann.Fits x e ↔ x.parts.length = e.parts.length ∧
      ∀ q ∈ x.parts.zip e.parts, Ann.Fits q.1 q.2 := by
  constructor
  · intro h; cases h with | node hl h => exact ⟨hl, h⟩
  · rintro ⟨hl, h⟩; exact .node hl h

end Lemma.Link
