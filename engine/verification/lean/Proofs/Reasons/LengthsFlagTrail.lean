module
public import Specification.Link.ReasonsLengths
public import Proofs.Encode.ExprFun

/-! `FlagLengths`: the trail of a position of the walk of `lengths_reasons`, from the position to the
root through the parents (`reachable` collects it in `chain`). -/

@[expose] public section

open Aeneas Aeneas.Std Result ControlFlow WP Lemma.Ir

namespace Lemma.Link

/-- The position `j` of the walk, of the expression `e` at the path `ns` from the root position `0`
of the expression `e0`, and the positions from `j` down to the one below the root (`ch`, the position
`j` first). -/
inductive Trail (rp : ir.program.Program) (nodes : List plan.lengths_reasons.Walked) (e0 : Expr) :
    Nat → Expr → List Nat → List Nat → Prop
  | root {w : plan.lengths_reasons.Walked} :
      nodes[0]? = some w → ExprRep rp.exprs.nodes.val w.expr.val e0 → Trail rp nodes e0 0 e0 [] []
  | step {j pj : Nat} {w : plan.lengths_reasons.Walked} {e pe : Expr} {ns ch : List Nat} :
      nodes[j]? = some w → 0 < j → w.parent.val = pj → pj < j →
      Trail rp nodes e0 pj pe ns ch → pe.parts[w.index.val]? = some e →
      ExprRep rp.exprs.nodes.val w.expr.val e → Trail rp nodes e0 j e (ns ++ [w.index.val]) (j :: ch)

theorem walkedPath_trail (rp : ir.program.Program) (nodes : List plan.lengths_reasons.Walked)
    (e0 : Expr) (hroot : WalkedPath rp nodes 0 e0 []) :
    ∀ (j : Nat) (e : Expr) (ns : List Nat), WalkedPath rp nodes j e ns →
      ∃ ch, Trail rp nodes e0 j e ns ch := by
  intro j e ns h
  induction h with
  | root hw he =>
    rename_i w e'
    generalize hn0 : ([] : List Nat) = ns0 at hroot
    cases hroot with
    | root hw0 he0 =>
      rename_i w0
      rw [hw] at hw0
      cases hw0
      have := Lemma.Link.Encode.exprRep_functional _ _ _ he _ he0
      subst this
      exact ⟨[], Trail.root hw he⟩
    | step _ h0 => exact absurd h0 (by omega)
  | step hw hj hpar hlt hp hpart he ih =>
    obtain ⟨ch, hch⟩ := ih
    exact ⟨_, Trail.step hw hj hpar hlt hch hpart he⟩

theorem Trail.node {rp : ir.program.Program} {nodes : List plan.lengths_reasons.Walked} {e0 : Expr}
    {j : Nat} {e : Expr} {ns ch : List Nat} (h : Trail rp nodes e0 j e ns ch) :
    ∃ w, nodes[j]? = some w ∧ ExprRep rp.exprs.nodes.val w.expr.val e := by
  cases h with
  | root hw he => exact ⟨_, hw, he⟩
  | step hw _ _ _ _ _ he => exact ⟨_, hw, he⟩

theorem Trail.unique {rp : ir.program.Program} {nodes : List plan.lengths_reasons.Walked}
    {e0 : Expr} {j : Nat} {e : Expr} {ns ch : List Nat} (h : Trail rp nodes e0 j e ns ch) :
    ∀ {j' : Nat} {e' : Expr} {ns' : List Nat}, Trail rp nodes e0 j' e' ns' ch →
      j = j' ∧ e = e' ∧ ns = ns' := by
  induction h with
  | root hw he =>
    intro j' e' ns' h'
    generalize hns : ns' = ns2 at h'
    generalize hch : ([] : List Nat) = ch2 at h'
    cases h' with
    | root => exact ⟨rfl, rfl, by simp_all⟩
    | step => simp at hch
  | step hw hj hpar hlt hp hpart he ih =>
    intro j' e' ns' h'
    cases h' with
    | step hw' hj' hpar' hlt' hp' hpart' he' =>
      rename_i w'
      rw [hw] at hw'
      cases hw'
      obtain ⟨-, rfl, rfl⟩ := ih hp'
      rw [hpart] at hpart'
      cases hpart'
      exact ⟨rfl, rfl, rfl⟩

/-- The trail of an ancestor: dropping the first `c` positions of the trail. -/
theorem Trail.drop {rp : ir.program.Program} {nodes : List plan.lengths_reasons.Walked}
    {e0 : Expr} {j : Nat} {e : Expr} {ns ch : List Nat} (h : Trail rp nodes e0 j e ns ch) :
    ∀ c, c ≤ ch.length → ∃ q pe pns, Trail rp nodes e0 q pe pns (ch.drop c) ∧ ∃ rest, ns = pns ++ rest := by
  induction h with
  | root hw he =>
    intro c hc
    simp only [List.length_nil, nonpos_iff_eq_zero] at hc
    subst hc
    exact ⟨_, _, _, Trail.root hw he, [], rfl⟩
  | @step j pj w e pe ns ch hw hj hpar hlt hp hpart he ih =>
    intro c hc
    cases c with
    | zero =>
      exact ⟨_, _, _, Trail.step hw hj hpar hlt hp hpart he, [], by simp⟩
    | succ c =>
      simp only [List.length_cons] at hc
      obtain ⟨q, pe', pns, hq, rest, hrest⟩ := ih c (by omega)
      refine ⟨q, pe', pns, by simpa using hq, rest ++ [w.index.val], ?_⟩
      rw [hrest]; simp

theorem Trail.length_eq {rp : ir.program.Program} {nodes : List plan.lengths_reasons.Walked}
    {e0 : Expr} {j : Nat} {e : Expr} {ns ch : List Nat} (h : Trail rp nodes e0 j e ns ch) :
    ns.length = ch.length := by
  induction h with
  | root => rfl
  | step _ _ _ _ _ _ _ ih => simp [ih]

theorem Trail.cases' {rp : ir.program.Program} {nodes : List plan.lengths_reasons.Walked}
    {e0 : Expr} {j : Nat} {e : Expr} {ns ch : List Nat} (h : Trail rp nodes e0 j e ns ch) :
    (j = 0 ∧ e = e0 ∧ ns = [] ∧ ch = []) ∨
      ∃ (w : plan.lengths_reasons.Walked) (pj : Nat) (pe : Expr) (ns' ch' : List Nat),
        nodes[j]? = some w ∧ 0 < j ∧ w.parent.val = pj ∧ pj < j ∧ Trail rp nodes e0 pj pe ns' ch' ∧
        pe.parts[w.index.val]? = some e ∧ ExprRep rp.exprs.nodes.val w.expr.val e ∧
        ns = ns' ++ [w.index.val] ∧ ch = j :: ch' := by
  cases h with
  | root => exact Or.inl ⟨rfl, rfl, rfl, rfl⟩
  | step hw hj hpar hlt hp hpart he => exact Or.inr ⟨_, _, _, _, _, hw, hj, hpar, hlt, hp, hpart, he, rfl, rfl⟩

theorem Trail.length_le {rp : ir.program.Program} {nodes : List plan.lengths_reasons.Walked}
    {e0 : Expr} {j : Nat} {e : Expr} {ns ch : List Nat} (h : Trail rp nodes e0 j e ns ch) :
    ch.length ≤ j := by
  induction h with
  | root => simp
  | step _ _ _ hlt _ _ _ ih => simp only [List.length_cons]; omega

end Lemma.Link
