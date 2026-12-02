module
public import Proofs.Encode.ExprEnc

/-! Every expression that is good is represented by its node, when the nodes of its parts
represent them. -/

@[expose] public section

open Aeneas Aeneas.Std Lemma.Proofs

namespace Lemma.Link.Encode

open Lemma.Ir

/-! ## Lists of parts -/

theorem exprList_rep (nodes : List ir.program.Node) (f : Expr → Usize) {l : List Expr}
    (h : ∀ p ∈ l, ExprRep nodes (f p).val p) :
    List.Forall₂ (ExprRep nodes) (l.map fun x => (f x).val) l :=
  forall₂_enc (R := ExprRep nodes) (f := fun x => (f x).val) h

theorem exprList_fun (nodes : List ir.program.Node) (f : Expr → Usize) {l ys : List Expr}
    (h : ∀ p ∈ l, ∀ y, ExprRep nodes (f p).val y → y = p)
    (hr : List.Forall₂ (ExprRep nodes) (l.map fun x => (f x).val) ys) : ys = l := by
  induction l generalizing ys with
  | nil => cases hr; rfl
  | cons p l ih =>
    cases hr with
    | cons h1 h2 =>
      rw [h p (by simp) _ h1, ih (fun q hq => h q (by simp [hq])) h2]

theorem argsRep_enc (nodes : List ir.program.Node) (f : Expr → Usize) {args : List (ℕ × Expr)}
    (h : ∀ a ∈ args, a.1 < nameLimit ∧ ExprRep nodes (f a.2).val a.2) :
    ArgsRep nodes (args.map (mkArg f)) args := by
  induction args with
  | nil => exact .nil
  | cons a args ih =>
    exact .cons (uz_natRep (h a (by simp)).1) (h a (by simp)).2
      (ih fun b hb => h b (by simp [hb]))

theorem argsRep_fun (nodes : List ir.program.Node) (f : Expr → Usize) {args : List (ℕ × Expr)}
    {ars : List (ℕ × Expr)}
    (h : ∀ a ∈ args, a.1 < nameLimit ∧ ∀ y, ExprRep nodes (f a.2).val y → y = a.2)
    (hr : ArgsRep nodes (args.map (mkArg f)) ars) : ars = args := by
  induction args generalizing ars with
  | nil => cases hr; rfl
  | cons a args ih =>
    cases hr with
    | cons hl he hr' =>
      obtain ⟨h1, h2⟩ := h a (by simp)
      have e1 := hl.1.symm.trans (uz_val h1)
      rw [e1, h2 _ he, ih (fun b hb => h b (by simp [hb])) hr']

theorem factorsRep_enc (nodes : List ir.program.Node) (f : Expr → Usize)
    {fs : List (Expr × ℕ × ℕ × ℤ)}
    (h : ∀ x ∈ fs, ExprRep nodes (f x.1).val x.1 ∧ x.2.1 < nameLimit ∧ x.2.2.1 < nameLimit ∧
      Exponent x.2.2.2) : FactorsRep nodes (fs.map (mkFactor f)) fs := by
  induction fs with
  | nil => exact .nil
  | cons x fs ih =>
    obtain ⟨h1, h2, h3, h4⟩ := h x (by simp)
    exact .cons h1 (uz_natRep h2) (uz_natRep h3) (iz_intRep h4)
      (ih fun y hy => h y (by simp [hy]))

theorem factorsRep_fun (nodes : List ir.program.Node) (f : Expr → Usize)
    {fs ys : List (Expr × ℕ × ℕ × ℤ)}
    (h : ∀ x ∈ fs, (∀ y, ExprRep nodes (f x.1).val y → y = x.1) ∧ x.2.1 < nameLimit ∧
      x.2.2.1 < nameLimit ∧ Exponent x.2.2.2)
    (hr : FactorsRep nodes (fs.map (mkFactor f)) ys) : ys = fs := by
  induction fs generalizing ys with
  | nil => cases hr; rfl
  | cons x fs ih =>
    cases hr with
    | @cons _ _ e m u z rest he hm hu hz hr' =>
      obtain ⟨h1, h2, h3, h4⟩ := h x (by simp)
      have e1 : e = x.1 := h1 _ he
      have e2 : m = x.2.1 := hm.1.symm.trans (uz_val h2)
      have e3 : u = x.2.2.1 := hu.1.symm.trans (uz_val h3)
      have e4 : z = x.2.2.2 := by
        have hb1 : -2147483648 < x.2.2.2 := by simpa [Exponent, exponentLimit] using h4.1
        have hb2 : x.2.2.2 < 2147483648 := by simpa [Exponent, exponentLimit] using h4.2
        exact hz.1.symm.trans (iz_val ⟨by omega, by omega⟩)
      rw [ih (fun y hy => h y (by simp [hy])) hr']
      rcases x with ⟨a, b, c, d⟩
      simp only at e1 e2 e3 e4
      subst e1 e2 e3 e4
      rfl

theorem branchesRep_enc (nodes : List ir.program.Node) (f : Expr → Usize)
    {bs : List (Expr × Expr)}
    (h : ∀ b ∈ bs, ExprRep nodes (f b.1).val b.1 ∧ ExprRep nodes (f b.2).val b.2) :
    BranchesRep nodes (bs.map (mkBranch f)) bs := by
  induction bs with
  | nil => exact .nil
  | cons b bs ih =>
    exact .cons (h b (by simp)).1 (h b (by simp)).2 (ih fun y hy => h y (by simp [hy]))

theorem branchesRep_fun (nodes : List ir.program.Node) (f : Expr → Usize)
    {bs ys : List (Expr × Expr)}
    (h : ∀ b ∈ bs, (∀ y, ExprRep nodes (f b.1).val y → y = b.1) ∧
      ∀ y, ExprRep nodes (f b.2).val y → y = b.2)
    (hr : BranchesRep nodes (bs.map (mkBranch f)) ys) : ys = bs := by
  induction bs generalizing ys with
  | nil => cases hr; rfl
  | cons b bs ih =>
    cases hr with
    | @cons _ _ c v rest hc hv hr' =>
      obtain ⟨h1, h2⟩ := h b (by simp)
      rw [ih (fun y hy => h y (by simp [hy])) hr', h1 _ hc, h2 _ hv]

end Lemma.Link.Encode
