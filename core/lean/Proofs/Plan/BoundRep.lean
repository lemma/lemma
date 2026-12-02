module
public import Specification.Link.Plan
public import Proofs.Plan.BoundOcc

/-! What the loops of `plan::bound` and `plan::lengths` need of the representation of a program:
the node at an id, the expression that an id applies, and the rows of the tables of a definition. -/

@[expose] public section

open Aeneas Aeneas.Std Result ControlFlow WP Lemma.Ir

namespace Lemma.Link

theorem vec_at {T : Type} {v : alloc.vec.Vec T} (i : Usize) {x : T} (h : v.val[i.val]? = some x) :
    alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice T) v i = ok x := by
  rw [alloc.vec.Vec.index_slice_index]
  simp [alloc.vec.Vec.index_usize, h]

theorem node_at {nodes : alloc.vec.Vec ir.program.Node} (i : Usize) {n : ir.program.Node}
    (h : nodes.val[i.val]? = some n) :
    alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice ir.program.Node) nodes i = ok n :=
  vec_at i h

/-- What `applied` gives of an expression: the definition applied, if it is an application. -/
def AppliedOf (e : Expr) (r : Option Usize) : Prop :=
  (∃ f nn a u, e = .apply f nn a ∧ r = some u ∧ NatRep u f) ∨
    (r = none ∧ ∀ f nn a, e ≠ .apply f nn a)

theorem applied_spec (rp : ir.program.Program) (expr : Usize) (e : Expr)
    (h : ExprRep rp.exprs.nodes.val expr.val e) :
    plan.lengths.applied rp expr ⦃ r => AppliedOf e r ⦄ := by
  unfold plan.lengths.applied
  cases h <;> (rw [node_at expr (by assumption)]; simp [spec_ok, AppliedOf])
  assumption

theorem row_count_spec (rp : ir.program.Program) (d : Usize) (D : ir.program.Definition)
    (hD : rp.definitions.val[d.val]? = some D)
    (hov : (D.tables.val.map fun t => t.rows.val.length).sum ≤ Usize.max) :
    plan.bound.row_count rp d ⦃ r => r.val = (D.tables.val.map fun t => t.rows.val.length).sum ⦄ := by
  unfold plan.bound.row_count plan.bound.row_count_loop plan.bound.row_count_loop.body
  generalize hL : (D.tables.val.map fun t => t.rows.val.length) = L at hov ⊢
  have hlen : L.length = D.tables.val.length := by rw [← hL]; simp
  apply loop.spec_decr_nat (measure := fun (q : Usize × Usize) => L.length - q.2.val)
    (inv := fun q => q.2.val ≤ L.length ∧ q.1.val = (L.take q.2.val).sum)
  · rintro ⟨n, t⟩ ⟨ht, hn⟩
    simp only at ht hn ⊢
    rw [vec_at d hD]
    simp only [bind_ok]
    split
    · rename_i hlt
      have hlt' : t.val < D.tables.val.length := by scalar_tac
      have hT : D.tables.val[t.val]? = some D.tables.val[t.val] := by simp
      rw [vec_at t hT]
      simp only [bind_ok]
      have hLt : t.val < L.length := by omega
      have hel : L[t.val] = D.tables.val[t.val].rows.val.length := by simp [← hL]
      have hsplit := List.sum_take_succ L t.val hLt
      have hle : (L.take (t.val + 1)).sum ≤ L.sum := by
        have := List.sum_take_add_sum_drop L (t.val + 1)
        omega
      have h1 : n.val + D.tables.val[t.val].rows.val.length ≤ L.sum := by
        rw [hn, ← hel]; omega
      step as ⟨n1, hn1⟩
      step as ⟨t1, ht1⟩
      refine ⟨by omega, ?_, by omega⟩
      rw [ht1, hsplit, hn1, hn, hel]
      simp
    · rename_i hlt
      simp only [spec_ok]
      have : t.val = L.length := by simp at hlt; omega
      rw [hn, this, List.take_length]
  · refine ⟨by simp, by simp⟩

end Lemma.Link

namespace Lemma.Link

theorem cast_usize_u128 (x : Usize) : (UScalar.cast .U128 x).val = x.val := by
  apply UScalar.cast_val_mod_pow_of_inBounds_eq
  have h1 := x.hBounds
  have h2 : UScalarTy.Usize.numBits ≤ 64 := by
    cases System.Platform.numBits_eq <;> simp [UScalarTy.numBits, *]
  have h3 : 2 ^ UScalarTy.Usize.numBits ≤ 2 ^ 64 := Nat.pow_le_pow_right (by omega) h2
  have h4 : 2 ^ 64 < 2 ^ UScalarTy.U128.numBits := by simp [UScalarTy.numBits]
  omega

theorem forall₂_getElem? {α β : Type} {R : α → β → Prop} {l : List α} {m : List β}
    (h : List.Forall₂ R l m) {i : Nat} {a : α} (hi : l[i]? = some a) :
    ∃ b, m[i]? = some b ∧ R a b := by
  induction h generalizing i with
  | nil => simp at hi
  | cons hr _ ih =>
    cases i with
    | zero => simp at hi; subst hi; exact ⟨_, rfl, hr⟩
    | succ i => simpa using ih (by simpa using hi)

theorem forall₂_getElem?' {α β : Type} {R : α → β → Prop} {l : List α} {m : List β}
    (h : List.Forall₂ R l m) {i : Nat} {b : β} (hi : m[i]? = some b) :
    ∃ a, l[i]? = some a ∧ R a b := by
  induction h generalizing i with
  | nil => simp at hi
  | cons hr _ ih =>
    cases i with
    | zero => simp at hi; subst hi; exact ⟨_, rfl, hr⟩
    | succ i => simpa using ih (by simpa using hi)

end Lemma.Link
