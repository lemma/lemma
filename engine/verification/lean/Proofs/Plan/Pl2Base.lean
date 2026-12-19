module
public import Specification.Link.Plan
public import Proofs.Math.Basic

/-! Facts about indexing and sums that the proofs of the planner use. -/

@[expose] public section

open Aeneas Aeneas.Std Result ControlFlow WP Lemma.Ir

namespace Lemma.Link

theorem slice_at {T : Type} {s : Slice T} (i : Usize) {x : T} (h : s.val[i.val]? = some x) :
    Slice.index_usize s i = ok x := by
  simp [Slice.index_usize, h]

theorem vec_idx {T : Type} {v : alloc.vec.Vec T} (i : Usize) {x : T} (h : v.val[i.val]? = some x) :
    alloc.vec.Vec.index_usize v i = ok x := by
  simp [alloc.vec.Vec.index_usize, h]

theorem vec_at {T : Type} {v : alloc.vec.Vec T} (i : Usize) {x : T} (h : v.val[i.val]? = some x) :
    alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice T) v i = ok x := by
  rw [alloc.vec.Vec.index_slice_index]
  simp [alloc.vec.Vec.index_usize, h]

theorem node_at {nodes : alloc.vec.Vec ir.program.Node} (i : Usize) {n : ir.program.Node}
    (h : nodes.val[i.val]? = some n) :
    alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice ir.program.Node) nodes i = ok n :=
  vec_at i h

theorem vec_idx_mut {T : Type} {v : alloc.vec.Vec T} (i : Usize) {x : T}
    (h : v.val[i.val]? = some x) :
    alloc.vec.Vec.index_mut_usize v i = ok (x, v.set i) := by
  simp [alloc.vec.Vec.index_mut_usize, vec_idx i h]

theorem vec_len_lt {T : Type} (v : alloc.vec.Vec T) (j : Usize) :
    (j < alloc.vec.Vec.len v) ↔ j.val < v.val.length := by
  have := alloc.vec.Vec.len_val v
  constructor <;> intro h <;> scalar_tac

theorem slice_len_lt {T : Type} (v : Slice T) (j : Usize) :
    (j < Slice.len v) ↔ j.val < v.val.length := by
  have : (Slice.len v).val = v.val.length := rfl
  constructor <;> intro h <;> scalar_tac

theorem take_succ_sum {α : Type} (g : α → Nat) (ls : List α) (j : Nat) (x : α)
    (h : ls[j]? = some x) :
    ((ls.take (j + 1)).map g).sum = ((ls.take j).map g).sum + g x := by
  rw [List.take_add_one, h]
  simp

theorem take_succ_filter {α : Type} (p : α → Bool) (ls : List α) (j : Nat) (x : α)
    (h : ls[j]? = some x) :
    ((ls.take (j + 1)).filter p).length = ((ls.take j).filter p).length + if p x then 1 else 0 := by
  rw [List.take_add_one, h]
  simp [List.filter_append]
  by_cases hp : p x = true <;> simp [hp]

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

theorem pl2_usize_max_64 (hp : Lemma.Ir.Platform64) : Usize.max = 2 ^ 64 - 1 := by
  have h : System.Platform.numBits = 64 := hp
  have h2 : UScalarTy.Usize.numBits = 64 := h
  simp [Usize.max, Usize.numBits, h2]

theorem zipIdx_map_range {α β : Type} (defs : List α) (G : α → Nat → β) (z : β) :
    (defs.zipIdx).map (fun p => G p.1 p.2) =
      (List.range defs.length).map (fun q => (defs[q]?).elim z (fun D => G D q)) := by
  apply List.ext_getElem?
  intro i
  by_cases h : i < defs.length <;> simp [h]

end Lemma.Link
