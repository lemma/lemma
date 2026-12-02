module
public import Specification.Link.Plan

/-! The annotations of the Rust (`plan::AnnRef`) as the annotations of the Lean: the accessors
`ann_rank`, `ann_layer`, `ann_length`, `ann_total`, `ann_parts_len` and `ann_part` of `plan/mod.rs`
stand for `Ann.rank`, `Ann.layer`, `Ann.length`, `Ann.total`, `Ann.parts.length` and
`Ann.parts[i]`. -/

@[expose] public section

open Aeneas Aeneas.Std Result ControlFlow WP

namespace Lemma.Link

open Lemma.Ir Lemma.Proofs

theorem forall₂_getElem {α β : Type _} {R : α → β → Prop} {l₁ : List α} {l₂ : List β}
    (h : List.Forall₂ R l₁ l₂) {i : Nat} (h₁ : i < l₁.length) (h₂ : i < l₂.length) :
    R l₁[i] l₂[i] := by
  have := (List.forall₂_iff_get.mp h).2 i h₁ h₂
  simpa using this

/-- The node of the table that an annotation of the Rust stands for. -/
theorem AnnTreeRep.node_of {nodes : List ir.annotations.AnnNode} {i : Nat} {a : Ann}
    (h : AnnTreeRep nodes i a) :
    ∃ n : ir.annotations.AnnNode, nodes[i]? = some n ∧ WordRep n.rank a.rank ∧ WordRep n.layer a.layer ∧
      WordRep n.length a.length ∧ WordRep n.total a.total ∧
      List.Forall₂ (AnnTreeRep nodes) (ids n.parts) a.parts := by
  cases h with
  | node hn hr hl hl2 ht hp => exact ⟨_, hn, hr, hl, hl2, ht, hp⟩

theorem AnnRefRep.rank {ra : ir.annotations.Annotations} {a : plan.AnnRef} {x : Ann}
    (h : AnnRefRep ra a x) : ∃ r, plan.ann_rank ra a = ok r ∧ r.val = x.rank := by
  cases a with
  | Default =>
    have : x = default := h
    subst this
    exact ⟨0#usize, by simp [plan.ann_rank], rfl⟩
  | Node i =>
    obtain ⟨n, hn, hr, -⟩ := AnnTreeRep.node_of h
    have hi : i.val < ra.nodes.val.length := by
      have := List.getElem?_eq_some_iff.mp hn
      exact this.1
    refine ⟨n.rank, ?_, hr.1⟩
    simp [plan.ann_rank, alloc.vec.Vec.index_slice_index, alloc.vec.Vec.index_usize, hn]

theorem AnnRefRep.layer {ra : ir.annotations.Annotations} {a : plan.AnnRef} {x : Ann}
    (h : AnnRefRep ra a x) : ∃ r, plan.ann_layer ra a = ok r ∧ r.val = x.layer := by
  cases a with
  | Default =>
    have : x = default := h
    subst this
    exact ⟨0#usize, by simp [plan.ann_layer], rfl⟩
  | Node i =>
    obtain ⟨n, hn, -, hr, -⟩ := AnnTreeRep.node_of h
    refine ⟨n.layer, ?_, hr.1⟩
    simp [plan.ann_layer, alloc.vec.Vec.index_slice_index, alloc.vec.Vec.index_usize, hn]

theorem AnnRefRep.length {ra : ir.annotations.Annotations} {a : plan.AnnRef} {x : Ann}
    (h : AnnRefRep ra a x) : ∃ r, plan.ann_length ra a = ok r ∧ r.val = x.length := by
  cases a with
  | Default =>
    have : x = default := h
    subst this
    exact ⟨0#usize, by simp [plan.ann_length], rfl⟩
  | Node i =>
    obtain ⟨n, hn, -, -, hr, -⟩ := AnnTreeRep.node_of h
    refine ⟨n.length, ?_, hr.1⟩
    simp [plan.ann_length, alloc.vec.Vec.index_slice_index, alloc.vec.Vec.index_usize, hn]

theorem AnnRefRep.total {ra : ir.annotations.Annotations} {a : plan.AnnRef} {x : Ann}
    (h : AnnRefRep ra a x) : ∃ r, plan.ann_total ra a = ok r ∧ r.val = x.total := by
  cases a with
  | Default =>
    have : x = default := h
    subst this
    exact ⟨0#usize, by simp [plan.ann_total], rfl⟩
  | Node i =>
    obtain ⟨n, hn, -, -, -, hr, -⟩ := AnnTreeRep.node_of h
    refine ⟨n.total, ?_, hr.1⟩
    simp [plan.ann_total, alloc.vec.Vec.index_slice_index, alloc.vec.Vec.index_usize, hn]

theorem AnnRefRep.parts_len {ra : ir.annotations.Annotations} {a : plan.AnnRef} {x : Ann}
    (h : AnnRefRep ra a x) : ∃ r, plan.ann_parts_len ra a = ok r ∧ r.val = x.parts.length := by
  cases a with
  | Default =>
    have : x = default := h
    subst this
    exact ⟨0#usize, by simp [plan.ann_parts_len], rfl⟩
  | Node i =>
    obtain ⟨n, hn, -, -, -, -, hp⟩ := AnnTreeRep.node_of h
    refine ⟨alloc.vec.Vec.len n.parts, ?_, ?_⟩
    · simp [plan.ann_parts_len, alloc.vec.Vec.index_slice_index, alloc.vec.Vec.index_usize, hn]
    · rw [alloc.vec.Vec.len_val]
      have := hp.length_eq
      simpa [ids] using this

/-- The part of an annotation: the annotations are well formed, the part is an earlier node. -/
theorem AnnRefRep.part {ra : ir.annotations.Annotations} {a : plan.AnnRef} {x : Ann}
    (hw : WfAnnotations ra) (h : AnnRefRep ra a x) (i : Usize) (hi : i.val < x.parts.length) :
    ∃ p, plan.ann_part ra a i = ok p ∧ AnnRefRep ra p x.parts[i.val] := by
  cases a with
  | Default =>
    have : x = default := h
    subst this
    exact absurd hi (by simp [default, Ann.parts])
  | Node k =>
    obtain ⟨n, hn, -, -, -, -, hp⟩ := AnnTreeRep.node_of h
    have hlen := hp.length_eq
    simp only [ids, List.length_map] at hlen
    have hi' : i.val < n.parts.val.length := by omega
    obtain ⟨hnodes, -⟩ := hw
    have hlt : (n.parts.val[i.val]).val < k.val := hnodes k.val n hn _ (by
      simp only [ids, List.mem_map]
      exact ⟨_, List.getElem_mem hi', rfl⟩)
    have hrep := forall₂_getElem hp (i := i.val) (by simp [ids, hi']) hi
    have hback : (n.parts.val[i.val]).val < k.val := hlt
    refine ⟨plan.AnnRef.Node n.parts.val[i.val], ?_, ?_⟩
    · simp [plan.ann_part, alloc.vec.Vec.index_slice_index, alloc.vec.Vec.index_usize, hn]
      rw [List.getElem?_eq_getElem hi']
      simp [massert, hback]
    · have e : (ids n.parts)[i.val]'(by simp [ids, hi']) = (n.parts.val[i.val]).val := by
        simp [ids]
      rw [e] at hrep
      exact hrep

end Lemma.Link
