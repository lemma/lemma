module
public import Proofs.Query.RustCanonPath
public import Proofs.Encode.IntakeKey
public import Proofs.Heap.Nodes
public import Proofs.Steps.ListsHeapFun

/-! Exact allocation by the hash-consed raw edge label. -/

@[expose] public section

open Classical
open Aeneas Aeneas.Std Result WP Lemma.Proofs Lemma.Link.HeapSpec

namespace Lemma.Link.QueryClose

open Lemma.Ir Lemma.Link.QueryCanon

variable {nodes : List ir.program.Node}

/-- **Every prefix of a path the heap holds is held.** -/
theorem pathRep_prefix_held {heap : eval.heap.Heap} {i : Nat} {k : Key} (hp : PathRep heap i k)
    {k' : Key} (hk : k' <+: k) : ∃ j, PathRep heap j k' := by
  obtain ⟨t, rfl⟩ := hk
  obtain ⟨q, hq⟩ := Encode.pathRep_prefixes hp k'.length (by simp)
  exact ⟨q, by simpa using hq⟩

/-- A path represented by an old cell uses only old predecessors. -/
theorem route_path_old {h h' : eval.heap.Heap} (he : HeapExtends h h')
    (hw : WfHeap nodes h') {i : Nat} {k : Key} (hp : PathRep h' i k)
    (hi : i < h.cells.val.length) : PathRep h i k := by
  induction hp with
  | nil hx => exact .nil (HeapSpec.getElem?_of_prefix he.1 hx hi)
  | @push _ p _ _ _ hx _ seg ih =>
    have hlt := hw.2.1 _ _ hx p.val (by simp [cellParts])
    exact .push (HeapSpec.getElem?_of_prefix he.1 hx hi) (ih (Nat.lt_trans hlt hi)) seg

/-- Interning an edge label adds exactly one cell for each previously absent prefix. -/
theorem route_path_allocation {h : eval.heap.Heap} (hw : WfHeap nodes h)
    (segs : Slice eval.heap.Seg) (k : Key) (hs : List.Forall₂ SegRep segs.val k)
    (hroom : h.cells.val.length + segs.val.length < Usize.max) :
    eval.query.canon.path_of h segs ⦃ r => PathRep r.2 r.1.val k ∧
      r.2.cells.val.length = h.cells.val.length +
        (k.inits.toFinset.filter fun x => ¬ ∃ i, PathRep h i x).card ⦄ := by
  refine spec_mono (path_of_new_spec h hw segs k hs hroom) ?_
  rintro ⟨p, h'⟩ ⟨he, hw', hkey, -, -, hn⟩
  let missing := k.inits.toFinset.filter fun x => ¬ ∃ i, PathRep h i x
  let indices := List.range' h.cells.val.length (h'.cells.val.length - h.cells.val.length)
  have size : h.cells.val.length ≤ h'.cells.val.length := he.1.length_le
  have bounds (j : Nat) : j ∈ indices.toFinset ↔ h.cells.val.length ≤ j ∧ j < h'.cells.val.length := by
    simp only [indices, List.mem_toFinset, List.mem_range'_1]
    omega
  have represented (x : Key) (hx : x ∈ missing) : ∃ j, PathRep h' j x :=
    pathRep_prefix_held hkey ((List.mem_inits _ _).mp (List.mem_toFinset.mp (Finset.mem_filter.mp hx).1))
  have card : missing.card = indices.toFinset.card := by
    apply Finset.card_bij (fun x hx => (represented x hx).choose)
    · intro x hx
      have hp := (represented x hx).choose_spec
      apply (bounds _).mpr
      exact ⟨Nat.le_of_not_gt (fun hl => (Finset.mem_filter.mp hx).2
        ⟨_, route_path_old he hw' hp hl⟩), hp.lt⟩
    · intro x hx y hy eq
      have hp := (represented x hx).choose_spec
      rw [eq] at hp
      exact Lists.pathFun hp _ (represented y hy).choose_spec
    · intro j hj
      obtain ⟨lo, hi⟩ := (bounds j).mp hj
      obtain ⟨x, hx, hp⟩ := hn j _ lo (List.getElem?_eq_getElem hi)
      have hm : x ∈ missing := Finset.mem_filter.mpr
        ⟨List.mem_toFinset.mpr ((List.mem_inits _ _).mpr hx), by
          rintro ⟨i, hold⟩
          have eq := hw'.2.2.1 i j _ (heapExtends_path he hold) hp
          have lt := hold.lt
          omega⟩
      exact ⟨x, hm, hw'.2.2.1 _ j _ (represented x hm).choose_spec hp⟩
  rw [List.toFinset_card_of_nodup (List.nodup_range' ..)] at card
  simp only [List.length_range'] at card
  exact ⟨hkey, by change h'.cells.val.length = h.cells.val.length + missing.card; omega⟩

end Lemma.Link.QueryClose
