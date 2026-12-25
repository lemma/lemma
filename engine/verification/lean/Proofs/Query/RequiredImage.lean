module
public import Proofs.Query.RustRequiredSet
public import Proofs.QueryRequired

@[expose] public section

open Aeneas Aeneas.Std Result WP Lemma.Proofs Lemma.Link.HeapSpec

namespace Lemma.Link.RequiredLoop

open Lemma.Ir Lemma.Ir.RequiredRule Lemma.Link.QueryRequired
open eval.query.machine

/-- Finite key sets may be erased while deciding viability. The universal
    set must remain distinct even when the finite set is empty. -/
noncomputable def storedKeys (collect : Bool) (S : Set Key) : Set Key := by
  classical
  exact if collect then S else if S = Set.univ then Set.univ else ∅

structure Tracks (collect : Bool) (heap : eval.heap.Heap) (ks : KeySet) (S : Set Key) : Prop where
  shape : S = Set.univ ∨ S.Finite
  keys : KSet heap ks (storedKeys collect S)

variable {collect : Bool} {heap heap' : eval.heap.Heap} {a b : KeySet} {S T : Set Key}

theorem Tracks.full (h : Tracks true heap a S) : KSet heap a S := by
  simpa [storedKeys] using h.keys

theorem Tracks.all : Tracks collect heap .All Set.univ :=
  ⟨.inl rfl,by simp [KSet,storedKeys]⟩

theorem Tracks.mono (ext : HeapExtends heap heap') (h : Tracks collect heap a S) :
    Tracks collect heap' a S := ⟨h.shape,kSet_mono ext h.keys⟩

theorem tracked_none (collect : Bool) (heap : eval.heap.Heap) :
    directKeyNone ⦃ r => Tracks collect heap r ∅ ⦄ := by
  refine spec_mono (ks_none_spec heap) fun r hr => ⟨.inr Set.finite_empty,?_⟩
  simpa [storedKeys,finite_ne (Set.finite_empty (α := Key))] using hr

theorem tracked_copy (h : Tracks collect heap a S) (room : heap.cells.val.length + 2 ≤ Usize.max) :
    directKeyCopy a ⦃ r => Tracks collect heap r S ⦄ :=
  spec_mono (ks_copy_spec h.keys room) fun _ result => ⟨h.shape,result⟩

theorem tracked_union (ha : Tracks collect heap a S) (hb : Tracks collect heap b T)
    (room : 2 * heap.cells.val.length + 2 ≤ Usize.max) :
    directKeyUnion a b ⦃ r => Tracks collect heap r (S ∪ T) ⦄ := by
  refine spec_mono (ks_union_spec ha.keys hb.keys room) fun r hr => ?_
  rcases ha.shape with rfl | sa
  · exact ⟨.inl (by simp),by simpa [storedKeys] using hr⟩
  rcases hb.shape with rfl | sb
  · exact ⟨.inl (by simp),by simpa [storedKeys] using hr⟩
  refine ⟨.inr (sa.union sb),?_⟩
  cases collect <;> simpa [storedKeys,finite_ne sa,finite_ne sb,finite_ne (sa.union sb)] using hr

theorem tracked_inter {nodes : List ir.program.Node} (wf : WfHeap nodes heap)
    (ha : Tracks collect heap a S) (hb : Tracks collect heap b T)
    (room : heap.cells.val.length + 2 ≤ Usize.max) :
    directKeyInter a b ⦃ r => Tracks collect heap r (S ∩ T) ⦄ := by
  refine spec_mono (ks_inter_spec wf ha.keys hb.keys room) fun r hr => ?_
  rcases ha.shape with rfl | sa
  · exact ⟨by simpa using hb.shape,by simpa [storedKeys] using hr⟩
  rcases hb.shape with rfl | sb
  · exact ⟨by simpa using ha.shape,by simpa [storedKeys] using hr⟩
  have si : (S ∩ T).Finite := sa.subset Set.inter_subset_left
  refine ⟨.inr si,?_⟩
  cases collect <;> simpa [storedKeys,finite_ne sa,finite_ne sb,finite_ne si] using hr

/-- A direct call whose value satisfies the representation proof has no
    storage error. This gives both the tag and the value to its caller. -/
theorem direct_key_result {call : Result (core.result.Result KeySet eval.storage.Stop × Unit)}
    {P : KeySet → Prop} (direct : (do let (r,_) ← call; plan.types.copied r) ⦃ r => P r ⦄) :
    call ⦃ r => ∃ a, r.1 = .Ok a ∧ P a ⦄ := by
  obtain ⟨a,ok,h⟩ := spec_imp_exists direct
  rw [QueryTable.direct_copy_result ok,spec_ok]
  exact ⟨a,rfl,h⟩

theorem try_none_spec (collect : Bool) (heap : eval.heap.Heap) :
    KeySet.try_none QueryTable.directIds () ⦃ r => ∃ a, r.1 = .Ok a ∧ Tracks collect heap a ∅ ⦄ :=
  direct_key_result (tracked_none collect heap)

theorem try_union_spec (ha : Tracks collect heap a S) (hb : Tracks collect heap b T)
    (room : 2 * heap.cells.val.length + 2 ≤ Usize.max) :
    KeySet.try_union QueryTable.directIds a b () ⦃ r =>
      ∃ out, r.1 = .Ok out ∧ Tracks collect heap out (S ∪ T) ⦄ :=
  direct_key_result (tracked_union ha hb room)

theorem try_inter_spec {nodes : List ir.program.Node} (wf : WfHeap nodes heap)
    (ha : Tracks collect heap a S) (hb : Tracks collect heap b T)
    (room : heap.cells.val.length + 2 ≤ Usize.max) :
    KeySet.try_inter QueryTable.directIds a b () ⦃ r =>
      ∃ out, r.1 = .Ok out ∧ Tracks collect heap out (S ∩ T) ⦄ :=
  direct_key_result (tracked_inter wf ha hb room)

end Lemma.Link.RequiredLoop
