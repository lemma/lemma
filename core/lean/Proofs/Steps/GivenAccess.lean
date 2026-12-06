module
public import Proofs.Steps.GivenOps
public import Proofs.Steps.GivenWalk
public import Proofs.Heap.Mono

/-! Package S2: the accessors of the cells of the heap against the representations. -/

@[expose] public section

open Aeneas Aeneas.Std Result ControlFlow WP Lemma.Proofs

namespace Lemma.Link

open Lemma.Ir

theorem gv_frame_instance {nodes : List ir.program.Node} {heap : eval.heap.Heap} {f : Usize}
    {Φ : Frame} (h : FrameRep nodes heap f.val Φ) :
    eval.cells.frame_instance heap f ⦃ i => InstanceRep nodes heap i.val Φ.instance ⦄ := by
  cases h with
  | root hc hj ho =>
    rw [given_frame_root_instance heap f _ _ hc]
    simpa [spec_ok, Frame.instance] using hj
  | cons hc hj ho ht hn he hp =>
    rw [given_frame_instance heap f _ _ _ _ hc]
    simpa [spec_ok, Frame.instance] using hj

theorem gv_instance_definition {nodes : List ir.program.Node} {heap : eval.heap.Heap} {i : Usize}
    {I : Instance} (h : InstanceRep nodes heap i.val I) :
    eval.cells.instance_definition heap i ⦃ d => NatRep d I.definition ⦄ := by
  cases h with
  | mk hc hd hp hs ha =>
    rw [given_instance_definition heap i _ _ _ hc]
    simpa [spec_ok, Instance.definition] using hd

theorem gv_instance_path {nodes : List ir.program.Node} {heap : eval.heap.Heap} {i : Usize}
    {I : Instance} (h : InstanceRep nodes heap i.val I) :
    eval.cells.instance_path heap i ⦃ p => PathRep heap p.val I.path ⦄ := by
  cases h with
  | mk hc hd hp hs ha =>
    rw [given_instance_path heap i _ _ _ hc]
    simpa [spec_ok, Instance.path] using hp

theorem gv_instance_of_value {nodes : List ir.program.Node} {heap : eval.heap.Heap} {v : Usize}
    {I : Instance} (h : ValueRep nodes heap v.val (.inst I)) :
    eval.cells.instance_of_value heap v ⦃ r =>
      ∃ j, r = some j ∧ InstanceRep nodes heap j.val I ⦄ := by
  cases h with
  | inst hc hj =>
    rw [given_instance_of_value heap v _ hc]
    simp only [spec_ok]
    exact ⟨_, rfl, hj⟩

theorem gv_memoRep_ext {nodes : List ir.program.Node} {heap heap' : eval.heap.Heap}
    {memo : eval.outcome.Memo} {es : List Entry} (hext : HeapExtends heap heap')
    (h : MemoEntriesRep nodes heap memo es) : MemoEntriesRep nodes heap' memo es :=
  HeapSpec.heapExtends_memoEntries hext h

theorem gv_valueRep_ext {nodes : List ir.program.Node} {heap heap' : eval.heap.Heap}
    {i : Nat} {v : Value} (hext : HeapExtends heap heap') (h : ValueRep nodes heap i v) :
    ValueRep nodes heap' i v := HeapSpec.heapExtends_value hext h

theorem gv_instanceRep_ext {nodes : List ir.program.Node} {heap heap' : eval.heap.Heap}
    {i : Nat} {v : Instance} (hext : HeapExtends heap heap') (h : InstanceRep nodes heap i v) :
    InstanceRep nodes heap' i v := HeapSpec.heapExtends_instance hext h

theorem gv_pathRep_ext {heap heap' : eval.heap.Heap} {i : Nat} {k : Key}
    (hext : HeapExtends heap heap') (h : PathRep heap i k) : PathRep heap' i k :=
  HeapSpec.heapExtends_path hext h

theorem gv_placesRep_ext {nodes : List ir.program.Node} {heap heap' : eval.heap.Heap}
    {a : List eval.outcome.Place} {b : List Place} (hext : HeapExtends heap heap')
    (h : List.Forall₂ (PlaceRep nodes heap) a b) : List.Forall₂ (PlaceRep nodes heap') a b :=
  h.imp fun _ _ h => HeapSpec.heapExtends_place hext h

theorem gv_placeRep_ext {nodes : List ir.program.Node} {heap heap' : eval.heap.Heap}
    {a : eval.outcome.Place} {b : Place} (hext : HeapExtends heap heap')
    (h : PlaceRep nodes heap a b) : PlaceRep nodes heap' a b :=
  HeapSpec.heapExtends_place hext h

theorem gv_outcomeRep_ext {nodes : List ir.program.Node} {heap heap' : eval.heap.Heap}
    {o : eval.outcome.Outcome} {p : Outcome} (hext : HeapExtends heap heap')
    (h : OutcomeRep nodes heap o p) : OutcomeRep nodes heap' o p :=
  HeapSpec.heapExtends_outcome hext h

end Lemma.Link
