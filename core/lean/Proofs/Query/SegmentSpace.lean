module
public import Proofs.Query.RustCanonPath
public import Proofs.Machine.BytesCapacity

/-! Storage of the forward and backward paths. -/

@[expose] public section

open Aeneas Aeneas.Std Result WP Lemma.Proofs Lemma.Link Lemma.Link.HeapSpec Lemma.Ir Lemma.Machine

namespace Lemma.Link.QueryWorld

def SegmentSpace (h : eval.heap.Heap) (path : Usize) (out : alloc.vec.Vec eval.heap.Seg) : Prop :=
  eval.cells.path_segments h path = ok out ∧
  ∃ back, eval.cells.path_segments_loop0 h (alloc.vec.Vec.new _) path = ok back ∧
    eval.cells.path_segments_loop1 back (alloc.vec.Vec.new _) back.len = ok out ∧
    GraphRoom back.val.length 16 ∧ GraphRoom out.val.length 16

theorem segmentSpaceBound {nodes h k} {path : Usize} (wf : WfHeap nodes h) (hp : PathRep h path.val k)
    (bound : h.cells.val.length ≤ 2^55 ∨ k.length ≤ 2^32) :
    eval.cells.path_segments h path ⦃ v => SegmentSpace h path v ∧ List.Forall₂ SegRep v.val k ⦄ := by
  obtain ⟨v,call,rep,len⟩ := spec_imp_exists (Encode.path_segments_spec h wf path k hp)
  obtain ⟨back,first,rev,count⟩ := spec_imp_exists (Encode.path_loop0_spec h wf path k hp)
  rw [call,spec_ok]
  refine ⟨⟨call,back,first,?_,graphRoom ?_ (by decide),graphRoom ?_ (by decide)⟩,rep⟩
  · unfold eval.cells.path_segments at call
    rw [first,bind_ok] at call
    exact call
  all_goals
    have := hp.lt
    have outLen := rep.length_eq
    have backLen := rev.length_eq
    rw [List.length_reverse] at backLen
    unfold VecFits isizeMax
    omega

theorem segmentSpace {nodes h k} {path : Usize} (wf : WfHeap nodes h) (hp : PathRep h path.val k)
    (bound : h.cells.val.length ≤ 2^55) :
    eval.cells.path_segments h path ⦃ v => SegmentSpace h path v ∧ List.Forall₂ SegRep v.val k ⦄ :=
  segmentSpaceBound wf hp (.inl bound)

end Lemma.Link.QueryWorld
