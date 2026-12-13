module
public import Proofs.Query.RustCanonPath
public import Proofs.Machine.BytesCapacity

/-! Storage of the forward and backward paths and the normalized copy. -/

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

def Normalized (h : eval.heap.Heap) (root one : Usize) (h1 : eval.heap.Heap) : Prop :=
  eval.query.canon.zero_to_one h root = ok (one,h1) ∧
  ∃ raw out, SegmentSpace h root raw ∧ eval.query.canon.zero_to_one_loop raw 0#usize = ok out ∧
    out.val.length = raw.val.length ∧ GraphRoom out.val.length 16 ∧
    eval.query.canon.path_of h out.deref = ok (one,h1)

theorem normalized {nodes h k one h1} {root : Usize} (wf : WfHeap nodes h) (hp : PathRep h root.val k)
    (bound : h.cells.val.length ≤ 2^55)
    (call : eval.query.canon.zero_to_one h root = ok (one,h1)) : Normalized h root one h1 := by
  obtain ⟨v,read,space,rep⟩ := spec_imp_exists (segmentSpace wf hp bound)
  obtain ⟨out,run,after⟩ := spec_imp_exists (QueryCanon.zero_to_one_segments v k rep)
  have length : out.val.length = v.val.length := by simpa [rep.length_eq] using after.length_eq
  refine ⟨call,v,out,space,run,length,length.symm ▸ space.2.choose_spec.2.2.2,?_⟩
  unfold eval.query.canon.zero_to_one at call
  rw [read,bind_ok,run,bind_ok] at call
  exact call

end Lemma.Link.QueryWorld
