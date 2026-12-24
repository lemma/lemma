module
public import Proofs.Steps.Replay
public import Proofs.Query.InspectionEdges

@[expose] public section

open Aeneas Aeneas.Std Result WP Lemma.Proofs Lemma.Ir

namespace Lemma.Link.InspectionMarks

variable {nodes : List ir.program.Node} {heap : eval.heap.Heap}
    {M : Type} (host : eval.storage.Storage M) (state : M)
    {i id l : Usize} {I : Instance} {label : Nat}

/-- The member has already been evaluated. Reconstructing its root frame
hits the original cell, without adding an allocation to the host history. -/
theorem frame_hit (wf : WfHeap nodes heap)
    (inst : InstanceRep nodes heap i.val I) (labelRep : NatRep l label)
    (stored : FrameRep nodes heap id.val (I.frame label)) :
    eval.cells.make_frame heap i (some l) = ok (id,heap) ∧
    heap.try_frame host i (some l) state = ok (.Ok id,heap,state) := by
  cases stored with
  | @root _ j owner _ _ cell same ownerRep =>
    have sameId := UScalar.eq_of_val_eq (wf.2.2.2.2.2.1 _ _ _ same inst)
    subst j
    cases owner with
    | none => exact False.elim ownerRep
    | some u =>
      have sameName := UScalar.eq_of_val_eq ((show NatRep u label from ownerRep).1.trans labelRep.1.symm)
      subst u
      have found := Replay.find_existing (d := .FrameRoot i (some l)) wf cell rfl
      simp only [eval.cells.make_frame,eval.heap.Heap.intern,eval.heap.Heap.try_frame,
        eval.heap.Heap.try_bare,found,bind_ok,and_self]

end Lemma.Link.InspectionMarks
