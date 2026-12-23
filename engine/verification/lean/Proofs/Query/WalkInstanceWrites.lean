module
public import Proofs.Query.CollectionWrites
public import Proofs.Query.WalkMatches

@[expose] public section

open Aeneas Aeneas.Std Result WP Lemma.Proofs Lemma.Link Lemma.Link.HeapSpec

namespace Lemma.Ir.Execution

open PlanRoom Lemma.eval QueryTable WorldEnsure RecordJoin
open plan.occurrences.Direct.Insts

variable {M : Type} {host : storage.Storage M} {m : Machine} {live : M → List Event → Prop}
    {state : M} {prior : List Event} {word entry : Usize} {bound : Nat}

/-- The checked and direct scans agree on the physical ids, including their order.
    This uses uniqueness of instance ids in a well-formed heap. -/
theorem MergeHost.walk_instances (b : MergeHost host m live word entry)
    (width : m.bits = Usize.numBits) (here : live state prior) (paid : Passed m prior)
    {nodes : List ir.program.Node} {h : heap.Heap} (wf : WfHeap nodes h)
    {r : query.table.Rep} {a : ARep} (rep : RepRep nodes h r a)
    (few : h.cells.val.length ≤ bound) (cells : (bound + 1) * 96 < 2 ^ (m.bits - 1)) :
    query.world.try_insts_of (plan.typing.Slot.Blanket Usize host) h r state ⦃ z =>
      (∃ out, z.1 = .Ok out ∧ ScanActive m live prior z.2 ∧
        query.world.try_insts_of (Lemma_irPlanTypingSlot _) h r () = ok (.Ok out,()) ∧
        (∀ j ∈ out.val, ∃ p, eval.cells.instance_path h j = ok p) ∧ out.val.length ≤ bound) ∨
      ∃ reason, z.1 = .Err reason ∧ ScanDenied m prior z.2 reason ⦄ := by
  have space : a.parts.insts.length * word.val < 2 ^ (m.bits - 1) :=
    Nat.lt_of_le_of_lt (Nat.mul_le_mul ((QuerySearch.repRep_insts_le rep).trans
      (few.trans (Nat.le_succ bound))) (b.wordSize.trans (by decide))) cells
  refine spec_mono (SlotsAt.checked_instances b.ids width here paid rep space) ?_
  rintro ⟨res,next⟩ (⟨out,rfl,active,ordered,len⟩ | stop)
  · obtain ⟨⟨r',⟨⟩⟩,call,⟨js,rfl,-,direct,-⟩ | ⟨reason,-,bad⟩⟩ := spec_imp_exists
      (insts_checked (Lemma_irPlanTypingSlot _) rep _ _ () trivial (QueryLists.direct_store _))
    case inr => contradiction
    have eq : js = out := alloc.vec.Vec.ext _ _ (Lemma.Machine.forall₂_fun
      (R := fun J (j : Usize) => InstanceRep nodes h j.val J)
      (fun J i k hi hk => UScalar.eq_of_val_eq (wf.2.2.2.2.2.1 _ _ _ hi hk))
      direct.flip ordered.flip)
    subst js
    refine .inl ⟨out,rfl,active,call,?_,len.trans few⟩
    intro j hj
    obtain ⟨J,-,repJ⟩ := QuerySearch.forall₂_mem_left ordered hj
    obtain ⟨p,read,-⟩ := spec_imp_exists (gv_instance_path repJ)
    exact ⟨p,read⟩
  · exact .inr stop

end Lemma.Ir.Execution
