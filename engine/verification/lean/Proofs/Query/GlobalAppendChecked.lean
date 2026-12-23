module

public import Proofs.Query.GlobalCopiesChecked
public import Proofs.Query.GlobalMarks
public import Proofs.Query.SizeWalkInputs

@[expose] public section

open Aeneas Aeneas.Std Result WP Lemma.Proofs Lemma.Link Lemma.Link.HeapSpec

namespace Lemma.Ir.Execution

open PlanRoom Lemma.eval eval.query.table eval.query.world QueryTable WorldEnsure Globals
open plan.occurrences.Direct.Insts WorldStorage

variable {M : Type} {host : storage.Storage M} {m : Machine} {live : M → List Event → Prop}
    {word entry place flag record slot stride pair way : Usize} {bound : Nat}
    {nodes : List ir.program.Node} {heap : eval.heap.Heap} {ps : List Place}

/-- A successful append preserves the reads attached to each child in order.
    Refusal of the copy or of its destination ends the same allocation history. -/
theorem WalkHost.append_children {state : M} {prior : List Event}
    (b : WalkHost host m live word entry place flag record slot stride pair way)
    (layout : WalkLayout m place flag record slot stride pair way bound)
    (here : live state prior) (paid : Passed m prior)
    (into : alloc.vec.Vec eval.query.world.Reached)
    {add : alloc.vec.Vec eval.query.world.Reached} {S : Place → Prop} {C : Instance → Place → Prop}
    (kids : Kids nodes heap ps S C add.val) (small : ps.length ≤ bound)
    (limit : ps.length ≤ heapRoom + 1) (space : into.val.length + add.val.length ≤ bound)
    (room : into.val.length + add.val.length + 1 ≤ Usize.max) :
    try_push_reached (table.IndexBuffer.Blanket host) (plan.typing.Slot.Blanket _ host)
      into (alloc.vec.Vec.deref add) state ⦃ r =>
        WorldEnded m live prior id (do
          let out ← directPush into (alloc.vec.Vec.deref add)
          ok (.Ok (),out)) r ∧
        (r.1 = .Ok () → ∃ ys, r.2.1.val = into.val ++ ys ∧
          List.Forall₂ (SameReached ps) ys add.val) ⦄ := by
  have reads : ∀ a ∈ (alloc.vec.Vec.deref add).val, ReadsOk ps a.reads := by
    rw [deref_val]
    intro a ha
    obtain ⟨_,_,-,-,h⟩ := kids.1 a ha
    exact ⟨_,h⟩
  have copied := push_reached_spec into (alloc.vec.Vec.deref add) reads limit (by rwa [deref_val])
  rw [deref_val] at copied
  obtain ⟨out,run,ordered⟩ := spec_imp_exists copied
  refine spec_mono (b.copy_children layout here paid (alloc.vec.Vec.deref add) into 0#usize
    (fun a ha => (reads a ha).places.length.trans small) (by simpa [deref_val] using space)) ?_
  rintro ⟨r,dst,last⟩ result
  change WorldEnded m live prior id (do
    let (res,v,_) ← try_push_reached directIds (Lemma_irPlanTypingSlot _) into (alloc.vec.Vec.deref add) ()
    ok (res,v)) (r,dst,last) at result
  simp only [Lemma.Size.direct_push_reached,run,bind_ok,uncurry] at result ⊢
  refine ⟨result,?_⟩
  intro success
  rcases result with ⟨xs,_,⟨_,_,eq⟩ | ⟨reason,fail,_⟩⟩
  · cases ok_injective eq
    exact ordered
  · rw [success] at fail
    contradiction

end Lemma.Ir.Execution
