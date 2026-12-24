module
public import Proofs.Query.DecisionWrites
public import Proofs.Query.WorldPayment

@[expose] public section

open Aeneas Aeneas.Std Result WP Lemma.Proofs Lemma.Link

namespace Lemma.Ir.Execution

open PlanRoom Lemma.eval

variable {M : Type} {host : storage.Storage M} {m : Machine} {live : M → List Event → Prop}
    {state : M} {prior writes : List Event} {word entry : Usize} {bound : Nat}

/-- A fresh place or way is queued after its index write. If the stack
    refuses growth, the earlier index requests still belong to this call. -/
theorem MergeHost.queue_after (b : MergeHost host m live word entry)
    (width : m.bits = Usize.numBits) (history : MergeWrites bound writes)
    (here : live state (prior ++ writes)) (paid : Passed m (prior ++ writes))
    (v : alloc.vec.Vec Usize) (k : Usize) (few : v.val.length < bound)
    (room : bound ≤ Usize.max) :
    ∃ events, MergeWrites bound events ∧ ∃ next,
      (∃ dst, plan.typing.Slot.Blanket.store host state v k = ok (.Ok (),next,dst) ∧
        v.push k = ok dst ∧ live next (prior ++ events) ∧ Passed m (prior ++ events)) ∨
      ∃ reason, plan.typing.Slot.Blanket.store host state v k = ok (.Err reason,next,v) ∧
        GrowthStop m (prior ++ events) reason := by
  obtain ⟨g,next,res⟩ := SlotsAt.write b.ids width here paid (v := v) k (few.trans_le room)
  refine ⟨_,.append history (.push (g := g) b.wordSize few),next,?_⟩
  rw [← List.append_assoc]
  exact res

end Lemma.Ir.Execution
