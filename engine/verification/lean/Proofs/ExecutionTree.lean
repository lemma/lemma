module
public import Specification.Ir.TreeStorage
public import Proofs.Plan.SearchPush
public import Proofs.ExecutionStrict
public import Proofs.Steps.CursorBase
public import Proofs.Machine.IdStacks

/-! Storage of the stack that checks the sizes of supplied values. A
repeated value visits the same IDs but reuses the slots from earlier
visits. The current top, including a refused push, determines the bound. -/
@[expose] public section

open Aeneas Aeneas.Std Result WP Lemma.Proofs Lemma.Link Lemma.Link.HeapSpec

namespace Lemma.Ir.Execution

open Lemma.eval PlanRoom

variable {M : Type} {host : storage.Storage M} {m : Machine} {live : M → List Event → Prop}
    {state : M} {prior : List Event} {limit : Nat}

theorem TreeWrites.layout {bits writes work} (cost : TreeWrites limit writes) (le : limit ≤ work)
    (room : work * 8 < 2 ^ (bits - 1)) : Addressable bits writes := by
  induction cost with
  | empty => simp [Addressable]
  | push stride few =>
    have fits := lt_of_le_of_lt (Nat.mul_le_mul (Nat.le_trans few le) stride) room
    unfold bufferEvents
    split <;> simp [Addressable,fits]
  | append _ _ x y => exact Addressable.append x y

theorem StrictHost.tree_push (b : StrictHost host m live)
    (width : m.bits = Usize.numBits) (here : live state prior) (paid : Passed m prior)
    {w t : stacks.IdStack} {id : Usize} (okTop : Lemma.Machine.IdStackOk w (heapRoom + 2))
    (few : w.top.val < limit) (ordinary : w.push id = ok t) :
    ∃ writes, TreeWrites limit writes ∧ ∃ next,
      (context.SearchBuffer.Blanket.push host state w id = ok (.Ok (),next,t) ∧
        live next (prior ++ writes) ∧ Passed m (prior ++ writes)) ∨
      ∃ reason, context.SearchBuffer.Blanket.push host state w id = ok (.Err reason,next,w) ∧
        GrowthStop m (prior ++ writes) reason := by
  obtain ⟨g,observed⟩ := b.idSlots w.items here
  have small : w.top.val < Usize.max := by
    have := okTop.1
    have := okTop.2
    have word : 2 ^ 32 - 1 ≤ Usize.max := by scalar_tac
    omega
  let schedule : SearchGrowth := ⟨g,g,g⟩
  have charge : TreeWrites limit (schedule.pushes b.word.val w.items.val.length w.top.val 1) := by
    unfold SearchGrowth.pushes
    rw [Growth.stack_push _ _ _ _ okTop.1]
    split
    · exact .empty
    · have eq : w.items.val.length = w.top.val := by have := okTop.1; omega
      rw [eq]
      exact .push b.collect.wordSize few
  obtain ⟨next,run⟩ := search_push (g := schedule) observed here paid width okTop.1 small ordinary
  refine ⟨_,charge,next,?_⟩
  rcases run with ⟨call,active,pass⟩ | ⟨reason,call,stop⟩
  · exact .inl ⟨by simp [context.SearchBuffer.Blanket.push,call,uncurry],active,pass⟩
  · exact .inr ⟨reason,by simp [context.SearchBuffer.Blanket.push,call,uncurry],stop⟩

end Lemma.Ir.Execution
