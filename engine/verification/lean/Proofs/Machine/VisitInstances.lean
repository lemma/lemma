module
public import Proofs.Machine.VisitModel
public import Proofs.ExecutionVisit

@[expose] public section

open Aeneas Aeneas.Std Result WP Lemma.Proofs

namespace Lemma.Machine

open Lemma.eval Lemma.Ir.Execution Lemma.Link Lemma.Ir

variable {T M : Type} {es : List Entry} {W : Nat}

theorem keep_direct :
    Keeps boundedWork (stacks.PlaceStack.Insts.Lemma_irPlanTypingSlot T) es.length (Stopped W) := by
  intro s row value active lt room
  obtain ⟨out,call,eq⟩ := spec_imp_exists (alloc.vec.Vec.push_spec row value room)
  simp [stacks.PlaceStack.Insts.Lemma_irPlanTypingSlot.store,
    plan.occurrences.Direct.Insts.Lemma_irPlanTypingSlot.store, call, eq, boundedWork]

def directVisit (size : es.length ≤ W) :
    VisitModel stacks.PlaceStack.Insts.Lemma_irEvalStacksWorkStack
      (stacks.PlaceStack.Insts.Lemma_irPlanTypingSlot Usize) es W where
  work := boundedWork
  blocked := Stopped W
  size := id
  start := False.elim
  step := by
    intro reason failure
    have le : stepRoom ≤ heapRoom := by omega
    exact ⟨failure.1, le.trans_lt (lt_of_lt_of_le failure.2 size)⟩
  position := keep_direct
  operands := keep_direct

variable {host : storage.Storage M} {m : Execution.Machine} {initial : M}

def VisitStop (host : storage.Storage M) (m : Execution.Machine) (initial : M)
    (es : List Entry) (W : Nat) (reason : storage.Stop) (tracing : Bool := true) : Prop :=
  Stopped W reason ∨
    (StackStop host m initial es.length reason tracing ∨
      MemoStop host m initial es.length reason tracing ∨
      StepStop host m initial es W reason tracing) ∨
    (tracing = true ∧ RetainStop host m initial es.length reason)

theorem keep_checked_live {live : M → List Event → Prop}
    {running : M → stacks.PlaceStack → List Event → Prop}
    (physical : VisitSupply host m initial live running) (width : m.bits = Usize.numBits)
    (item : TraceItem T) :
    Keeps (checkedWorkLive host m initial physical.toEvalSupply width)
      (stacks.CheckedStack.Insts.Lemma_irPlanTypingSlot T host) es.length
      (VisitStop host m initial es W) := by
  rintro ⟨s,state⟩ row x ⟨events,hist⟩ lt room
  obtain ⟨r,next,out,call,post⟩ := physical.save hist width item row x lt
  cases r with
  | Err reason =>
    simp [stacks.CheckedStack.Insts.Lemma_irPlanTypingSlot.store, plan.typing.Slot.Blanket.store,
      call,core.result.Result.Insts.CoreOpsTry.branch,
      core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual,
      core.convert.FromSame.from]
    exact .inr (.inr ⟨rfl,post⟩)
  | Ok k =>
    obtain ⟨value,later,live⟩ := post
    simp only [stacks.CheckedStack.Insts.Lemma_irPlanTypingSlot.store,
      plan.typing.Slot.Blanket.store, call, uncurry, bind_ok,
      core.result.Result.Insts.CoreOpsTry.branch, spec_ok]
    exact ⟨⟨later,live⟩,rfl,value⟩

def checkedVisitLive {live : M → List Event → Prop}
    {running : M → stacks.PlaceStack → List Event → Prop}
    (physical : VisitSupply host m initial live running) (width : m.bits = Usize.numBits)
    (es : List Entry) (W : Nat) :
    VisitModel (stacks.CheckedStack.Insts.Lemma_irEvalStacksWorkStack host)
      (stacks.CheckedStack.Insts.Lemma_irPlanTypingSlot Usize host) es W where
  work := checkedWorkLive host m initial physical.toEvalSupply width
  blocked := VisitStop host m initial es W
  size := Or.inl
  start := fun h => .inr (.inl (.inr (.inl h)))
  step := fun h => .inr (.inl h)
  position := keep_checked_live physical width .index
  operands := keep_checked_live physical width .reads

theorem keep_checked (physical : VisitHost host m initial) (width : m.bits = Usize.numBits)
    (item : TraceItem T) :
    Keeps (checkedWork host m initial physical.toEvalHost width)
      (stacks.CheckedStack.Insts.Lemma_irPlanTypingSlot T host) es.length
      (VisitStop host m initial es W) :=
  keep_checked_live physical.supply width item

def checkedVisit (physical : VisitHost host m initial) (width : m.bits = Usize.numBits)
    (es : List Entry) (W : Nat) :
    VisitModel (stacks.CheckedStack.Insts.Lemma_irEvalStacksWorkStack host)
      (stacks.CheckedStack.Insts.Lemma_irPlanTypingSlot Usize host) es W :=
  checkedVisitLive physical.supply width es W

end Lemma.Machine
