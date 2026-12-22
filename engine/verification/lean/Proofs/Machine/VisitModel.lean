module
public import Proofs.Machine.WorkStack
public import Proofs.Machine.Run
public import Proofs.Memo.Slots
public import Specification.Ir.ExplanationStorage

@[expose] public section

open Aeneas Aeneas.Std Result WP Lemma.Proofs

namespace Lemma.Machine

open Lemma.eval Lemma.Ir.Execution Lemma.Link Lemma.Ir

variable {S T : Type} {ops : stacks.WorkStack S}

def Keeps (work : WorkModel ops) (slot : plan.typing.Slot S T)
    (bound : Nat) (blocked : storage.Stop → Prop) : Prop :=
  ∀ s (row : alloc.vec.Vec T) x, work.live s → row.val.length < bound →
    row.val.length < Usize.max →
    slot.store s row x ⦃ r => match r.1 with
      | .Err reason => blocked reason
      | .Ok _ => work.live r.2.1 ∧ work.view r.2.1 = work.view s ∧
        r.2.2.val = row.val ++ [x] ⦄

/-- The same stack schedules the dependencies and checks the storage for
each reached entry. Each output vector consumes one slot per visit. -/
structure VisitModel (ops : stacks.WorkStack S) (index : plan.typing.Slot S Usize)
    (reads : plan.typing.Slot S (alloc.vec.Vec outcome.Place)) (es : List Entry) (W : Nat) where
  work : WorkModel ops
  blocked : storage.Stop → Prop
  size : ∀ {reason}, Stopped W reason → blocked reason
  start : ∀ {reason}, work.startup es.length reason → blocked reason
  step : ∀ {reason}, work.failed es W reason → blocked reason
  position : Keeps work index es.length blocked
  operands : Keeps work reads es.length blocked

namespace VisitModel

variable {index : plan.typing.Slot S Usize}
    {reads : plan.typing.Slot S (alloc.vec.Vec outcome.Place)}
    {es : List Entry} {W : Nat}
    (model : VisitModel ops index reads es W)

theorem stop {reason : storage.Stop} (failure : model.work.stopped es.length reason) :
    model.blocked reason := model.step (model.work.failed_of_stop failure)


open Lemma.Link.HeapSpec Lemma.Link.MemoSpec Lemma.Bytes

theorem publish (s : S) (active : model.work.live s)
    (memo : outcome.Memo) (entry : outcome.Entry) (indexed : MemoIndexAgrees memo)
    (fresh : ∀ (i : Nat) (e : outcome.Entry), memo.entries.val[i]? = some e → e.place ≠ entry.place)
    (room : memo.entries.val.length + 2 ≤ Usize.max) (lt : memo.entries.val.length < es.length) :
    ops.record s memo entry ⦃ r => match r.1 with
      | .Err reason => model.blocked reason
      | .Ok _ => model.work.live r.2.1 ∧ model.work.view r.2.1 = model.work.view s ∧
        r.2.2.entries.val = memo.entries.val ++ [entry] ∧ MemoIndexAgrees r.2.2 ∧
        SlotsAdd memo.entries.val.length memo.slots.val.length r.2.2.slots.val.length ⦄ := by
  obtain ⟨o,call,post⟩ := spec_imp_exists (MemoSpec.index_of_spec memo entry.place indexed)
  cases o with
  | some i =>
    obtain ⟨e,he,eq⟩ := post
    exact absurd eq (fresh _ e he)
  | none =>
    obtain ⟨out,push,placed⟩ := spec_imp_exists (push_slots_spec memo entry indexed fresh room)
    refine spec_mono (model.work.record s memo entry es.length out active lt call push) ?_
    rintro ⟨result,next,stored⟩ saved
    cases result with
    | Err reason => exact model.stop saved
    | Ok =>
      obtain ⟨available,aligned,eq⟩ := saved
      change stored = out at eq
      subst stored
      exact ⟨available,aligned,placed⟩

end VisitModel

end Lemma.Machine
