module
public import Proofs.Query.ConditionAgreement
public import Proofs.Query.ConditionScheduled
public import Proofs.Bounds.ConditionGuardRoom

@[expose] public section

open Aeneas Aeneas.Std WP Lemma.Proofs Lemma.Link

namespace Lemma.Ir.Execution.Conditions

open Lemma.eval query.conditions

variable {ctx : eval.context.Ctx} {h before : heap.Heap} {memo : outcome.Memo}
  {c : Ctx} {d : Region c} {es : List Entry} {root : outcome.Place} {π : Place}
  {initial : Nat} {ms : query.machine.Musts}
  {M : Type} {host : storage.Storage M} {m : Machine} {live : M → List Event → Prop}
  {state : M} {prior : List Event} {word slot stride bit target : Usize}
  {answers : Answers} {ids : Indices}

/-- The scan certifies its own guard list. The full predicate used by
both collectors is independent of the order in which the guards arose. -/
theorem GuardRoom.collect_selected [DecidableEq Place] (limit : GuardRoom initial d es π before ms)
    (growth : h.cells.val.length ≤ before.cells.val.length + probeCells d es es.length)
    (within : d.active π) (input : QueryInputs ctx h c memo es root π)
    (rep : Columns d h es answers)
    (atTarget : (es.map Entry.place)[target.val]? = some π)
    (picked : Selected d es ids)
    (merge : MergeHost host m live word slot)
    (rows : FreshHost Indices host m live stride) (bits : FreshHost Bool host m live bit)
    (width : m.bits = Usize.numBits)
    (room : scratchBytes word stride bit es.length (max es.length (guardLimit initial c π)) <
      2 ^ (m.bits - 1))
    (active : live state prior) (paid : Passed m prior) :
    answers.collect (cells.FrameBuffer.Blanket host)
      (plan.premises.TableBuffer.Blanket _ host) (plan.premises.TableBuffer.Blanket _ host)
      (plan.premises.TableBuffer.Blanket _ host) (table.IndexBuffer.Blanket host)
      ctx h memo target ids.deref state ⦃ r =>
        Delivered m live prior h (fun out =>
          KeyAnswer (RequiredKey c c.ann π) h out ∧
          Ordered answers h target (RequiredKey c c.ann π) out) r ⦄ := by
  obtain ⟨guards,mapped,_,_,eq⟩ := picked.exact within input.setup input.total input.entry
  have row : Row (es.map Entry.place) ids.deref.val guards := by rwa [deref_val]
  rw [← eq]
  exact limit.collect_order growth within input rep atTarget row merge rows bits width room active paid

end Lemma.Ir.Execution.Conditions
