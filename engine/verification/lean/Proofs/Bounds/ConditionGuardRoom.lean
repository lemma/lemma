module
public import Proofs.Bounds.ConditionStorage
public import Proofs.Bounds.GuardStorage

/-! A single checked capacity for guard selection and collection.
Selection may see every memo entry. Only the active region contributes
reverse edges, and candidate keys refer to the heap after probing. -/

@[expose] public section

open Aeneas Aeneas.Std WP Lemma.Proofs Lemma.Link

namespace Lemma.Ir.Execution.Conditions

open Lemma.eval query.conditions

variable {ctx : eval.context.Ctx} {h before : heap.Heap} {memo : outcome.Memo}
  {c : Ctx} {d : Region c} {es : List Entry} {root : outcome.Place} {π : Place}
  {initial : Nat} {ms : query.machine.Requireds}
  {M : Type} {host : storage.Storage M} {m : Machine} {live : M → List Event → Prop}
  {state : M} {prior : List Event} {word slot stride bit target : Usize}
  {answers : Answers} {ids : Slice Usize} {guards : List Place}

theorem GuardRoom.ready (limit : GuardRoom initial d es π before ms)
    (merge : MergeHost host m live word slot)
    (rows : FreshHost Indices host m live stride) (bits : FreshHost Bool host m live bit)
    (width : m.bits = Usize.numBits)
    (room : scratchBytes word stride bit es.length (max es.length (guardLimit initial c π)) <
      2 ^ (m.bits - 1)) :
    ActiveReady d host m live word slot stride bit (max es.length (guardLimit initial c π)) es := by
  refine active_ready_of_bytes merge rows bits width le_rfl ?_ room
  apply le_max_of_le_right
  have work := limit.traffic
  unfold guardLimit
  omega

theorem GuardRoom.collect_order [DecidableEq Place] (limit : GuardRoom initial d es π before ms)
    (growth : h.cells.val.length ≤ before.cells.val.length + probeCells d es es.length)
    (within : d.active π) (input : QueryInputs ctx h c memo es root π)
    (rep : Columns d h es answers)
    (atTarget : (es.map Entry.place)[target.val]? = some π)
    (mapped : Row (es.map Entry.place) ids.val guards)
    (merge : MergeHost host m live word slot)
    (rows : FreshHost Indices host m live stride) (bits : FreshHost Bool host m live bit)
    (width : m.bits = Usize.numBits)
    (room : scratchBytes word stride bit es.length (max es.length (guardLimit initial c π)) <
      2 ^ (m.bits - 1))
    (active : live state prior) (paid : Passed m prior) :
    answers.collect (cells.FrameBuffer.Blanket host)
      (plan.premises.TableBuffer.Blanket _ host) (plan.premises.TableBuffer.Blanket _ host)
      (plan.premises.TableBuffer.Blanket _ host) (table.IndexBuffer.Blanket host)
      ctx h memo target ids state ⦃ r =>
        Delivered m live prior h (fun out =>
          KeyFound (RefinedRequired c c.ann π {g | g ∈ guards}) h out ∧
          Ordered answers h target (RefinedRequired c c.ann π {g | g ∈ guards}) out) r ⦄ := by
  exact collect_order_active within input rep atTarget mapped (limit.ready merge rows bits width room)
    (le_max_of_le_right (limit.candidate_space growth)) active paid

theorem GuardRoom.collect [DecidableEq Place] (limit : GuardRoom initial d es π before ms)
    (growth : h.cells.val.length ≤ before.cells.val.length + probeCells d es es.length)
    (within : d.active π) (input : QueryInputs ctx h c memo es root π)
    (rep : Columns d h es answers)
    (atTarget : (es.map Entry.place)[target.val]? = some π)
    (mapped : Row (es.map Entry.place) ids.val guards)
    (merge : MergeHost host m live word slot)
    (rows : FreshHost Indices host m live stride) (bits : FreshHost Bool host m live bit)
    (width : m.bits = Usize.numBits)
    (room : scratchBytes word stride bit es.length (max es.length (guardLimit initial c π)) <
      2 ^ (m.bits - 1))
    (active : live state prior) (paid : Passed m prior) :
    answers.collect (cells.FrameBuffer.Blanket host)
      (plan.premises.TableBuffer.Blanket _ host) (plan.premises.TableBuffer.Blanket _ host)
      (plan.premises.TableBuffer.Blanket _ host) (table.IndexBuffer.Blanket host)
      ctx h memo target ids state ⦃ r =>
        Delivered m live prior h (KeyFound (RefinedRequired c c.ann π {g | g ∈ guards}) h) r ⦄ := by
  exact spec_mono (limit.collect_order growth within input rep atTarget mapped merge rows bits
    width room active paid) (fun _ result => result.keys)

end Lemma.Ir.Execution.Conditions
