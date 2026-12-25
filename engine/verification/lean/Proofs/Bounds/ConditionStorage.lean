module
public import Proofs.Bounds.ConditionVisits
public import Proofs.Query.ConditionCollect

/-! Discharge the scratch and candidate obligations of the checked
mandatory collection with either the actual graph or the program counts.
A host refusal retains the original event history. -/

@[expose] public section

open Aeneas Aeneas.Std WP Lemma.Proofs Lemma.Link

namespace Lemma.Ir.Execution.Conditions

open Lemma.eval query.conditions

variable {ctx : eval.context.Ctx} {h : heap.Heap} {memo : outcome.Memo}
  {c : Ctx} {region : Region c} {es : List Entry} {root : outcome.Place} {π : Place}
  {M : Type} {host : storage.Storage M} {m : Machine} {live : M → List Event → Prop}
  {state : M} {prior : List Event} {word slot stride bit target : Usize}
  {answers : Answers} {ids : Slice Usize} {guards : List Place} {retained : Nat}

/-- The candidate set and the vote rows need not be added together.
They use separate buffers. -/
def graphSlots (es : List Entry) (h : heap.Heap) :=
  max (traffic (es.map Entry.place)) (2 * h.cells.val.length)

theorem graph_slots_le (setup : Setup c c.ann) (law : TotalLaw c es)
    (heapSize : h.cells.val.length ≤ QueryContract.totalWork c + retained) :
    graphSlots es h ≤ scratchLimit c retained := by
  refine max_le_max ((traffic_bound_of_total setup law).trans
    (Nat.mul_le_mul_right _ (Lemma.Machine.entries_bound setup law))) ?_
  exact Nat.mul_le_mul_left _ (heapSize.trans (Nat.add_le_add_right (Lemma.Machine.inherited_bound setup) _))

/-- The outer vectors cover the full memo. Only active rows contribute
to the reverse edge lists. -/
noncomputable def active_graphSlots (region : Region c) (es : List Entry) (h : heap.Heap) :=
  max (activeTraffic region es) (2 * h.cells.val.length)

theorem active_graphSlots_le (region : Region c) (es : List Entry) (h : heap.Heap) :
    active_graphSlots region es h ≤ graphSlots es h :=
  max_le_max (activeTraffic_le region es) le_rfl

variable [DecidableEq Place]

theorem collect_of_active_graph (within : region.active π) (input : QueryInputs ctx h c memo es root π)
    (rep : Columns region h es answers)
    (atTarget : (es.map Entry.place)[target.val]? = some π)
    (mapped : Row (es.map Entry.place) ids.val guards)
    (merge : MergeHost host m live word slot)
    (rows : FreshHost Indices host m live stride) (bits : FreshHost Bool host m live bit)
    (width : m.bits = Usize.numBits)
    (room : scratchBytes word stride bit es.length (active_graphSlots region es h) < 2 ^ (m.bits - 1))
    (active : live state prior) (paid : Passed m prior) :
    answers.collect (cells.FrameBuffer.Blanket host)
      (plan.premises.TableBuffer.Blanket _ host) (plan.premises.TableBuffer.Blanket _ host)
      (plan.premises.TableBuffer.Blanket _ host) (table.IndexBuffer.Blanket host)
      ctx h memo target ids state ⦃ r =>
        Delivered m live prior h (KeyFound (RefinedRequired c c.ann π {g | g ∈ guards}) h) r ⦄ := by
  refine collect_keys_active within input rep atTarget mapped
    (active_ready_of_bytes merge rows bits width le_rfl (le_max_left _ _) room) ?_ active paid
  rw [← two_mul]
  exact le_max_right _ _

theorem collect_of_graph (within : region.active π) (input : QueryInputs ctx h c memo es root π)
    (rep : Columns region h es answers)
    (atTarget : (es.map Entry.place)[target.val]? = some π)
    (mapped : Row (es.map Entry.place) ids.val guards)
    (merge : MergeHost host m live word slot)
    (rows : FreshHost Indices host m live stride) (bits : FreshHost Bool host m live bit)
    (width : m.bits = Usize.numBits)
    (room : scratchBytes word stride bit es.length (graphSlots es h) < 2 ^ (m.bits - 1))
    (active : live state prior) (paid : Passed m prior) :
    answers.collect (cells.FrameBuffer.Blanket host)
      (plan.premises.TableBuffer.Blanket _ host) (plan.premises.TableBuffer.Blanket _ host)
      (plan.premises.TableBuffer.Blanket _ host) (table.IndexBuffer.Blanket host)
      ctx h memo target ids state ⦃ r =>
        Delivered m live prior h (KeyFound (RefinedRequired c c.ann π {g | g ∈ guards}) h) r ⦄ := by
  refine collect_keys within input rep atTarget mapped
    (ready_of_bytes merge rows bits width le_rfl (le_max_left _ _) room) ?_ active paid
  rw [← two_mul]
  exact le_max_right _ _

theorem collect_of_program (within : region.active π) (input : QueryInputs ctx h c memo es root π)
    (rep : Columns region h es answers)
    (atTarget : (es.map Entry.place)[target.val]? = some π)
    (mapped : Row (es.map Entry.place) ids.val guards)
    (merge : MergeHost host m live word slot)
    (rows : FreshHost Indices host m live stride) (bits : FreshHost Bool host m live bit)
    (width : m.bits = Usize.numBits)
    (heapSize : h.cells.val.length ≤ QueryContract.totalWork c + retained)
    (room : scratchBytes word stride bit (entryLimit c) (scratchLimit c retained) < 2 ^ (m.bits - 1))
    (active : live state prior) (paid : Passed m prior) :
    answers.collect (cells.FrameBuffer.Blanket host)
      (plan.premises.TableBuffer.Blanket _ host) (plan.premises.TableBuffer.Blanket _ host)
      (plan.premises.TableBuffer.Blanket _ host) (table.IndexBuffer.Blanket host)
      ctx h memo target ids state ⦃ r =>
        Delivered m live prior h (KeyFound (RefinedRequired c c.ann π {g | g ∈ guards}) h) r ⦄ := by
  exact collect_keys within input rep atTarget mapped
    (ready_of_program input.setup input.total merge rows bits width room)
    (candidate_room input.setup heapSize) active paid

end Lemma.Ir.Execution.Conditions
