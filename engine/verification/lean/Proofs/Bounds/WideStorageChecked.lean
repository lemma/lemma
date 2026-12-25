module
public import Proofs.Bounds.WideStorageWork

/-! The filter needs one cache entry per offered row in the worst case.
The reverse lists share a capacity across all decisions. Only the memo
arrays must be sized for unrelated places as well. -/

@[expose] public section

open Aeneas Aeneas.Std Result WP Lemma.Proofs Lemma.Link Lemma.Link.HeapSpec

namespace Lemma.Ir.Execution.Conditions

open Classical Lemma.eval query.conditions query.machine PlanRoom CloseLoop

variable {c : Ctx} {es : List Entry} {memo : outcome.Memo} {W : query.world.World}
  {h : heap.Heap} {ms : Requireds} {ps : List Place} {root : outcome.Place} {π : Place}
  {target : Usize} {before : Closed}
  {M : Type} {host : storage.Storage M} {m : Machine} {live : M → List Event → Prop}
  {state : M} {prior : List Event} {stride word slot bit : Usize}

noncomputable def fieldScratchBytes (word stride bit : Usize) (c : Ctx) (π : Place) :=
  scratchBytes word stride bit (entryLimit c) (max (fieldLimit c π) (fieldEdgeLimit c π))

/-- The selected indices are the actual guard vector passed to the
checked filter. Even charging two decisions at every position of every
row, the schedule fits the program bound. Allocation may still be
refused and follows the exact host history. -/
theorem WideRows.checked_schedule
    (rows : WideRows c W.ctx.program.exprs.nodes.val W h ms ps)
    (inside : rows.region.active π) (input : QueryInputs W.ctx h c memo es root π)
    (atTarget : (es.map Entry.place)[target.val]? = some π)
    (enabled : shouldFilter W ms before)
    {a : Answers} {bits : alloc.vec.Vec Bool} {ids : Indices}
    (built : WideColumns rows.region es a bits) (picked : Selected rows.region es ids)
    (count : before.givens.val.length ≤ fieldLimit c π)
    (made : ms.made.val.length ≤ fieldLimit c π)
    (merge : MergeHost host m live word slot)
    (headers : FreshHost Indices host m live stride) (marks : FreshHost Bool host m live bit)
    (width : m.bits = Usize.numBits)
    (room : fieldScratchBytes word stride bit c π < 2 ^ (m.bits - 1))
    (here : live state prior) (paid : Passed m prior) :
    before.givens.val.length * (2 * (ids.val.length + 1)) ≤ fieldPassLimit c π ∧
    afterFilter before (checkedFilter host W.ctx h memo target before state ids bits)
      ⦃ RefineResult m live prior c π es before h (directRefine W h memo target before ms) ⦄ := by
  obtain ⟨guards,mapped⟩ := picked.mapped
  have limit := picked.field_budget input.setup input.total mapped count
  rw [fieldSchedule_length,← mapped.length_eq] at limit
  have edges := rows.field_edges input.setup input.total made
  have ready := active_ready_of_bytes merge headers marks width
    (Lemma.Machine.entries_bound input.setup input.total) (le_max_of_le_right edges) room
  exact ⟨limit,rows.checked_filtered inside input atTarget enabled built picked
    (le_max_of_le_left count) ready here paid⟩

end Lemma.Ir.Execution.Conditions
