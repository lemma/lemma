module
public import Proofs.Query.PendingSolution
public import Proofs.Query.SizeEnsure
public import Proofs.Bounds.WideGuardRows

@[expose] public section

open Aeneas.Std Lemma.Link Lemma.Ir Lemma.Ir.Execution.Conditions
  Lemma.Link.CloseCalls Lemma.Link.RequiredLoop

variable {nodes : List Lemma.ir.program.Node} {c : Ctx} {π : Place}
  {W W' : Lemma.eval.query.world.World} {h h' : Lemma.eval.heap.Heap}
  {ps ps' : List Place} {ms : Lemma.eval.query.machine.Requireds}

namespace Lemma.Ir.Execution.Conditions

theorem WideRows.fin_after (rows : WideRows c nodes W h ms ps)
    (step : WStep nodes c W h ps W' h' ps') (y : Place) :
    RequiredLoop.Fin ms ps' y ↔ RequiredLoop.Fin ms ps y :=
  flag_pad (n := 0) (by simp) (rows.finishedLen.le.trans rows.slots) step.places y

/-- Extending the pending world cannot activate any new solver row.
Every true bit belongs to the old table and has its original meaning. -/
theorem WideRows.advance (rows : WideRows c nodes W h ms ps)
    (step : WStep nodes c W h ps W' h' ps') : WideRows c nodes W' h' ms ps' := by
  have before := rows.finishedLen.le.trans rows.slots
  refine ⟨step.rep.table,step.wf,rows.exprs,rows.finishedLen,rows.made,?_,
    fun get => flag_at step.rep.table.2.1 get,?_,rows.slots.trans step.places.length_le,
    step.rep.placesRoom⟩
  · intro y z active need
    exact (rows.fin_after step z).mpr (rows.closed ((rows.fin_after step y).mp active) need)
  · intro i y get active
    have bit := (flag_at step.rep.table.2.1 get).mp active
    have small := (List.getElem?_eq_some_iff.mp bit).1
    exact rows.viable (QueryWays.pre_get_lt step.places (small.trans_le before) get)
      ((rows.fin_after step y).mp active)

end Lemma.Ir.Execution.Conditions

namespace Lemma.Link.CloseLoop

theorem Saved.rows (saved : Saved nodes c π W h ps ms) :
    WideRows c nodes W h ms ps ∧ RequiredLoop.Fin ms ps π := by
  obtain ⟨origin,W₀,h₀,qs,id,sol,table,step,_⟩ := saved
  obtain ⟨qs',_,active,rows⟩ := wide_solution_rows sol
  obtain rfl := Lemma.Size.places_unique table rows.table
  exact ⟨rows.advance step,(rows.fin_after step π).mpr active⟩

theorem Retained.rows (retained : Retained nodes c π W h ps (some ms)) :
    WideRows c nodes W h ms ps ∧ RequiredLoop.Fin ms ps π :=
  Saved.rows retained.2

open Classical in
theorem Retained.active_bound {es : List Entry}
    (retained : Retained nodes c π W h ps (some ms)) (law : TotalLaw c es) :
    (es.filter fun e => decide (RequiredLoop.Fin ms ps e.place)).length ≤ heapRoom + 1 :=
  (retained.rows.1.active_count law).trans retained.rows.1.made_room

end Lemma.Link.CloseLoop
