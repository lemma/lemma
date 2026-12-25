module
public import Proofs.Query.RequiredViable
public import Proofs.Query.RequiredSpec
public import Proofs.Query.SizeRound
public import Proofs.Query.ConditionInputs

/-! The widening solver stores viability bits in its own numbering.
A settled bit licenses a viability read. No accepting key set is needed. -/

@[expose] public section

open Aeneas Aeneas.Std Result WP Lemma.Proofs Lemma.Link Lemma.Link.HeapSpec

namespace Lemma.Ir.Execution.Conditions

open Lemma.eval RequiredLoop QueryTable WorldEnsure

variable {c : Ctx} {nodes : List ir.program.Node}
  {W : query.world.World} {h : heap.Heap} {ms : query.machine.Requireds}
  {ps : List Place} {π y : Place} {origin : SolveStart} {id : Usize}

structure WideRows (c : Ctx) (nodes : List ir.program.Node)
    (W : query.world.World) (h : heap.Heap) (ms : query.machine.Requireds) (ps : List Place) : Prop where
  table : PlaceTableRep nodes h W.table ps
  wf : WfHeap nodes h
  exprs : WfExprs nodes
  finishedLen : ms.finished.val.length = ms.sets.val.length
  made : Made ms
  closed : ∀ {y z}, RequiredLoop.Fin ms ps y → RequiredRule.Needs c (Rc c none) y z → RequiredLoop.Fin ms ps z
  finished : ∀ {i : Nat} {y}, ps[i]? = some y → (RequiredLoop.Fin ms ps y ↔ ms.finished.val[i]? = some true)
  viable : ∀ {i : Usize} {y}, ps[i.val]? = some y → RequiredLoop.Fin ms ps y →
    ms.viable i ⦃ b => b = true ↔ CanValueFor c (Rc c none) y ⦄
  slots : ms.sets.val.length ≤ ps.length
  room : ps.length ≤ heapRoom + 1

theorem wide_solution_rows (sol : Solution origin false nodes c none π W h (ms,id)) :
    ∃ ps, ps[id.val]? = some π ∧ RequiredLoop.Fin ms ps π ∧ WideRows c nodes W h ms ps := by
  obtain ⟨Z,S0,S,ps,last,root,unchanged⟩ := sol
  dsimp only at last root unchanged
  have solved := last.rnd.round.solved last.idle (by rw [unchanged]; simp)
  have world := last.rnd.st.world
  have sets := last.rnd.st.requireds
  exact ⟨ps,root,last.entry,world.table,world.wf,world.exprs,sets.finishedLen,last.rnd.made,
    solved.closed,fun get => flag_at last.rnd.nodup get,fun get => last.viable unchanged get,
    sets.le,world.room⟩

theorem WideRows.small (rows : WideRows c nodes W h ms ps) :
    ms.sets.val.length < Usize.max ∧ W.table.places.val.length ≤ heapRoom + 1 := by
  have count := rows.slots.trans rows.room
  have big : 16 ≤ Usize.max := by scalar_tac
  exact ⟨by omega,rows.table.1.length_eq.le.trans rows.room⟩

theorem WideRows.lookup (rows : WideRows c nodes W h ms ps)
    {p : outcome.Place} (hp : PlaceRep nodes h p y) :
    W.table.id_of p ⦃ r => match r with
      | none => ¬ RequiredLoop.Fin ms ps y
      | some i => ps[i.val]? = some y ∧
          (RequiredLoop.Fin ms ps y ↔ ms.finished.val[i.val]? = some true) ⦄ := by
  refine spec_mono (placeTable_id_of_spec rows.exprs rows.wf rows.table hp) ?_
  rintro (_|i) ⟨no,yes⟩
  · rintro ⟨_,loc,_⟩
    exact no.mp rfl (List.mem_of_getElem? loc)
  · have loc := (yes i rfl).1
    exact ⟨loc,rows.finished loc⟩

open Classical in
theorem WideRows.active_count {es : List Entry} (rows : WideRows c nodes W h ms ps)
    (law : TotalLaw c es) :
    (es.filter fun e => decide (RequiredLoop.Fin ms ps e.place)).length ≤ ms.made.val.length := by
  have size := rows.finishedLen.le.trans rows.slots
  rw [rows.made.len,← Lemma.Size.flags_filter ps ms.finished.val size,
    ← List.length_map (f := Entry.place)]
  apply (law.1.1.sublist (List.filter_sublist.map Entry.place)).length_le_of_subset
  intro y mem
  obtain ⟨e,he,rfl⟩ := List.mem_map.mp mem
  obtain ⟨i,get,bit⟩ := of_decide_eq_true (List.mem_filter.mp he).2
  exact List.mem_map.mpr ⟨(e.place,true),List.mem_filter.mpr
    ⟨List.mem_iff_getElem?.mpr ⟨i,List.getElem?_zip_eq_some.mpr ⟨get,bit⟩⟩,rfl⟩,rfl⟩

theorem WideRows.made_room (rows : WideRows c nodes W h ms ps) :
    ms.made.val.length ≤ heapRoom + 1 := by
  rw [rows.made.len]
  exact List.count_le_length.trans (rows.finishedLen.le.trans (rows.slots.trans rows.room))

theorem wide_entry_rows {ctx : context.Ctx} {memo : outcome.Memo} {root : outcome.Place}
    {es : List Entry} (input : QueryInputs ctx h c memo es root π)
    (world : WorldRep ctx.program.exprs.nodes.val c (wide c) W h ps) :
    query.machine.try_solve plan.occurrences.Direct.Insts.Lemma_irEvalQueryMachineRequiredBuffer
      W h root false () ⦃ r => match r.1 with
        | .Ok (result,i) =>
          QueryInputs ctx r.2.2.1 c memo es root π ∧ ∃ qs,
          qs[i.val]? = some π ∧ RequiredLoop.Fin result qs π ∧
          WideRows c ctx.program.exprs.nodes.val r.2.1 r.2.2.1 result qs
        | .Err s => s = .Index ⦄ := by
  obtain ⟨e,he,rfl⟩ := input.entry
  refine spec_mono (viability_entry_spec input.setup input.total he input.representable
    input.precision world input.wf.2.2.1 input.place) ?_
  rintro ⟨⟨result,i⟩|reason,A,g,⟨⟩⟩ done
  · dsimp only at done ⊢
    obtain ⟨ext,wf,small⟩ := done.heap_extension
    exact ⟨input.grow ext wf small,wide_solution_rows done⟩
  · exact done

end Lemma.Ir.Execution.Conditions
