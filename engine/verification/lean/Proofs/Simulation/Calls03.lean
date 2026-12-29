module
public import Proofs.Simulation.Sites
public import Proofs.Simulation.Calls01
public import Proofs.Simulation.Calls02
public import Proofs.Query.DirectWorld
public import Proofs.Query.DirectRecords
public import Proofs.Query.DependencyCall

/-! The functions that both runs of the query and of the mandatory analysis call, part 3 of 16. -/

@[expose] public section

set_option maxRecDepth 100000
open Aeneas Aeneas.Std Result ControlFlow Lemma.Ir.Execution Lemma.Link.PlanRoom Lemma.Proofs
open Lemma.Link Lemma

namespace Lemma.Simulation
open Lemma.eval Lemma.Link.HeapSpec plan.occurrences.Direct.Insts

variable {M : Type} {host : storage.Storage M} {m : Machine} {live : M → List Event → Prop}
  {state : M} {prior : List Event} [Hosted host m live]

def operandRun (w : query.world.World) (p : outcome.Place) :
    Result (core.result.Result query.table.Rep query.table.Halt × Unit × query.world.World) := do
  let (r,t,u) ← w.try_rule_id Lemma_irEvalQueryWorldRecordBuffer p ()
  let cf ← core.result.Result.Insts.CoreOpsTry.branch r
  match cf with
  | .Continue i =>
    let b ← alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice Bool) t.finished i
    if b then
      let record ← t.table.record i
      let (v,u1) ← record.rep.try_copy Lemma_irEvalTableIndexBuffer u
      let a ← query.astep.lists.allocated v
      ok (a,u1,t)
    else ok (.Err (.Need p),u,t)
  | .Break e =>
    let h ← core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual
      query.table.Rep (core.convert.FromSame query.table.Halt) e
    ok (h,u,t)

theorem operand_ends (paid : Passed m prior) (here : live state prior)
    (w : query.world.World) (p : outcome.Place) :
    Sim m live prior (query.world.ReadBuffer.Blanket.operand host state w p)
      (operandRun w p) := by
  unfold query.world.ReadBuffer.Blanket.operand operandRun
  simulation

theorem operand_projection (w : query.world.World) (p : outcome.Place) {d}
    (run : Lemma_irEvalQueryWorldReadBuffer.operand () w p = ok d) :
    operandRun w p = ok d := by
  unfold Lemma_irEvalQueryWorldReadBuffer.operand at run
  rw [WorldStorage.rep_eq] at run
  unfold WorldStorage.directRep at run
  rw [WorldStorage.recall_eq] at run
  unfold query.world.World.rule_id at run
  unfold operandRun
  simp only [Std.bind_assoc] at run
  obtain ⟨⟨r,t,⟨⟩⟩,call,rest⟩ := (bind_eq_ok ..).mp run
  rw [call,bind_ok]
  cases r with
  | Err e =>
    simpa [uncurry, core.result.Result.Insts.CoreOpsTry.branch,
      core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual,
      core.convert.FromSame.from] using rest
  | Ok i =>
    simp only [uncurry,bind_ok,core.result.Result.Insts.CoreOpsTry.branch,Std.bind_assoc] at rest ⊢
    obtain ⟨b,read,tail⟩ := (bind_eq_ok ..).mp rest
    rw [read,bind_ok]
    cases b
    · simpa [uncurry,core.result.Result.Insts.CoreOpsTry.branch,
        core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual,
        core.convert.FromSame.from] using tail
    simp only [↓reduceIte,Std.bind_assoc] at tail ⊢
    obtain ⟨src,atSlot,tail⟩ := (bind_eq_ok ..).mp tail
    rw [atSlot,bind_ok]
    obtain ⟨materialized,view,tail⟩ := (bind_eq_ok ..).mp tail
    obtain ⟨full,copy,last⟩ := (bind_eq_ok ..).mp tail
    rw [QueryTable.copy_record] at copy
    obtain ⟨rep,cp,chain⟩ := (bind_eq_ok ..).mp copy
    obtain ⟨_,_,chain⟩ := (bind_eq_ok ..).mp chain
    obtain ⟨_,_,chain⟩ := (bind_eq_ok ..).mp chain
    obtain ⟨_,_,chain⟩ := (bind_eq_ok ..).mp chain
    obtain ⟨_,_,chain⟩ := (bind_eq_ok ..).mp chain
    cases ok_injective chain
    rw [(WorldStorage.material_fields view).1] at cp
    unfold query.table.Rep.copy at cp
    obtain ⟨⟨r,⟨⟩⟩,copied,plain⟩ := (bind_eq_ok ..).mp cp
    rw [copied,copied_ok plain,bind_ok]
    simpa [uncurry,core.result.Result.Insts.CoreOpsTry.branch,query.astep.lists.allocated] using last

end Lemma.Simulation

simulate Lemma.eval.query.world.ReadBuffer.operand by
  intros
  exact Lemma.Simulation.Sim.through (Lemma.Simulation.operand_ends (by assumption) (by assumption) _ _)
    (fun d run => Lemma.Simulation.operand_projection _ _ run)


simulate Lemma.eval.query.world.matching_applications_loop.body
  Lemma.eval.query.world.matching_applications_loop
  Lemma.eval.query.world.matching_applications
  Lemma.eval.query.world.try_app_children
  Lemma.eval.query.world.World.add_way
  Lemma.eval.query.world.World.state_of
  Lemma.eval.query.world.World.app_step
  Lemma.eval.query.world.World.try_rows_read
  Lemma.eval.query.world.World.try_rows_place
  Lemma.eval.query.world.World.try_insert_id
  Lemma.eval.query.world.World.try_forced_insts_loop.body
  Lemma.eval.query.world.World.try_forced_insts_loop
  Lemma.eval.query.world.World.try_forced_insts
  Lemma.eval.query.world.World.rows_of_element_loop.body
  Lemma.eval.query.world.World.rows_of_element_loop
  Lemma.eval.query.world.World.rows_of_element
  Lemma.eval.query.world.try_row_children_loop.body
  Lemma.eval.query.world.try_row_children_loop
  Lemma.eval.query.world.try_row_children
  Lemma.eval.query.world.World.row_step
  Lemma.eval.query.world.World.walk_step
  Lemma.eval.query.world.try_walk_loop0.body
  Lemma.eval.query.world.try_walk_loop0
  Lemma.eval.query.world.try_walk_loop1.body
  Lemma.eval.query.world.try_walk_loop1
  Lemma.eval.query.world.try_walk
  Lemma.eval.query.world.World.try_size_read
  Lemma.eval.query.world.World.try_unit_reads_of
  Lemma.eval.query.world.World.try_unit_ways_loop.body
  Lemma.eval.query.world.World.try_unit_ways_loop
  Lemma.eval.query.world.World.try_unit_ways
  Lemma.eval.query.world.World.try_named_by
  Lemma.eval.query.world.World.try_late_operand
  Lemma.eval.query.world.World.try_give_rep
  Lemma.eval.query.world.try_give_reps_loop.body
  Lemma.eval.query.world.try_give_reps_loop
  Lemma.eval.query.world.try_give_reps
  Lemma.eval.query.astep.Gathered.try_initial
  Lemma.eval.query.astep.Gathered.try_new
  Lemma.eval.query.astep.fold_places
  Lemma.eval.query.astep.try_fold_operands
  Lemma.eval.query.astep.search_memo_loop.body
  Lemma.eval.query.astep.search_memo_loop
