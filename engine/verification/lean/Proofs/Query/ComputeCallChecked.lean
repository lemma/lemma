module
public import Proofs.Query.StepRecordChecked
public import Proofs.Query.AdvanceChecked
public import Proofs.Query.NamedByChecked
public import Proofs.Query.RuleInputs
@[expose] public section

open Aeneas Aeneas.Std Result WP Lemma.Proofs Lemma.Link Lemma.Link.HeapSpec
open Lemma.plan.occurrences.Direct.Insts

namespace Lemma.Ir.Execution

open PlanRoom Lemma.eval WorldEnsure Lemma.Machine Lists

variable {M : Type} {host : storage.Storage M} {m : Machine} {live : M → List Event → Prop}
    {state : M} {prior : List Event} {bound : Nat} {nodes : List ir.program.Node}
    {c : Ctx} {w : Late.World} {R E : Place → ARec} {id : Usize} {π : Place}
    {pi : outcome.Place} {W : eval.query.world.World} {h : heap.Heap} {ps : List Place}
open QueryTable Lemma.Link.WorldStorage eval.query.world QueryDepthW QueryDepthW.Rank

variable {word entry place flag record row : Usize}

open Lemma.Size eval.query.table

open Record

open RecordJoin QueryDepthW.Family
variable {cell item header size stride : Usize}

open Lemma.Ir.AbsStep

open Lemma.Ir.QuerySimGiven


def computePrefix (b : RoundBuffer M) (W : eval.query.world.World) (h : heap.Heap)
    (id : Usize) (state : M) :
    Result (core.result.Result eval.query.table.Record Halt × eval.query.world.World × heap.Heap × M) := do
  let r ← W.room h
  let cf ← core.result.Result.Insts.CoreOpsTry.branch r
  match cf with
  | core.ops.control_flow.ControlFlow.Continue _ =>
    let pi ← W.table.place id
    let (r1,t,g,s) ← W.try_named_by
      b.ProjectionBufferInst.RunBufferInst.ReadBufferInst.RecordBufferInst
      b.ProjectionBufferInst.tableIndexBufferInst b.astepSupplyBufferInst.stepsApplicationBufferInst
      b.ProjectionBufferInst.cellsFrameBufferInst b.plantypingSlotSelfReachedInst
      b.plantypingSlotSelfPairUsizeOptionPlaceInst b.plantypingSlotSelfWayInst
      b.plantypingSlotSelfWalkInst b.pathsPathBufferInst b.stacksVisitBufferInst
      b.plantypingSlotSelfKnownPathInst b.plantypingSlotSelfFoundInst
      b.planpremisesTableBufferSelfPlaceInst b.contextDimensionBufferInst
      b.plantypingSlotSelfUsizeInst b.contextSearchBufferInst
      b.plantypingSlotSelfTupleUsizeUsizeUsizeInst h pi state
    let cf1 ← core.result.Result.Insts.CoreOpsTry.branch r1
    match cf1 with
    | core.ops.control_flow.ControlFlow.Continue val =>
      let (followed,ways) := val
      let room ← t.room g
      let pass ← core.result.Result.Insts.CoreOpsTry.branch room
      match pass with
      | core.ops.control_flow.ControlFlow.Continue _ => stepAndRecord b t g id pi followed ways s
      | core.ops.control_flow.ControlFlow.Break residual =>
        let failed ← core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual
          eval.query.table.Record (core.convert.FromSame Halt) residual
        ok (failed,t,g,s)
    | core.ops.control_flow.ControlFlow.Break residual =>
      let failed ← core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual
        eval.query.table.Record (core.convert.FromSame Halt) residual
      ok (failed,t,g,s)
  | core.ops.control_flow.ControlFlow.Break residual =>
    let failed ← core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual
      eval.query.table.Record (core.convert.FromSame Halt) residual
    ok (failed,W,h,state)

theorem compute_prefix_eq (buf : RoundBuffer M) :
    computeCall buf W h id state = computePrefix buf W h id state := by rfl

theorem direct_prefix_eq :
    directCompute W h id = (do
      let (r,t,g,_) ← computePrefix Lemma_irEvalQueryWorldRoundBuffer W h id ()
      ok (r,t,g)) := by rw [← compute_prefix_eq]; rfl

end Lemma.Ir.Execution
