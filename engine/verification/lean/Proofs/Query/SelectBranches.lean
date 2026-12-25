module
public import Proofs.Query.ClosureProjection
public import Proofs.Query.DecisionSet

@[expose] public section

open Aeneas Aeneas.Std Result WP Lemma.Proofs

namespace Lemma.Link.CloseLoop

open Classical

def choiceNode : ir.program.Node → Prop
  | .Choose _ bs _ => bs.val.length = 1
  | _ => False

/-- The non-choice branch shared by the generated node cases. -/
def seedSelection
  {M : Type _} (RequiredBufferInst : eval.query.machine.RequiredBuffer M)
  (self : eval.query.machine.Machine) (world : eval.query.world.World)
  (heap : eval.heap.Heap) (id : Usize) (host : M) (sets : eval.query.machine.Requireds) :
  Result ((core.result.Result eval.query.machine.Requireds eval.storage.Stop) ×
    eval.query.machine.Machine × eval.query.world.World × eval.heap.Heap ×
    M)
  := do
  let (r1, is, host2) ←
    eval.query.table.IdSet.try_insert
      RequiredBufferInst.worldRoundBufferInst.ProjectionBufferInst.tableIndexBufferInst
      self.out.places id host
  let cf1 ← core.result.Result.Insts.CoreOpsTry.branch r1
  match cf1 with
  | core.ops.control_flow.ControlFlow.Continue _ =>
    let (r2, host3, v) ←
      RequiredBufferInst.worldRoundBufferInst.plantypingSlotSelfUsizeInst.store
        host2 self.work id
    let cf2 ← core.result.Result.Insts.CoreOpsTry.branch r2
    match cf2 with
    | core.ops.control_flow.ControlFlow.Continue _ =>
      ok (core.result.Result.Ok sets,
        { self with out := { self.out with places := is }, work := v },
        world, heap, host3)
    | core.ops.control_flow.ControlFlow.Break residual =>
      let r3 ←
        core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual
          eval.query.machine.Requireds (core.convert.FromSame eval.storage.Stop) residual
      ok (r3,
        { self with out := { self.out with places := is }, work := v },
        world, heap, host3)
  | core.ops.control_flow.ControlFlow.Break residual =>
    let r2 ←
      core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual
        eval.query.machine.Requireds (core.convert.FromSame eval.storage.Stop) residual
    ok (r2, { self with out := { self.out with places := is } }, world,
      heap, host2)

/-- The single-choice branch reads the selected dependencies before iterating. -/
def choiceSelection
  {M : Type _} (RequiredBufferInst : eval.query.machine.RequiredBuffer M)
  (self : eval.query.machine.Machine) (world : eval.query.world.World)
  (heap : eval.heap.Heap) (id : Usize) (host : M) (sets : eval.query.machine.Requireds) :
  Result ((core.result.Result eval.query.machine.Requireds eval.storage.Stop) ×
    eval.query.machine.Machine × eval.query.world.World × eval.heap.Heap ×
    M)
  := do
  let (r1, host2) ←
    eval.query.world.World.try_reads_of
      RequiredBufferInst.worldRoundBufferInst.ProjectionBufferInst.tableIndexBufferInst
      world id host
  let cf1 ← core.result.Result.Insts.CoreOpsTry.branch r1
  match cf1 with
  | core.ops.control_flow.ControlFlow.Continue val1 =>
    eval.query.machine.Machine.try_select_loop RequiredBufferInst self
      world heap host2 sets val1 0#usize
  | core.ops.control_flow.ControlFlow.Break residual =>
    let r2 ←
      core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual
        eval.query.machine.Requireds (core.convert.FromSame eval.storage.Stop) residual
    ok (r2, self, world, heap, host2)

set_option maxHeartbeats 1500000 in
theorem selection_eq
  {M : Type _} (RequiredBufferInst : eval.query.machine.RequiredBuffer M)
  (self : eval.query.machine.Machine) (world : eval.query.world.World)
  (heap : eval.heap.Heap) (id : Std.Usize) (host : M) :
    eval.query.machine.Machine.try_select RequiredBufferInst self world heap id host = (do
    let entry ← eval.query.table.PlaceTable.place world.table id
    let (r, world1, heap1, host1) ←
      eval.query.machine.try_solve RequiredBufferInst world heap entry false host
    let cf ← core.result.Result.Insts.CoreOpsTry.branch r
    match cf with
    | core.ops.control_flow.ControlFlow.Continue val =>
      let (sets, root) := val
      let b ← eval.query.machine.Requireds.viable sets root
      if b
      then
        let n ←
          alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice
            ir.program.Node) world.ctx.program.exprs.nodes entry.expr
        if choiceNode n then choiceSelection RequiredBufferInst self world1 heap1 id host1 sets
        else seedSelection RequiredBufferInst self world1 heap1 id host1 sets
      else ok (core.result.Result.Ok sets, self, world1, heap1, host1)
    | core.ops.control_flow.ControlFlow.Break residual =>
      let r1 ←
        core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual
          eval.query.machine.Requireds (core.convert.FromSame eval.storage.Stop) residual
      ok (r1, self, world1, heap1, host1)) := by
  unfold eval.query.machine.Machine.try_select
  congr 1
  funext entry
  congr 1
  funext ⟨r,w,h,s⟩
  cases r
  case Err => simp only [uncurry,core.result.Result.Insts.CoreOpsTry.branch,bind_ok]
  case Ok pair =>
  obtain ⟨sets,root⟩ := pair
  simp only [uncurry,core.result.Result.Insts.CoreOpsTry.branch,bind_ok]
  congr 1
  funext b
  cases b
  · rfl
  simp only [↓reduceIte]
  congr 1
  funext n
  cases n with
  | Choose d bs ty =>
    by_cases one : alloc.vec.Vec.len bs = 1#usize
    · have h : bs.val.length = 1 := by scalar_tac
      simp only [choiceNode,h,one,↓reduceIte]
      rfl
    · have h : bs.val.length ≠ 1 := by scalar_tac
      simp only [choiceNode,h,one,↓reduceIte]
      rfl
  | _ => simp only [choiceNode,↓reduceIte]; rfl

end Lemma.Link.CloseLoop
