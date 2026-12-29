module
public import Proofs.Query.ClosureDirect
public import Proofs.Query.DecisionSet
public import Proofs.Query.DependencyCall

@[expose] public section
open Aeneas Aeneas.Std Result WP
namespace Lemma.Link.WorldStorage
open eval eval.query.table eval.query.world plan.occurrences.Direct.Insts QueryTable

def directChanges (w : World) (h : heap.Heap) (p : outcome.Place) :
    Result (core.result.Result Bool storage.Stop × World × heap.Heap) := do
  let (r,t,g,_) ← w.changes Lemma_irEvalQueryWorldRoundBuffer h p ()
  ok (r,t,g)

theorem changes_eq {self : World} {heap : eval.heap.Heap} {p : outcome.Place}
    {out} (run : self.record heap p = ok out) :
    directChanges self heap p = (do
  let (r, self1, heap1) ← eval.query.world.World.record self heap p
  let cf ← core.result.Result.Insts.CoreOpsTry.branch r
  match cf with
  | core.ops.control_flow.ControlFlow.Continue val =>
    let b ← eval.query.table.Rep.is_top val.rep
    ok (core.result.Result.Ok b, self1, heap1)
  | core.ops.control_flow.ControlFlow.Break residual =>
    let r1 ←
      core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual
        Bool (core.convert.FromSame eval.storage.Stop) residual
    ok (r1, self1, heap1)) := by
  obtain ⟨r,t,g⟩ := out
  have fields := record_fields run
  unfold directChanges World.changes
  cases r with
  | Err e =>
    simp only [run,WorldEnsure.try_ensure_direct,fields,uncurry,bind_ok,
      core.result.Result.Insts.CoreOpsTry.branch, WorldId.from_err]
  | Ok rc =>
    obtain ⟨i,src,made,get,top,-⟩ := fields
    simp only [run,WorldEnsure.try_ensure_direct,made,get,top,uncurry,bind_ok,
      core.result.Result.Insts.CoreOpsTry.branch,Std.bind_assoc]

def dependencies : core.result.Result Record storage.Stop →
    core.result.Result (IdSet × IdSet × Bool) storage.Stop
  | .Err e => .Err e
  | .Ok r => .Ok (r.reads,r.ways,r.global)

/-- A traversal sees the same dependencies as a complete read. -/
theorem dependencies_eq {w : World} {h : heap.Heap} {p : outcome.Place}
    {out} (run : w.record h p = ok out) :
    w.try_dependencies Lemma_irEvalQueryWorldRoundBuffer h p () = (do
      let (r,t,g) ← w.record h p
      ok (dependencies r,t,g,())) := by
  obtain ⟨r,t,g⟩ := out
  have fields := record_fields run
  unfold World.try_dependencies
  cases r with
  | Err e =>
    simp only [run,WorldEnsure.try_ensure_direct,fields,uncurry,bind_ok,
      core.result.Result.Insts.CoreOpsTry.branch, WorldId.from_err,dependencies]
  | Ok rc =>
    obtain ⟨i,src,made,get,_,reads,ways,global⟩ := fields
    simp only [run,WorldEnsure.try_ensure_direct,made,get,reads,ways,global,uncurry,bind_ok,
      core.result.Result.Insts.CoreOpsTry.branch,dependencies]

def directFollows (self : query.machine.Machine) (world : World) (h : heap.Heap) (i : Usize) :
    Result (core.result.Result Bool storage.Stop × World × heap.Heap) := do
  let (r,t,g,_) ← self.try_follows Lemma_irEvalQueryWorldRoundBuffer world h i ()
  ok (r,t,g)

def directMeet (self : query.machine.Machine) (world : World) (h : heap.Heap) (i : Usize) :
    Result (core.result.Result Unit storage.Stop × query.machine.Machine × World × heap.Heap) := do
  let (r,t,w,g,_) ← self.try_meet Lemma_irEvalQueryWorldRoundBuffer world h i ()
  ok (r,t,w,g)

theorem follows_eq (self : query.machine.Machine) (world : World) (heap : eval.heap.Heap) (id : Usize) :
    directFollows self world heap id = (do
  match self.out.closure with
  | eval.query.machine.Closure.Reaches =>
    ok (core.result.Result.Ok true, world, heap)
  | eval.query.machine.Closure.Pending =>
    let q ← eval.query.table.PlaceTable.place world.table id
    directChanges world heap q) := by
  unfold directFollows query.machine.Machine.try_follows directChanges
  cases self.out.closure <;> simp [Std.bind_assoc,uncurry]

theorem direct_follows (self : query.machine.Machine) (world : World) (heap : eval.heap.Heap) (id : Usize) :
    self.try_follows Lemma_irEvalQueryWorldRoundBuffer world heap id () = (do
      let (r,w,h) ← directFollows self world heap id
      ok (r,w,h,())) := restore_three _

theorem meet_eq (self : query.machine.Machine) (world : World) (heap : eval.heap.Heap) (id : Usize) :
    directMeet self world heap id = (do
  let (r, world1, heap1) ←
    directFollows self world heap id
  let cf ← core.result.Result.Insts.CoreOpsTry.branch r
  match cf with
  | core.ops.control_flow.ControlFlow.Continue val =>
    if val
    then
      let (b, is) ← eval.query.table.IdSet.insert self.out.places id
      if b
      then
        let v ← alloc.vec.Vec.push self.work id
        ok (core.result.Result.Ok (),
          { self with out := { self.out with places := is }, work := v },
          world1, heap1)
      else
        ok (core.result.Result.Ok (),
          { self with out := { self.out with places := is } }, world1, heap1)
    else ok (core.result.Result.Ok (), self, world1, heap1)
  | core.ops.control_flow.ControlFlow.Break residual =>
    let r1 ←
      core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual
        Unit (core.convert.FromSame eval.storage.Stop) residual
    ok (r1, self, world1, heap1)) := by
  unfold directMeet query.machine.Machine.try_meet
  simp only [direct_follows,Std.bind_assoc,uncurry,bind_ok]
  congr 1
  funext ⟨r,t,h⟩
  cases r
  case Err => simp [uncurry,Std.bind_assoc,core.result.Result.Insts.CoreOpsTry.branch]
  case Ok b =>
    cases b
    · simp [uncurry,core.result.Result.Insts.CoreOpsTry.branch]
    simp only [core.result.Result.Insts.CoreOpsTry.branch,uncurry,bind_ok,↓reduceIte]
    rw [direct_insert_id]
    simp only [Std.bind_assoc,uncurry,bind_ok]
    congr 1
    funext ⟨b,t⟩
    cases b <;> simp [Lemma_irPlanTypingSlot.store,Std.bind_assoc,uncurry]

end Lemma.Link.WorldStorage
