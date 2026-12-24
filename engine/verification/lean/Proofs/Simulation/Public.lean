module
public import Proofs.Simulation.Calls16
public import Proofs.Query.Contract

/-! The checked `query` and `must` end next to the direct calls. -/

@[expose] public section

open Aeneas Aeneas.Std Result ControlFlow Lemma.Ir.Execution Lemma.Link.PlanRoom Lemma.Proofs
open Lemma.Link.HeapSpec

namespace Lemma.Simulation

open Lemma Lemma.eval

variable {M : Type} {host : eval.storage.Storage M} {m : Machine} {live : M → List Event → Prop}
  {state : M} {prior : List Event} [Hosted host m live]

theorem query_ends (paid : Passed m prior) (here : live state prior) (ctx : context.Ctx)
    (heap : heap.Heap) (memo : outcome.Memo) (place : outcome.Place) :
    Sim m live prior (query.try_query host ctx heap memo place state)
      (Std.bind (Guarded.Lemma.eval.query ctx heap memo place)
        (uncurry fun r out => ok (r,out,()))) := by
  unfold query.try_query Guarded.Lemma.eval.query Guarded.Lemma.eval.query.world.World.new
    Guarded.Lemma.eval.query.machine.viable_pending Guarded.Lemma.eval.query.refine
    Guarded.Lemma.eval.query.machine.close query.graph.needed_graph query.graph.known_graph
  simp only [Std.bind_assoc]
  apply Sim.pure; intro o _
  cases o with
  | none => simp only [Std.bind_fail]; exact Sim.absurd_fail
  | some i =>
  dsimp only
  simp only [Std.bind_assoc]
  apply Sim.pure; intro room _
  cases room with
  | Err stop =>
    simp only [core.result.Result.Insts.CoreOpsTry.branch,bind_ok,uncurry,
      Lemma.Link.WorldId.from_err]
    returned
  | Ok =>
  simp only [core.result.Result.Insts.CoreOpsTry.branch,Std.bind_assoc,bind_ok,uncurry]
  refine Sim.bind (T.eval.query.world.World.try_new paid ctx .Widening here)
    (fun history a b paid same => ?_) ?_
  · obtain ⟨r,s⟩ := a
    obtain ⟨r',u⟩ := b
    simp only [Paired.rel] at same
    obtain ⟨rfl,here⟩ := same
    simp only [uncurry]
    cases r with
    | Err => simp only [plan.types.copied,Std.bind_fail]; exact Sim.absurd_fail
    | Ok world => simp only [plan.types.copied,bind_ok]; simulation
  · rintro G ⟨r,s⟩; stopped

theorem must_ends (paid : Passed m prior) (here : live state prior) (ctx : context.Ctx)
    (heap : heap.Heap) (memo : outcome.Memo) (place : outcome.Place) :
    Sim m live prior (query.try_must host ctx heap memo place state)
      (Std.bind (Guarded.Lemma.eval.must ctx heap memo place)
        (uncurry fun r out => ok (r,out,()))) := by
  unfold query.try_must Guarded.Lemma.eval.must Guarded.Lemma.eval.query.world.World.new
    Guarded.Lemma.eval.query.dependencies
  simp only [Std.bind_assoc]
  apply Sim.pure; intro o _
  cases o with
  | none => simp only [Std.bind_fail]; exact Sim.absurd_fail
  | some i =>
  dsimp only
  simp only [Std.bind_assoc]
  apply Sim.pure; intro probe _
  cases probe with
  | true =>
    simp only [ite_true,Std.bind_assoc]
    refine Sim.through (T.eval.query.inspection.try_inspection paid ctx heap memo i here)
      fun d run => ?_
    obtain ⟨⟨r,h,u⟩,made,rest⟩ := (bind_eq_ok ..).mp run
    simp only [uncurry,bind_ok] at rest
    exact made.trans rest
  | false =>
  simp only [Bool.false_eq_true,ite_false,Std.bind_assoc]
  apply Sim.pure; intro nothing _
  apply Sim.pure; intro c _
  refine Sim.bind (T.eval.query.world.World.try_new paid c .Accepting here)
    (fun history a b paid same => ?_) ?_
  · obtain ⟨r,s⟩ := a
    obtain ⟨r',u⟩ := b
    simp only [Paired.rel] at same
    obtain ⟨rfl,here⟩ := same
    simp only [uncurry,bind_ok]
    cases r with
    | Err => simp only [plan.types.copied,Std.bind_fail]; exact Sim.absurd_fail
    | Ok world => simp only [plan.types.copied,bind_ok]; simulation
  · rintro G ⟨r,s⟩; stopped

end Lemma.Simulation
