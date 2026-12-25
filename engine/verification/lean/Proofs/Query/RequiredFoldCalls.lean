module
public import Proofs.Query.RequiredFoldWrites

@[expose] public section

open Aeneas Aeneas.Std Result WP Lemma.Proofs Lemma.Link Lemma.Link.HeapSpec

namespace Lemma.Ir.Execution

open PlanRoom Lemma.eval eval.query.table QueryTable RequiredLoop
open query.machine plan.occurrences.Direct.Insts WorldStorage
open Lemma.Ir.QueryDepthW Lemma.Ir.QueryDepthW.Rank Lemma.Ir.RequiredRule Lemma.Ir.Possible

variable {M : Type} {host : storage.Storage M} {m : Machine} {live : M → List Event → Prop}
    {state : M} {prior : List Event} {word entry place flag record row stride : Usize}
    {bound : Nat} {ms : Requireds} {Z : Option Sizes} {nodes : List ir.program.Node}
    {c : Ctx} {dp : Option Nat} {S : Place → Set Key}
    {W : eval.query.world.World} {heap : eval.heap.Heap} {ps : List Place}

def directRead {α : Type}
    (call : Result (core.result.Result α Halt × Requireds × eval.query.world.World × Unit)) :
    Result (core.result.Result α Halt × Requireds × eval.query.world.World) := do
  let (r,t,w,_) ← call
  ok (r,t,w)

theorem WorldEnded.return_world {α : Type}
    {checked : Result (core.result.Result α Halt × Requireds × M)}
    {direct : Result (core.result.Result α Halt × Requireds × Unit)}
    (call : checked ⦃ r => WorldEnded m live prior Halt.Stop
      (do let (a,t,_) ← direct; ok (a,t)) (r.1,r.2.1,r.2.2) ⦄) (w : eval.query.world.World) :
    (do let (a,t,s) ← checked; ok (a,t,w,s)) ⦃ r =>
      WorldEnded m live prior Halt.Stop (directRead (do let (a,t,s) ← direct; ok (a,t,w,s)))
        (r.1,(r.2.1,r.2.2.1),r.2.2.2) ⦄ := by
  refine spec_bind call ?_
  rintro ⟨a,t,s⟩ ⟨xs,ax,out⟩
  simp only [uncurry,spec_ok]
  refine ⟨xs,ax,?_⟩
  rcases out with ⟨here,pass,same⟩ | stop
  · refine .inl ⟨here,pass,?_⟩
    obtain ⟨⟨res,u,⟨⟩⟩,run,eq⟩ := (bind_eq_ok ..).mp same
    simp only [uncurry,Result.ok.injEq,Prod.mk.injEq] at eq
    obtain ⟨rfl,rfl⟩ := eq
    simp only [directRead,run,uncurry,bind_ok]
  · exact .inr stop

variable {qs : Slice eval.outcome.Place} {σs : List Place}

theorem RequiredHost.inter_of (b : RequiredHost host m live word entry place flag record row stride bound)
    (T : St Z nodes c dp S ms W heap ps) (hq : List.Forall₂ (PlaceRep nodes heap) qs.val σs)
    (hw : ∀ σ ∈ σs, Wait ms ps σ → AtRow σ) (places : ps.length ≤ bound)
    (cells : 2 * heap.cells.val.length ≤ bound) (active : live state prior) (pass : Passed m prior) :
    ms.try_inter_of (RequiredBuffer.Blanket host) W qs state ⦃ r =>
      WorldEnded m live prior Halt.Stop (directRead (ms.try_inter_of Lemma_irEvalQueryMachineRequiredBuffer W qs ()))
        (r.1,(r.2.1,r.2.2.1),r.2.2.2) ⦄ :=
  WorldEnded.return_world (b.fold_keys true hq places cells T hw Tracks.all active pass 0#usize) W

theorem RequiredHost.union_of (b : RequiredHost host m live word entry place flag record row stride bound)
    (T : St Z nodes c dp S ms W heap ps) (hq : List.Forall₂ (PlaceRep nodes heap) qs.val σs)
    (hw : ∀ σ ∈ σs, Wait ms ps σ → AtRow σ) (places : ps.length ≤ bound)
    (cells : 2 * heap.cells.val.length ≤ bound) (active : live state prior) (pass : Passed m prior) :
    ms.try_union_of (RequiredBuffer.Blanket host) W qs state ⦃ r =>
      WorldEnded m live prior Halt.Stop (directRead (ms.try_union_of Lemma_irEvalQueryMachineRequiredBuffer W qs ()))
        (r.1,(r.2.1,r.2.2.1),r.2.2.2) ⦄ := by
  obtain ⟨xs,cost,next,out⟩ := b.records.merge.required_none (bound := bound) b.records.width active pass
  have fits := cost.layout b.layout.cells b.layout.start
  unfold Requireds.try_union_of
  rcases out with ⟨dst,write,here,paid,direct⟩ | ⟨reason,write,stop⟩
  · have post := try_none_spec ms.collect_keys heap
    rw [direct,spec_ok] at post
    obtain ⟨a,h,track⟩ := post
    cases h
    erw [write,bind_ok,direct,bind_ok]
    simp only [uncurry,query.astep.lists.allocated,bind_ok,core.result.Result.Insts.CoreOpsTry.branch]
    refine WorldEnded.after_writes fits pass ?_
    exact WorldEnded.return_world (b.fold_keys false hq places cells T hw track here paid 0#usize) W
  · erw [write,bind_ok]
    simp only [uncurry,query.astep.lists.allocated,bind_ok,core.result.Result.Insts.CoreOpsTry.branch,
      WorldEnsure.from_halt,spec_ok]
    exact .stopped pass fits stop rfl

end Lemma.Ir.Execution
