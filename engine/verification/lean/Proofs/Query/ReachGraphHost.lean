module
public import Proofs.Query.LaunchGraphHost

@[expose] public section

open Aeneas Aeneas.Std Result WP Lemma.Proofs Lemma.Link

namespace Lemma.Ir.Execution

open PlanRoom Lemma.eval PathsSpec QueryGraph eval.query.graph HeapSpec QueryTable
open plan.occurrences.Direct.Insts Closure RoomUnit QueryWorld QueryHnf

variable {M : Type} {host : storage.Storage M} {m : Machine} {live : M → List Event → Prop}
    {state : M} {prior : List Event} {bound : Nat}

variable {nodes : List ir.program.Node} {c : Ctx} {ps : List Place}
    {W : query.world.World} {heap : heap.Heap} {cl : query.machine.Closed}

set_option maxHeartbeats 1600000 in

theorem OutputStorage.reach (b : OutputStorage host m live bound)
    (i : OutputInput host m live bound nodes c ps W heap cl)
    (here : live state prior) (paid : Passed m prior) :
    try_reach_graph (graphOps host) (paths.PathBuffer.Blanket host) (pruneOps host)
      (plan.typing.Slot.Blanket _ host) (plan.typing.Slot.Blanket _ host)
      (context.SearchBuffer.Blanket host) (context.DimensionBuffer.Blanket host)
      (UnitBuffer.Blanket host) (SiteEdges.Blanket host)
      (plan.premises.TableBuffer.Blanket _ host) W heap cl state ⦃ r =>
      WorldEnded m live prior id (query.graph.reach_graph W heap cl) r ⦄ := by
  have cmp : core.cmp.PartialEq.ne.trait_default
      query.machine.Closure.Insts.CoreCmpPartialEqClosure cl.closure .Reaches = ok false := by
    rw [i.reached]
    obtain ⟨v,run,eq⟩ := spec_imp_exists (core.cmp.PartialEq.ne.trait_default.spec
      query.machine.Closure.Insts.CoreCmpPartialEqClosure .Reaches .Reaches (by
        show query.machine.Closure.Insts.CoreCmpPartialEqClosure.eq .Reaches .Reaches ⦃ _ ⦄
        simp [query.machine.Closure.Insts.CoreCmpPartialEqClosure.eq]))
    simpa [show v = false by simpa using eq] using run
  unfold eval.query.graph.reach_graph try_reach_graph
  simp only [cmp,massert,Bool.false_eq_true,not_false_eq_true,↓reduceIte,bind_ok]
  obtain ⟨⟨⟩ | why,room1,_⟩ := spec_imp_exists (Lemma.Machine.room_spec heap.cells.len)
  case Err =>
    simp only [room1,bind_ok,core.result.Result.Insts.CoreOpsTry.branch,WorldId.from_err,uncurry,spec_ok]
    exact .granted (writes := []) (by simp [Addressable]) (by simpa) (by simpa) rfl
  obtain ⟨⟨⟩ | why,room2,_⟩ := spec_imp_exists (Lemma.Machine.room_spec cl.givens.len)
  case Err =>
    simp only [room1,room2,bind_ok,core.result.Result.Insts.CoreOpsTry.branch,WorldId.from_err,uncurry,spec_ok]
    exact .granted (writes := []) (by simp [Addressable]) (by simpa) (by simpa) rfl
  simp only [room1,room2,bind_ok,core.result.Result.Insts.CoreOpsTry.branch]

  refine b.launch i here paid .All
    (fun w g met t => siteOutput (graphOps host) (plan.typing.Slot.Blanket _ host)
      (SiteEdges.Blanket host) (pruneOps host) w.ctx w g met.targets .All t)
    (fun w g met t => siteOutput Lemma_irEvalQueryGraphEdgeBuffer (Lemma_irPlanTypingSlot _)
      Lemma_irEvalQueryGraphSiteEdges Lemma_irEvalQueryGraphPruneBuffer w.ctx w g met.targets .All t) ?_
  intro w g met inv s history active pass
  obtain ⟨path,rfl,hw⟩ := inv.world
  obtain ⟨ms,keys,cnt,ix,hm,_,rep,hcnt,_⟩ := inv.trie
  have msLen := held_room ix.nodup hm
  refine b.graph.site_output b.stack b.sites b.prune b.small b.limit active pass i.valid hw
    i.env i.ann i.setup rep inv.targets .All ?_
  have hwlk := i.walk
  unfold reachLimit at hwlk
  rw [i.env.prog.1.length_eq] at hwlk
  dsimp only
  omega

end Lemma.Ir.Execution
