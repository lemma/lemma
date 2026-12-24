module
public import Proofs.Query.ReachGraphHost

@[expose] public section

open Aeneas Aeneas.Std Result WP Lemma.Proofs Lemma.Link

namespace Lemma.Ir.Execution

open PlanRoom Lemma.eval PathsSpec QueryGraph eval.query.graph HeapSpec QueryTable
open plan.occurrences.Direct.Insts Closure RoomUnit QueryWorld QueryHnf

variable {M : Type} {host : storage.Storage M} {m : Machine} {live : M → List Event → Prop}
    {state : M} {prior : List Event} {bound : Nat}

variable {nodes : List ir.program.Node} {c : Ctx} {ps : List Place}
    {W : query.world.World} {heap : heap.Heap} {cl : query.machine.Closed}

abbrev knownTail {T : Type} (ops : EdgeBuffer T) (path : paths.PathBuffer T)
    (prune : PruneBuffer T) (sets : plan.typing.Slot T query.table.IdSet)
    (pair : plan.typing.Slot T (Usize × Usize)) (adj : SiteEdges T)
    (ctx : context.Ctx) (heap : eval.heap.Heap) (kg : query.graph.KeyGraph) : GraphTail T :=
  fun w g met t => do
    let (a,dst,u) ← try_known_entries ops path prune.planpremisesTableBufferSelfVecUsizeInst
      sets ctx heap g kg t
    let cf ← core.result.Result.Insts.CoreOpsTry.branch a
    match cf with
    | core.ops.control_flow.ControlFlow.Continue _ =>
      siteOutput ops pair adj prune ctx w dst met.targets .Fallback u
    | core.ops.control_flow.ControlFlow.Break residual =>
      let e ← core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual
        query.graph.KeyGraph (core.convert.FromSame storage.Stop) residual
      ok (e,w,u)

set_option maxHeartbeats 1600000 in
theorem OutputStorage.known_tail (b : OutputStorage host m live bound)
    (i : OutputInput host m live bound nodes c ps W heap cl)
    {kg : query.graph.KeyGraph} (wf : GraphWf kg) (kn : kg.nodes.val + 2 ≤ Usize.max)
    (length : max kg.nodes.val kg.edges.val.length ≤
      reachLimit W.ctx heap.cells.val.length cl.givens.val.length)
    {w : query.world.World} {g : GraphBuilder} {met : Consulted}
    (inv : RowsInv nodes c ps .Fallback heap W cl.givens.val (fun _ => False) 0 w g met)
    (here : live state prior) (paid : Passed m prior) :
    knownTail (graphOps host) (paths.PathBuffer.Blanket host) (pruneOps host)
      (plan.typing.Slot.Blanket _ host) (plan.typing.Slot.Blanket _ host)
      (SiteEdges.Blanket host) W.ctx heap kg w g met state ⦃ r =>
      WorldEnded m live prior id (directGraph (knownTail Lemma_irEvalQueryGraphEdgeBuffer
        Lemma_irEvalPathsPathBuffer Lemma_irEvalQueryGraphPruneBuffer (Lemma_irPlanTypingSlot _)
        (Lemma_irPlanTypingSlot _) Lemma_irEvalQueryGraphSiteEdges W.ctx heap kg w g met ())) r ⦄ := by
  obtain ⟨path,rfl,hw⟩ := inv.world
  obtain ⟨ms,keys,cnt,ix,hm,_,rep,hcnt,_⟩ := inv.trie
  have msLen := held_room ix.nodup hm
  have room := b.small
  have space := i.space
  have walk := i.walk
  have limit := b.limit
  have cells := b.cells
  have hz : ∀ κ, c.req κ ≠ none → Segment.position 0 ∉ κ ∧ κ ≠ [] := by
    intro κ h
    refine ⟨QuerySimGiven.no_zero_of_req i.setup.intake h, ?_⟩
    obtain ⟨p,l,-,-,-,rfl,-⟩ := i.setup.intake.legal κ h
    simp
  unfold knownTail directGraph
  obtain ⟨⟨a,dst,t⟩,run,xs,fit,⟨h1,p1,same⟩ | ⟨reason,eq,stop,-⟩⟩ :=
    spec_imp_exists (b.graph.known_entries b.cache (by omega) b.prune b.sets b.bytes
      i.valid W.ctx i.world.ctx.2.2.1 hz kg wf (by omega) (by omega) rep (by omega) here paid)
  case inr =>
    change a = .Err reason at eq
    subst a
    simp only [run,uncurry,bind_ok,core.result.Result.Insts.CoreOpsTry.branch,
      WorldId.from_err,spec_ok]
    exact .stopped paid fit stop rfl
  obtain ⟨g2,insert,m2,cnt2,hb2,hcnt2,-⟩ := spec_imp_exists
    (known_entries_spec i.valid i.world.ctx i.setup.intake rep ⟨by omega,by omega⟩ wf kn)
  have ready := direct_unit_result (call := try_known_entries
    Lemma_irEvalQueryGraphEdgeBuffer Lemma_irEvalPathsPathBuffer
    (Lemma_irPlanPremisesTableBuffer _) (Lemma_irPlanTypingSlot _) W.ctx heap g kg ()) insert
  simp only [insert,bind_ok,ok.injEq,Prod.mk.injEq] at same
  obtain ⟨rfl,rfl⟩ := same
  simp only [run,ready,uncurry,bind_ok,core.result.Result.Insts.CoreOpsTry.branch]
  refine WorldEnded.after_writes fit paid ?_
  refine b.graph.site_output b.stack b.sites b.prune b.small b.limit h1 p1 i.valid hw
    i.env i.ann i.setup hb2 inv.targets .Fallback ?_
  unfold reachLimit at walk
  rw [i.env.prog.1.length_eq] at walk
  dsimp only
  omega

set_option maxHeartbeats 1600000 in

theorem OutputStorage.known (b : OutputStorage host m live bound)
    (i : OutputInput host m live bound nodes c ps W heap cl)
    (here : live state prior) (paid : Passed m prior) :
    try_known_graph (graphOps host) (paths.PathBuffer.Blanket host) (pruneOps host)
      (plan.typing.Slot.Blanket _ host) (plan.typing.Slot.Blanket _ host)
      (context.SearchBuffer.Blanket host) (context.DimensionBuffer.Blanket host)
      (UnitBuffer.Blanket host) (SiteEdges.Blanket host)
      (plan.premises.TableBuffer.Blanket _ host) (plan.typing.Slot.Blanket _ host) W heap cl state ⦃ r =>
      WorldEnded m live prior id (query.graph.known_graph W heap cl) r ⦄ := by
  unfold query.graph.known_graph try_known_graph
  simp only [Std.bind_assoc]
  obtain ⟨⟨a,w,t⟩,run,xs,fit,⟨h1,p1,same⟩ | ⟨reason,eq,stop,-⟩⟩ :=
    spec_imp_exists (b.reach i here paid)
  case inr =>
    change a = .Err reason at eq
    subst a
    simp only [run,uncurry,bind_ok,core.result.Result.Insts.CoreOpsTry.branch,
      WorldId.from_err,spec_ok]
    exact .stopped paid fit stop rfl
  obtain ⟨⟨r,w1⟩,reach,hr,pth,hw1,rep⟩ := spec_imp_exists
    (reach_graph_lang i.world i.kind i.valid i.setup i.fits i.precision i.reached i.givens)
  simp only [reach,ok.injEq,Prod.mk.injEq] at same
  obtain ⟨rfl,rfl⟩ := same
  unfold query.graph.reach_graph at reach
  obtain ⟨⟨z,u,⟨⟩⟩,reached,eq⟩ := (bind_eq_ok ..).mp reach
  simp only [uncurry,ok.injEq,Prod.mk.injEq] at eq
  obtain ⟨rfl,rfl⟩ := eq
  simp only [run,reached,uncurry,bind_ok,core.result.Result.Insts.CoreOpsTry.branch]
  simp only at hw1
  subst hw1
  cases z with
  | Err reason =>
    simp only [WorldId.from_err,bind_ok,uncurry,spec_ok]
    exact .granted fit h1 p1 rfl
  | Ok kg =>
    simp only [bind_ok]
    refine WorldEnded.after_writes fit paid ?_
    simp only at hr
    obtain ⟨wf,_,_,kn,length,_⟩ := hr
    have j : OutputInput host m live bound nodes c ps { W with paths := pth } heap cl :=
      { i with world := rep }
    refine b.launch j h1 p1 .Fallback
      (knownTail (graphOps host) (paths.PathBuffer.Blanket host) (pruneOps host)
        (plan.typing.Slot.Blanket _ host) (plan.typing.Slot.Blanket _ host)
        (SiteEdges.Blanket host) W.ctx heap kg)
      (knownTail Lemma_irEvalQueryGraphEdgeBuffer Lemma_irEvalPathsPathBuffer
        Lemma_irEvalQueryGraphPruneBuffer (Lemma_irPlanTypingSlot _)
        (Lemma_irPlanTypingSlot _) Lemma_irEvalQueryGraphSiteEdges W.ctx heap kg) ?_
    intro w g met inv s history active pass
    exact b.known_tail j wf kn length inv active pass

end Lemma.Ir.Execution
