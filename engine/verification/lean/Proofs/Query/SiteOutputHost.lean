module
public import Proofs.Query.ConsultedHost

@[expose] public section

open Aeneas Aeneas.Std Result WP Lemma.Proofs Lemma.Link

namespace Lemma.Ir.Execution

open PlanRoom Lemma.eval PathsSpec QueryGraph eval.query.graph HeapSpec QueryTable
open plan.occurrences.Direct.Insts

variable {M : Type} {host : storage.Storage M} {m : Machine} {live : M → List Event → Prop}
    {state : M} {prior : List Event} {header flag word index edge entry : Usize} {bound : Nat}

open Closure RoomUnit QueryWorld

/-- The suffix common to the Reach and Known graph producers. -/
abbrev siteOutput {T : Type} (ops : EdgeBuffer T) (slots : plan.typing.Slot T (Usize × Usize))
    (adj : SiteEdges T) (prune : PruneBuffer T) (ctx : context.Ctx) (W : query.world.World) (g : GraphBuilder)
    (targets : alloc.vec.Vec Bool) (ends : Ends) (s : T) :
    Result (core.result.Result query.graph.KeyGraph storage.Stop × query.world.World × T) := do
  let (r,out,t) ← try_site_walk ops slots adj ctx g 0#usize targets ends s
  let branch ← core.result.Result.Insts.CoreOpsTry.branch r
  match branch with
  | core.ops.control_flow.ControlFlow.Continue _ =>
    let (a,t1) ← out.try_finish prune t
    ok (a,W,t1)
  | core.ops.control_flow.ControlFlow.Break residual =>
    let failed ← core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual
      query.graph.KeyGraph (core.convert.FromSame storage.Stop) residual
    ok (failed,W,t)

theorem GraphHost.site_output {pair pat out row seg : Usize}
    (b : GraphHost host m live word entry pat edge bound)
    (stack : SiteStack host m live pair bound)
    (sites : SiteHost host m live word entry row seg)
    (prune : PruneHost host m live header flag word index out bound)
    (small : bound ≤ heapRoom) (limit : bound + 8 ≤ Usize.max / 2)
    (here : live state prior) (paid : Passed m prior)
    {nodes : List ir.program.Node} {c : Ctx} {W : query.world.World}
    {heap : heap.Heap} {ps : List Place} (hw : WfHeap nodes heap)
    (hwld : WorldRep nodes c (wide c) W heap ps)
    (env : VEnv W.ctx c.prog c.ann)
    (ann : Annotations.Fits c.prog c.ann) (hS : Setup c c.ann)
    {g : GraphBuilder} {keys : List (Usize × Usize)} {cnt : Nat}
    (hb : TrieRep heap g keys cnt) {targets : alloc.vec.Vec Bool} {T : Nat → Prop}
    (target : TargetsRep c targets T) (last : Ends)
    (space : heap.cells.val.length + cnt + 3 +
      3 * (W.ctx.tables.members.entries.val.length + W.ctx.tables.application_of.entries.val.length) *
        (c.prog.definitions.length + 1) ≤ bound) :
    siteOutput (graphOps host) (plan.typing.Slot.Blanket _ host) (SiteEdges.Blanket host)
        (pruneOps host) W.ctx W g targets last state ⦃ r =>
      WorldEnded m live prior id
        (do let (a,w,_) ← siteOutput Lemma_irEvalQueryGraphEdgeBuffer (Lemma_irPlanTypingSlot _)
              Lemma_irEvalQueryGraphSiteEdges Lemma_irEvalQueryGraphPruneBuffer W.ctx W g targets last ()
            ok (a,w)) r ⦄ := by
  have n := hb.nodes_le
  have pe := hb.pats_le
  have ee := hb.edges_le
  have len := hb.length_le
  have one : (if g.last.isSome then 1 else 0) ≤ 1 := by split <;> omega
  unfold siteOutput
  obtain ⟨⟨a,t,u⟩,run,xs,fit,⟨h1,p1,same⟩ | ⟨reason,eq,stop,-⟩⟩ :=
    spec_imp_exists (b.site_walk stack sites small limit here paid env ann hS hb target.1 last
      (by omega))
  case inr =>
    change a = .Err reason at eq
    subst a
    simp only [run,uncurry,bind_ok,core.result.Result.Insts.CoreOpsTry.branch,
      WorldId.from_err,spec_ok]
    exact WorldEnded.stopped paid fit stop rfl
  obtain ⟨⟨z,dst,⟨⟩⟩,direct,valid⟩ := spec_imp_exists
    (try_site_walk_lang hw hwld.ctx hwld.wfCtx hS hb target last ⟨by omega,by omega⟩)
  simp only [direct,uncurry,bind_ok,ok.injEq,Prod.mk.injEq] at same
  obtain ⟨rfl,rfl⟩ := same
  simp only [run,direct,uncurry,bind_ok,core.result.Result.Insts.CoreOpsTry.branch]
  cases z with
  | Err reason =>
    simp only [WorldId.from_err,bind_ok,uncurry,spec_ok]
    exact WorldEnded.granted fit h1 p1 rfl
  | Ok value =>
    simp only [bind_ok]
    refine WorldEnded.after_writes fit paid ?_
    simp only at valid
    obtain ⟨⟨counts,ends⟩,tables,pos,_,safe,-⟩ := valid
    rw [env.prog.1.length_eq] at counts
    obtain ⟨kg,finish,-⟩ := spec_imp_exists (finish_spec tables pos safe)
    have result := direct_copy_result (call := GraphBuilder.try_finish
      Lemma_irEvalQueryGraphPruneBuffer dst ()) finish
    simp only [result,uncurry,bind_ok]
    refine spec_bind (prune.finish h1 p1 dst tables pos safe (by omega) (by omega) (by omega)) ?_
    rintro ⟨answer,final⟩ ⟨ys,fit2,⟨h2,p2,same⟩ | denied⟩
    · simp only [finish,bind_ok,ok.injEq,Prod.mk.injEq,and_true] at same
      subst answer
      simp only [uncurry,spec_ok]
      exact WorldEnded.granted fit2 h2 p2 rfl
    · simp only [uncurry,spec_ok]
      exact ⟨ys,fit2,.inr denied⟩

end Lemma.Ir.Execution
