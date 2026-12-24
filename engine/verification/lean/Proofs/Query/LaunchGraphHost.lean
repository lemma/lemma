module
public import Proofs.Query.SiteOutputHost

@[expose] public section

open Aeneas Aeneas.Std Result WP Lemma.Proofs Lemma.Link

namespace Lemma.Ir.Execution

open PlanRoom Lemma.eval PathsSpec QueryGraph eval.query.graph HeapSpec QueryTable
open plan.occurrences.Direct.Insts Closure RoomUnit QueryWorld QueryHnf

variable {M : Type} {host : storage.Storage M} {m : Machine} {live : M → List Event → Prop}
    {state : M} {prior : List Event} {bound : Nat}

/-- All graph builders use the same host and byte layout at every stage. -/
structure OutputStorage (host : storage.Storage M) (m : Machine) (live : M → List Event → Prop)
    (bound : Nat) where
  word : Usize
  entry : Usize
  pat : Usize
  edge : Usize
  header : Usize
  flag : Usize
  index : Usize
  out : Usize
  pair : Usize
  row : Usize
  seg : Usize
  stride : Usize
  graph : GraphHost host m live word entry pat edge bound
  prune : PruneHost host m live header flag word index out bound
  sites : SiteHost host m live word entry row seg
  stack : SiteStack host m live pair bound
  cache : StrictHost host m live
  sets : SlotsAt query.table.IdSet host m live stride
  bytes : bound * stride.val < 2 ^ (m.bits - 1)
  cells : (bound + 4) * 96 < 2 ^ (m.bits - 1)
  small : bound ≤ heapRoom
  limit : bound + 8 ≤ Usize.max / 2

/-- Both passes start from fresh indexes. The closure and the path cache
belong to the same widening world. -/
structure OutputInput (host : storage.Storage M) (m : Machine) (live : M → List Event → Prop)
    (bound : Nat) (nodes : List ir.program.Node) (c : Ctx) (ps : List Place)
    (W : query.world.World) (heap : heap.Heap) (cl : query.machine.Closed) : Prop where
  world : WorldRep nodes c (wide c) W heap ps
  kind : W.kind = .Widening
  valid : WfHeap nodes heap
  setup : Setup c c.ann
  fits : c.Fits
  precision : c.δ = δRust
  reached : cl.closure = .Reaches
  givens : ∀ g ∈ cl.givens.val,
    GivenRep c W.ctx.request.values.val heap ps (c.widening c.ann) g
  units : UnitDiscovery host m live W.ctx c.prog
  env : VEnv W.ctx c.prog c.ann
  ann : Annotations.Fits c.prog c.ann
  definitions : W.ctx.program.definitions.val.length ≤ bound
  space : 4 * heap.cells.val.length + 2 * cl.givens.val.length + 5 ≤ bound
  walk : reachLimit W.ctx heap.cells.val.length cl.givens.val.length +
    heap.cells.val.length + 1 ≤ bound
  budget : ∀ k v, c.req k = some v → v.cost ≤ bound

abbrev GraphCall (T : Type) :=
  Result (core.result.Result query.graph.KeyGraph storage.Stop × query.world.World × T)

abbrev GraphTail (T : Type) :=
  query.world.World → GraphBuilder → Consulted → T → GraphCall T

/-- The common prefix of the two translated graph passes, up to their
different uses of the supplied keys. -/
abbrev launchGraph {T : Type} (ops : EdgeBuffer T) (path : paths.PathBuffer T)
    (prune : PruneBuffer T) (known : plan.typing.Slot T given.KnownPath)
    (search : context.SearchBuffer T) (dim : context.DimensionBuffer T)
    (units : UnitBuffer T) (pivots : plan.premises.TableBuffer T query.hnf.Pivot)
    (W : query.world.World) (heap : heap.Heap) (cl : query.machine.Closed) (ends : Ends)
    (s : T) (tail : GraphTail T) : GraphCall T := do
  let (r,t) ← GraphBuilder.try_new ops.tableIndexBufferInst s
  let cf ← core.result.Result.Insts.CoreOpsTry.branch r
  match cf with
  | core.ops.control_flow.ControlFlow.Continue g =>
    let (a,t1) ← Consulted.try_new ops.tableIndexBufferInst
      prune.planpremisesTableBufferSelfBoolInst W.ctx t
    let cf1 ← core.result.Result.Insts.CoreOpsTry.branch a
    match cf1 with
    | core.ops.control_flow.ControlFlow.Continue met =>
      let (z,w1,g1,met1,t2) ← try_givens_rows ops path known search dim units pivots W heap g cl met ends t1
      let cf2 ← core.result.Result.Insts.CoreOpsTry.branch z
      match cf2 with
      | core.ops.control_flow.ControlFlow.Continue _ => tail w1 g1 met1 t2
      | core.ops.control_flow.ControlFlow.Break residual =>
        let e ← core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual
          query.graph.KeyGraph (core.convert.FromSame storage.Stop) residual
        ok (e,w1,t2)
    | core.ops.control_flow.ControlFlow.Break residual =>
      let e ← core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual
        query.graph.KeyGraph (core.convert.FromSame storage.Stop) residual
      ok (e,W,t1)
  | core.ops.control_flow.ControlFlow.Break residual =>
    let e ← core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual
      query.graph.KeyGraph (core.convert.FromSame storage.Stop) residual
    ok (e,W,t)

abbrev directGraph (call : GraphCall Unit) : Result (core.result.Result query.graph.KeyGraph storage.Stop × query.world.World) := do
  let (a,w,_) ← call
  ok (a,w)

variable {nodes : List ir.program.Node} {c : Ctx} {ps : List Place}
    {W : query.world.World} {heap : heap.Heap} {cl : query.machine.Closed}

set_option maxHeartbeats 1600000 in
theorem OutputStorage.launch (b : OutputStorage host m live bound)
    (i : OutputInput host m live bound nodes c ps W heap cl)
    (here : live state prior) (paid : Passed m prior)
    (ends : Ends) (tail : GraphTail M) (direct : GraphTail Unit)
    (cont : ∀ w g met, RowsInv nodes c ps ends heap W cl.givens.val (fun _ => False) 0 w g met →
      ∀ {s history}, live s history → Passed m history →
      tail w g met s ⦃ r => WorldEnded m live history id (directGraph (direct w g met ())) r ⦄) :
    launchGraph (graphOps host) (paths.PathBuffer.Blanket host) (pruneOps host)
      (plan.typing.Slot.Blanket _ host) (context.SearchBuffer.Blanket host)
      (context.DimensionBuffer.Blanket host) (UnitBuffer.Blanket host)
      (plan.premises.TableBuffer.Blanket _ host) W heap cl ends state tail ⦃ r =>
      WorldEnded m live prior id (directGraph (launchGraph Lemma_irEvalQueryGraphEdgeBuffer
        Lemma_irEvalPathsPathBuffer Lemma_irEvalQueryGraphPruneBuffer (Lemma_irPlanTypingSlot _)
        Lemma_irEvalContextSearchBuffer Lemma_irEvalContextDimensionBuffer
        Lemma_irEvalQueryGraphUnitBuffer (Lemma_irPlanPremisesTableBuffer _)
        W heap cl ends () direct)) r ⦄ := by
  have space := i.space
  have small := b.small
  obtain ⟨g,init,tables,hn,hl,ix,hp,he,endsRep⟩ := spec_imp_exists graphBuilder_new_spec
  have start := trie_new (heap := heap) tables hn hl ix he hp endsRep
  obtain ⟨met,make,empty⟩ := spec_imp_exists (consulted_new_spec i.world.ctx)
  have init' := direct_copy_result (call := GraphBuilder.try_new Lemma_irEvalTableIndexBuffer ()) init
  have make' := direct_copy_result (call := Consulted.try_new Lemma_irEvalTableIndexBuffer
    (Lemma_irPlanPremisesTableBuffer _) W.ctx ()) make
  unfold launchGraph directGraph
  obtain ⟨⟨a,t⟩,run,xs,fit,⟨h1,p1,same⟩ | ⟨reason,eq,stop,-⟩⟩ :=
    spec_imp_exists (b.graph.merge.first_graph b.graph.width b.graph.start here paid)
  case inr =>
    change a = .Err reason at eq
    subst a
    simp only [run,uncurry,bind_ok,core.result.Result.Insts.CoreOpsTry.branch,
      WorldId.from_err,spec_ok]
    exact .stopped paid fit stop rfl
  simp only [init,bind_ok,ok.injEq,Prod.mk.injEq, and_true] at same
  subst a
  simp only [run,init',uncurry,bind_ok,core.result.Result.Insts.CoreOpsTry.branch]
  refine WorldEnded.after_writes fit paid ?_
  obtain ⟨⟨a,t1⟩,run1,ys,fit1,⟨h2,p2,same⟩ | ⟨reason,eq,stop,-⟩⟩ :=
    spec_imp_exists (b.prune.consulted b.graph.merge b.graph.start h1 p1 W.ctx i.definitions)
  case inr =>
    change a = .Err reason at eq
    subst a
    simp only [run1,uncurry,bind_ok,WorldId.from_err,spec_ok]
    exact .stopped p1 fit1 stop rfl
  simp only [make,bind_ok,ok.injEq,Prod.mk.injEq,and_true] at same
  subst a
  simp only [run1,make',uncurry,bind_ok]
  refine WorldEnded.after_writes fit1 p1 ?_
  have inv := rowsInv_start i.world ends start empty
  obtain ⟨⟨a,w1,g1,met1,t2⟩,run2,zs,fit2,⟨h3,p3,same⟩ | ⟨reason,eq,stop,-⟩⟩ :=
    spec_imp_exists (b.graph.visits b.cache b.cells i.kind i.valid i.setup i.fits i.precision
      (by omega) cl (by omega) i.givens ends i.units i.space i.budget cl.givens.val.length
      W g met 0#usize (by simp) (by simpa using inv) h2 p2)
  case inr =>
    change a = .Err reason at eq
    subst a
    simp only [try_givens_rows,run2,uncurry,bind_ok,WorldId.from_err,spec_ok]
    exact .stopped p2 fit2 stop rfl
  obtain ⟨⟨z,w,g1',met',⟨⟩⟩,ordinary,valid⟩ :=
    spec_imp_exists (givens_rows_spec i.kind i.valid i.setup i.fits i.precision
      (by omega) cl (by omega) i.givens ends inv)
  unfold try_givens_rows at ordinary
  simp only [ordinary,uncurry,bind_ok,ok.injEq,Prod.mk.injEq] at same
  obtain ⟨rfl,rfl,rfl,rfl⟩ := same
  simp only [try_givens_rows,run2,ordinary,uncurry,bind_ok]
  cases z with
  | Err reason =>
    simp only [WorldId.from_err,uncurry,bind_ok,spec_ok]
    exact .granted fit2 h3 p3 rfl
  | Ok value =>
    simp only [bind_ok]
    refine WorldEnded.after_writes fit2 p2 ?_
    exact cont _ _ _ valid h3 p3

end Lemma.Ir.Execution
