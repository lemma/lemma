module
public import Proofs.Query.SiteEndHost
public import Proofs.Query.SiteStep

@[expose] public section

open Aeneas Aeneas.Std Result WP Lemma.Proofs Lemma.Link

namespace Lemma.Ir.Execution

open PlanRoom Lemma.eval QueryTable QueryGraph HeapSpec TableSpec eval.query.graph
open plan.occurrences.Direct.Insts

variable {M : Type} {host : storage.Storage M} {m : Machine} {live : M → List Event → Prop}
    {word entry pat edge pair : Usize} {bound : Nat} {state : M} {prior : List Event}

open Closure

variable {E : alloc.vec.Vec (alloc.vec.Vec (eval.heap.Seg × Usize))} {L : alloc.vec.Vec Bool}
    {ends : Ends} {root : Nat} {sel : Nat → Nat → Prop} {g0 : GraphBuilder}

/-- Shared suffix of the application and label branches of the translated link. -/
abbrev siteTarget {T : Type} (ops : EdgeBuffer T) (slots : plan.typing.Slot T (Usize × Usize))
    (w : SiteWalk) (g : GraphBuilder) (f x : Usize) (p : eval.query.graph.SegPat) (s : T) :
    Result (core.result.Result Unit storage.Stop × SiteWalk × GraphBuilder × T) := do
  let (r,w1,g1,s1) ← w.try_node_of ops.tableIndexBufferInst slots g f s
  let cf ← core.result.Result.Insts.CoreOpsTry.branch r
  match cf with
  | core.ops.control_flow.ControlFlow.Continue y =>
    let (a,g2,s2) ← g1.try_edge ops x p y s1
    let branch ← core.result.Result.Insts.CoreOpsTry.branch a
    match branch with
    | core.ops.control_flow.ControlFlow.Continue _ => ok (.Ok (),w1,g2,s2)
    | core.ops.control_flow.ControlFlow.Break residual =>
      let failed ← core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual
        Unit (core.convert.FromSame storage.Stop) residual
      ok (failed,w1,g2,s2)
  | core.ops.control_flow.ControlFlow.Break residual =>
    let failed ← core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual
      Unit (core.convert.FromSame storage.Stop) residual
    ok (failed,w1,g1,s1)

theorem GraphHost.site_target (b : GraphHost host m live word entry pat edge bound)
    (stack : SiteStack host m live pair bound)
    (here : live state prior) (paid : Passed m prior)
    {w : SiteWalk} {g : GraphBuilder} (h : WInv E L ends root sel g0 w g)
    {x f : Usize} (hx : ∀ {w1 g1}, WInv E L ends root sel g0 w1 g1 →
      w1.after = w.after → (∀ d y, AtR w.at d y → AtR w1.at d y) → x.val < g1.nodes.val) (hf : f.val < E.val.length)
    (p : eval.query.graph.SegPat) (space : g.nodes.val + 2 ≤ bound)
    (pats : g.pats.val.length < bound) (edges : g.edges.val.length < bound) :
    siteTarget (graphOps host) (plan.typing.Slot.Blanket _ host) w g f x p state ⦃ r =>
      siteResult m live prior
        (siteTarget Lemma_irEvalQueryGraphEdgeBuffer (Lemma_irPlanTypingSlot _) w g f x p ()) r ⦄ := by
  have max := b.room
  have count := h.count
  have st := h.stack_len
  unfold siteTarget siteResult
  obtain ⟨⟨a,t,u,next⟩,run,xs,fit,⟨h1,p1,same⟩ | ⟨reason,eq,stop,-⟩⟩ :=
    spec_imp_exists (b.site_node (g := g) stack here paid h.wf_at (by omega) (by omega) (by omega) f)
  case inr =>
    change a = .Err reason at eq
    subst a
    simp only [run,uncurry,bind_ok,core.result.Result.Insts.CoreOpsTry.branch,
      WorldId.from_err,spec_ok]
    exact WorldEnded.stopped paid fit stop rfl
  obtain ⟨⟨z,w1,g1,⟨⟩⟩,direct,y,eq,valid,_,hy,af,mono,_,_,_,ee,pe,-⟩ :=
    spec_imp_exists (node_of_spec h f hf ⟨by omega,by omega,by omega⟩)
  change z = .Ok y at eq
  subst z
  simp only at valid hy af mono ee pe
  simp only [direct,uncurry,bind_ok,ok.injEq,Prod.mk.injEq] at same
  obtain ⟨rfl,rfl,rfl⟩ := same
  simp only [run,direct,uncurry,bind_ok,core.result.Result.Insts.CoreOpsTry.branch]
  refine WorldEnded.after_writes fit paid ?_
  have ph : g1.pats.val.length < bound := by rwa [pe]
  have eh : g1.edges.val.length < bound := by rwa [ee]
  have px := hx valid af mono
  obtain ⟨⟨added,dest⟩,ed,-⟩ := spec_imp_exists
    (edge_raw_spec valid.tables px hy p (by omega) (by omega))
  obtain ⟨⟨answer,out,last⟩,link,ys,oky,⟨h2,p2,same⟩ | ⟨reason,eq,stop,-⟩⟩ :=
    spec_imp_exists (b.link h1 p1 valid.tables ph eh px hy p)
  case inr =>
    change answer = .Err reason at eq
    subst answer
    simp only [link,uncurry,bind_ok,WorldId.from_err,spec_ok]
    exact WorldEnded.stopped p1 oky stop rfl
  simp only [ed,uncurry,bind_ok,ok.injEq,Prod.mk.injEq] at same
  obtain ⟨rfl,rfl⟩ := same
  simp only [link,direct_edge_call ed,uncurry,bind_ok,spec_ok]
  exact WorldEnded.granted oky h2 p2 rfl

end Lemma.Ir.Execution
