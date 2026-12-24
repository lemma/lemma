module
public import Proofs.Query.SiteTargetHost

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

set_option maxHeartbeats 1500000 in
theorem GraphHost.site_link (b : GraphHost host m live word entry pat edge bound)
    (stack : SiteStack host m live pair bound)
    (here : live state prior) (paid : Passed m prior)
    {ctx : context.Ctx} {P : Program} (hp : ProgramRep ctx.program P)
    (ht : TablesRep ctx.program ctx.annotations ctx.tables)
    (hsel : ∀ d l, sel d l ↔ (ends = .All ∨ HasFallback P d l))
    {w : SiteWalk} {g : GraphBuilder} (h : WInv E L ends root sel g0 w g)
    (h0 : 0 < g0.nodes.val) {d x f : Usize}
    {v : alloc.vec.Vec (eval.heap.Seg × Usize)} (hv : E.val[d.val]? = some v)
    (hd : NodeOf root (AtR w.at) d.val x.val)
    {seg : eval.heap.Seg} (hmem : (seg,f) ∈ v.val) (hf : f.val < E.val.length)
    (hnp : ∀ k, seg ≠ .Position k) (hLd : LdR L f.val)
    (space : g.nodes.val + 4 ≤ bound) (pats : g.pats.val.length + 3 ≤ bound)
    (edges : g.edges.val.length + 3 ≤ bound) :
    w.try_link (graphOps host) (plan.typing.Slot.Blanket _ host) ctx g d x (seg,f) state ⦃ r =>
      siteResult m live prior
        (w.try_link Lemma_irEvalQueryGraphEdgeBuffer (Lemma_irPlanTypingSlot _)
          ctx g d x (seg,f) ()) r ⦄ := by
  have max := b.room
  unfold SiteWalk.try_link
  cases seg with
  | Position k => exact absurd rfl (hnp k)
  | Application nm =>
    exact b.site_target (x := x) stack here paid h
      (fun h1 _ mono => h1.node_lt h0 (nodeOf_mono mono hd)) hf (.Application nm)
      (by omega) (by omega) (by omega)
  | Label l =>
    have hEd : EdR E d.val (.label l.val) f.val :=
      ⟨v,hv,_,hmem,rfl,Or.inr ⟨l,rfl,rfl⟩⟩
    unfold siteResult
    obtain ⟨⟨a,t,u⟩,run,xs,fit,⟨h1,p1,same⟩ | ⟨reason,eq,stop,-⟩⟩ :=
      spec_imp_exists (b.site_end here paid hp ht h h0 hd l (by omega) (by omega) (by omega))
    case inr =>
      change a = .Err reason at eq
      subst a
      simp only [run,uncurry,bind_ok,core.result.Result.Insts.CoreOpsTry.branch,
        WorldId.from_err,spec_ok]
      exact WorldEnded.stopped paid fit stop rfl
    obtain ⟨⟨r4,g4,⟨⟩⟩,direct,eq,h4,hg4,hsel4,hn4,he4,hp4⟩ :=
      spec_imp_exists (end_edge_walk_spec h h0 hd hEd hLd hp ht hsel
        ⟨by omega,by omega,by omega⟩)
    change r4 = .Ok () at eq
    subst r4
    dsimp only at h4 hg4 hsel4 hn4 he4 hp4
    simp only [direct,uncurry,bind_ok,ok.injEq,Prod.mk.injEq] at same
    obtain ⟨rfl,rfl⟩ := same
    simp only [run,direct,uncurry,bind_ok,core.result.Result.Insts.CoreOpsTry.branch]
    refine WorldEnded.after_writes fit paid ?_
    have count := h4.count
    obtain ⟨⟨a,t,v5,u⟩,run5,ys,fit5,⟨h2,p2,same⟩ | ⟨reason,eq,stop,-⟩⟩ :=
      spec_imp_exists (b.site_label (g := g4) h1 p1 h4.wf_af (by omega) (by omega) x l)
    case inr =>
      change a = .Err reason at eq
      subst a
      simp only [run5,uncurry,bind_ok,WorldId.from_err,spec_ok]
      exact WorldEnded.stopped p1 fit5 stop rfl
    obtain ⟨⟨r5,kt,g5,⟨⟩⟩,direct5,a1,eq,h5,_,haf5,_,hn5,he5,hp5⟩ :=
      spec_imp_exists (site_label_spec h4 hg4 hsel4 hn4 he4 hp4 (by omega))
    change r5 = .Ok a1 at eq
    subst r5
    dsimp only at h5 haf5 hn5 he5 hp5
    simp only [direct5,uncurry,bind_ok,ok.injEq,Prod.mk.injEq] at same
    obtain ⟨rfl,rfl,rfl⟩ := same
    simp only [run5,direct5,uncurry,bind_ok]
    refine WorldEnded.after_writes fit5 p1 ?_
    have hd5 : NodeOf root (AtR ({w with after := kt} : SiteWalk).at) d.val x.val := hd
    have hx := h5.node_lt h0 hd5
    have ha := (h5.af_lt _ _ _ haf5).2
    obtain ⟨⟨ad,g6⟩,ed,h6,_,_,hn6,_,he6,hp6⟩ := spec_imp_exists
      (edge_walk_spec h5 (x := x) (y := a1) hx ha (.Label l)
        (Or.inl ⟨d.val,hd5,Or.inr ⟨l.val,f.val,hEd,hLd,rfl,Or.inr haf5⟩⟩)
        ⟨by omega,by omega⟩)
    simp only at h6 hn6 he6 hp6
    obtain ⟨⟨answer,out,last⟩,link,zs,okz,⟨h3,p3,same⟩ | ⟨reason,eq,stop,-⟩⟩ :=
      spec_imp_exists (b.link (x := x) (y := a1) h2 p2 h5.tables (by omega) (by omega) hx ha (.Label l))
    case inr =>
      change answer = .Err reason at eq
      subst answer
      simp only [link,uncurry,bind_ok,WorldId.from_err,spec_ok]
      exact WorldEnded.stopped p2 okz stop rfl
    simp only [ed,uncurry,bind_ok,ok.injEq,Prod.mk.injEq] at same
    obtain ⟨rfl,rfl⟩ := same
    simp only [link,direct_edge_call ed,uncurry,bind_ok]
    refine WorldEnded.after_writes okz p2 ?_
    exact b.site_target (x := a1) stack h3 p3 h6
      (fun valid af _ => (valid.af_lt _ _ _ (by rw [af]; exact haf5)).2)
      hf .AnyPosition (by rw [hn6]; omega) (by omega) (by omega)

end Lemma.Ir.Execution
