module
public import Proofs.Query.SiteNodeHost
public import Proofs.Query.SiteLink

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

/-- Selecting a terminal pays first for the end node, then for the edge.
A skipped label consumes no storage. -/
theorem GraphHost.site_end (b : GraphHost host m live word entry pat edge bound)
    (here : live state prior) (paid : Passed m prior)
    {ctx : context.Ctx} {P : Program} (hp : ProgramRep ctx.program P)
    (ht : TablesRep ctx.program ctx.annotations ctx.tables)
    {w : SiteWalk} {g : GraphBuilder} (h : WInv E L ends root sel g0 w g)
    {x d : Usize} (h0 : 0 < g0.nodes.val) (hd : NodeOf root (AtR w.at) d.val x.val) (l : Usize)
    (space : g.nodes.val + 2 ≤ bound) (pats : g.pats.val.length < bound)
    (edges : g.edges.val.length < bound) :
    w.try_site_end (graphOps host) ctx g d x l state ⦃ r =>
      WorldEnded m live prior id
        (do let (a,t,_) ← w.try_site_end Lemma_irEvalQueryGraphEdgeBuffer ctx g d x l ()
            ok (a,t)) r ⦄ := by
  have max := b.room
  obtain ⟨test,check,-⟩ := spec_imp_exists (has_fallback_spec hp ht d l)
  have hits : ∃ es, IdSetRep g.ends es ∧ es.length < bound := by
    have rep := h.ends_rep
    unfold EndsRep at rep
    cases eq : g.last <;> rw [eq] at rep
    · exact ⟨[],rep,by simp; omega⟩
    · exact ⟨_,rep.2,by simp; omega⟩
  obtain ⟨es,rep,few⟩ := hits
  obtain ⟨⟨y,dst⟩,direct,valid,_,hy,_,_,_,sameEdges,samePats⟩ :=
    spec_imp_exists (end_walk_spec h (by omega))
  simp only at valid hy sameEdges samePats
  have terminal := direct_builder_result (call := g.try_end_node Lemma_irEvalTableIndexBuffer ()) direct
  have px := valid.node_lt h0 hd
  unfold SiteWalk.try_site_end
  simp only [ends_eq_all',bind_ok]
  cases isAllE w.ends
  case' false =>
    simp only [Bool.false_eq_true,↓reduceIte,check,bind_ok]
    cases test
    case false =>
      simp only [Bool.false_eq_true,↓reduceIte,uncurry,bind_ok,spec_ok]
      exact WorldEnded.granted (writes := []) (by simp [Addressable])
        (by simpa using here) (by simpa using paid) rfl
  all_goals
    simp only [↓reduceIte]
    obtain ⟨⟨a,t,u⟩,run,xs,fit,⟨h1,p1,same⟩ | ⟨reason,eq,stop,-⟩⟩ :=
      spec_imp_exists (b.terminal here paid rep few (by omega))
    case inr =>
      change a = .Err reason at eq
      subst a
      simp only [run,uncurry,bind_ok,core.result.Result.Insts.CoreOpsTry.branch,
        WorldId.from_err,spec_ok]
      exact WorldEnded.stopped paid fit stop rfl
    simp only [direct,uncurry,bind_ok,ok.injEq,Prod.mk.injEq] at same
    obtain ⟨rfl,rfl⟩ := same
    simp only [run,terminal,uncurry,bind_ok,core.result.Result.Insts.CoreOpsTry.branch]
    refine WorldEnded.after_writes fit paid ?_
    have pe : dst.pats.val.length < bound := by rwa [samePats]
    have ee : dst.edges.val.length < bound := by rwa [sameEdges]
    obtain ⟨⟨added,dest⟩,ed,-⟩ := spec_imp_exists
      (edge_raw_spec valid.tables px hy (.Label l) (by omega) (by omega))
    obtain ⟨⟨answer,out,next⟩,link,ys,oky,⟨h2,p2,same⟩ | ⟨reason,eq,stop,-⟩⟩ :=
      spec_imp_exists (b.link h1 p1 valid.tables pe ee px hy (.Label l))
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
