module
public import Proofs.Query.SiteLinkHost
public import Proofs.Query.SiteWalk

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

/-- Reserve room for the remaining row, counting at most three insertions
per site. A row outside the target closure does not allocate. -/
theorem GraphHost.site_scan (b : GraphHost host m live word entry pat edge bound)
    (stack : SiteStack host m live pair bound) (max : bound + 8 ≤ Usize.max / 2)
    {ctx : context.Ctx} {P : Program} (hp : ProgramRep ctx.program P)
    (ht : TablesRep ctx.program ctx.annotations ctx.tables)
    (hsel : ∀ d l, sel d l ↔ (ends = .All ∨ HasFallback P d l))
    (hL : L.val.length = E.val.length) (h0 : 0 < g0.nodes.val)
    {d x : Usize} {v : alloc.vec.Vec (eval.heap.Seg × Usize)} (hv : E.val[d.val]? = some v)
    (rows : ∀ e ∈ v.val, e.2.val < E.val.length ∧ ∀ k, e.1 ≠ .Position k) :
    ∀ (n : Nat) (w : SiteWalk) (g : GraphBuilder) (j : Usize),
      j.val + n = v.val.length → WInv E L ends root sel g0 w g →
      NodeOf root (AtR w.at) d.val x.val →
      g.nodes.val + 3*n + 1 ≤ bound → g.edges.val.length + 3*n ≤ bound →
      g.pats.val.length + 3*n ≤ bound →
      ∀ {state prior}, live state prior → Passed m prior →
      w.try_walk_loop (graphOps host) (plan.typing.Slot.Blanket _ host)
        ctx.program ctx.annotations ctx.tables ctx.request g d x state j ⦃ r =>
        siteResult m live prior (w.try_walk_loop Lemma_irEvalQueryGraphEdgeBuffer
          (Lemma_irPlanTypingSlot _) ctx.program ctx.annotations ctx.tables ctx.request g d x () j) r ⦄ := by
  intro n
  induction n with
  | zero =>
    intro w g j len h hd ns es ps state prior here paid
    unfold siteResult SiteWalk.try_walk_loop
    conv in (loop _ (w,g,(),j)) => rw [loop.eq_1]
    rw [loop.eq_1]
    have stop : ¬ j < alloc.vec.Vec.len v := by simpa using
      (show ¬ j.val < v.val.length by omega)
    have hwv : w.edges.val[d.val]? = some v := by rw [h.edges]; exact hv
    simp only [SiteWalk.try_walk_loop.body,vec_index_ok hwv,stop,↓reduceIte,uncurry,bind_ok,spec_ok]
    exact .granted (writes := []) (by simp [Addressable]) (by simpa) (by simpa) rfl
  | succ n ih =>
    intro w g j len h hd ns es ps state prior here paid
    unfold siteResult SiteWalk.try_walk_loop
    conv in (loop _ (w,g,(),j)) => rw [loop.eq_1]
    rw [loop.eq_1]
    have hj : j.val < v.val.length := by omega
    have more : j < alloc.vec.Vec.len v := by simpa using hj
    have hwv : w.edges.val[d.val]? = some v := by rw [h.edges]; exact hv
    obtain ⟨⟨seg,f⟩,hsf⟩ : ∃ e, v.val[j.val]? = some e := ⟨_,List.getElem?_eq_getElem hj⟩
    have hmem : (seg,f) ∈ v.val := List.mem_of_getElem? hsf
    obtain ⟨hf,hnp⟩ := rows _ hmem
    simp only at hf hnp
    obtain ⟨flag,hflag⟩ : ∃ flag, L.val[f.val]? = some flag :=
      ⟨_,List.getElem?_eq_getElem (by rw [hL]; exact hf)⟩
    have found : w.leads.val[f.val]? = some flag := by rw [h.leads]; exact hflag
    obtain ⟨j1,inc,js⟩ := usize_add_ok (x := j) (y := 1#usize) (by scalar_tac)
    have next : j1.val = j.val + 1 := by rw [js]; simp
    simp only [SiteWalk.try_walk_loop.body,vec_index_ok hwv,more,↓reduceIte,vec_index_ok hsf,
      vec_index_ok found,bind_ok,uncurry]
    cases flag with
    | false =>
      simp only [Bool.false_eq_true,↓reduceIte,inc,bind_ok]
      exact ih w g j1 (by omega) h hd (by omega) (by omega) (by omega) here paid
    | true =>
      simp only [ite_true]
      obtain ⟨⟨a,t,u,k⟩,run,xs,fit,⟨h1,p1,same⟩ | ⟨reason,eq,stop,-⟩⟩ :=
        spec_imp_exists (b.site_link stack here paid hp ht hsel h h0 hv hd hmem hf hnp hflag
          (by omega) (by omega) (by omega))
      case inr =>
        change a = .Err reason at eq
        subst a
        simp only [run,uncurry,bind_ok,core.result.Result.Insts.CoreOpsTry.branch,
          WorldId.from_err,spec_ok]
        exact WorldEnded.stopped paid fit stop rfl
      obtain ⟨⟨r1,w1,g1,⟨⟩⟩,direct,eq,valid,grows,_,hn,he,hp1,-⟩ :=
        spec_imp_exists (site_link_spec hp ht hsel h h0 hv hd hmem hf hnp hflag
          ⟨by omega,by omega,by omega⟩)
      change r1 = .Ok () at eq
      subst r1
      simp only at hn he hp1 valid grows
      simp only [direct,uncurry,bind_ok,ok.injEq,Prod.mk.injEq] at same
      obtain ⟨rfl,rfl,rfl⟩ := same
      simp only [run,direct,uncurry,bind_ok,core.result.Result.Insts.CoreOpsTry.branch,inc]
      refine WorldEnded.after_writes fit paid ?_
      exact ih w1 g1 j1 (by omega) valid (nodeOf_mono grows.ats hd)
        (by omega) (by omega) (by omega) h1 p1

end Lemma.Ir.Execution
