module
public import Proofs.Query.SiteWalkHost

import all Aeneas.Data.List.List
import all Aeneas.Std.Core.Core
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

open Lemma.Machine

private theorem site_room {i : Usize} (small : i.val ≤ heapRoom) :
    storage.room i = ok (.Ok ()) := by
  obtain ⟨answer,call,h⟩ := spec_imp_exists (room_spec i)
  cases answer with
  | Ok u => exact call
  | Err reason => exact absurd small (Nat.not_le.mpr h.2)

set_option maxHeartbeats 1500000 in
/-- A node removed from the stack pays for one row. Each new destination
consumes one unused definition and adds exactly one new stack entry. -/
theorem GraphHost.site_run (b : GraphHost host m live word entry pat edge bound)
    (stack : SiteStack host m live pair bound)
    (small : bound ≤ heapRoom) (max : bound + 8 ≤ Usize.max / 2)
    {ctx : context.Ctx} {P : Program} (hp : ProgramRep ctx.program P)
    (ht : TablesRep ctx.program ctx.annotations ctx.tables)
    (hsel : ∀ d l, sel d l ↔ (ends = .All ∨ HasFallback P d l))
    {en : Nat} (hen : en ≤ Usize.max / 32) (rows : ∀ v ∈ E.val, v.val.length ≤ en ∧
      ∀ e ∈ v.val, e.2.val < E.val.length ∧ ∀ k, e.1 ≠ .Position k)
    (hL : L.val.length = E.val.length) (h0 : 0 < g0.nodes.val) (hr : root < E.val.length) :
    ∀ (n : Nat) (w : SiteWalk) (g : GraphBuilder),
      w.stack.val.length + E.val.length = n + w.at.entries.val.length →
      WInv E L ends root sel g0 w g →
      g.nodes.val + 3*en*n + 1 ≤ bound → g.edges.val.length + 3*en*n ≤ bound →
      g.pats.val.length + 3*en*n ≤ bound →
      ∀ {state prior}, live state prior → Passed m prior →
      w.try_run_loop (graphOps host) (plan.typing.Slot.Blanket _ host)
        ctx.program ctx.annotations ctx.tables ctx.request g state ⦃ r =>
        siteResult m live prior (w.try_run_loop Lemma_irEvalQueryGraphEdgeBuffer
          (Lemma_irPlanTypingSlot _) ctx.program ctx.annotations ctx.tables ctx.request g ()) r ⦄ := by
  intro n
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    intro w g budget h ns es ps state prior here paid
    unfold siteResult SiteWalk.try_run_loop
    conv in (loop _ (w,g,())) => rw [loop.eq_1]
    rw [loop.eq_1]
    simp only [SiteWalk.try_run_loop.body,alloc.vec.Vec.is_empty,bind_ok]
    by_cases empty : w.stack.length = 0
    · simp only [empty,decide_true,↓reduceIte,uncurry,bind_ok,spec_ok]
      exact .granted (writes := []) (by simp [Addressable]) (by simpa) (by simpa) rfl
    have hn : 0 < w.stack.val.length := Nat.pos_of_ne_zero empty
    have count := h.at_le
    obtain _ | n := n
    · omega
    rw [Nat.mul_succ] at ns es ps
    have rn : g.nodes.val ≤ heapRoom := by omega
    have re : g.edges.val.length ≤ heapRoom := by omega
    have rp : g.pats.val.length ≤ heapRoom := by omega
    have re' : (alloc.vec.Vec.len g.edges).val ≤ heapRoom := by simpa using re
    have rp' : (alloc.vec.Vec.len g.pats).val ≤ heapRoom := by simpa using rp
    simp only [empty,decide_false,Bool.false_eq_true,↓reduceIte,site_room rn,site_room re',
      site_room rp',bind_ok,core.result.Result.Insts.CoreOpsTry.branch]
    obtain ⟨i,hi,hiv⟩ := usize_sub_ok (x := alloc.vec.Vec.len w.stack) (y := 1#usize)
      (by simp; omega)
    have hiv' : i.val = w.stack.val.length - 1 := by simpa using hiv
    obtain ⟨⟨d,x⟩,top,split⟩ := stack_split' hn
    rw [← hiv'] at top
    obtain ⟨st,resize,sv⟩ := spec_imp_exists
      (alloc.vec.Vec.resize_spec (BuiltinClone (Usize × Usize)) w.stack i (0#usize,0#usize)
        (meas_builtin_clone _ _))
    have take : st.val = w.stack.val.take (w.stack.val.length - 1) := by
      rw [sv,hiv']
      simp [List.resize, Nat.sub_eq_zero_of_le (show w.stack.val.length - 1 ≤ w.stack.val.length by omega)]
    have pop := h.pop take
    have hd : NodeOf root (AtR w.at) d.val x.val := h.stack_node (d,x) (by rw [split]; simp)
    obtain ⟨v,hv⟩ : ∃ v, E.val[d.val]? = some v :=
      ⟨_,List.getElem?_eq_getElem (h.def_lt hr hd)⟩
    obtain ⟨len,ev⟩ := rows v (List.mem_of_getElem? hv)
    simp only [hi,vec_index_ok top,resize,bind_ok,uncurry]
    obtain ⟨⟨a,t,u,k⟩,run,xs,fit,⟨h1,p1,same⟩ | ⟨reason,eq,stop,-⟩⟩ :=
      spec_imp_exists (b.site_scan (x := x) stack max hp ht hsel hL h0 hv ev
        v.val.length _ g 0#usize (by simp) pop hd (by omega) (by omega) (by omega) here paid)
    case inr =>
      change a = .Err reason at eq
      subst a
      simp only [SiteWalk.try_walk,run,uncurry,bind_ok,WorldId.from_err,spec_ok]
      exact WorldEnded.stopped paid fit stop rfl
    obtain ⟨⟨r2,w2,g2,⟨⟩⟩,direct,eq,valid,_,_,hn2,he2,hp2,bal⟩ :=
      spec_imp_exists (walk_spec hp ht hsel hen rows hL h0 hr pop hd ⟨rn,re,rp⟩)
    simp only at valid hn2 he2 hp2 bal
    change r2 = .Ok () at eq
    subst r2
    unfold SiteWalk.try_walk at direct ⊢
    simp only [direct,uncurry,bind_ok,ok.injEq,Prod.mk.injEq] at same
    obtain ⟨rfl,rfl,rfl⟩ := same
    simp only [run,direct,uncurry,bind_ok]
    have stlen : st.val.length = w.stack.val.length - 1 := by rw [take,List.length_take]; omega
    refine WorldEnded.after_writes fit paid ?_
    simpa only [siteResult, SiteWalk.try_run_loop, SiteWalk.try_run_loop.body,
      alloc.vec.Vec.is_empty, core.result.Result.Insts.CoreOpsTry.branch, SiteWalk.try_walk,
      bind_ok, uncurry] using ih n (by omega) w2 g2 (by omega) valid (by omega) (by omega) (by omega) h1 p1

end Lemma.Ir.Execution
