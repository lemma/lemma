module
public import Proofs.Query.FollowAt

@[expose] public section

open Aeneas Aeneas.Std Result WP Lemma.Proofs Lemma.Link Lemma.Link.HeapSpec
open Lemma.plan.occurrences.Direct.Insts

namespace Lemma.Size

open Lemma.eval Lemma.Ir Lemma.Ir.Execution PlanRoom WorldEnsure QueryDepthW

theorem PathIn.depth {h : heap.Heap} {k : Key} {p n : Nat}
    (path : PathIn h.cells.val n p) (rep : PathRep h p k) : k.length ≤ n := by
  induction path generalizing k with
  | nil get =>
    cases rep with
    | nil => exact Nat.zero_le _
    | push other _ _ => rw [get] at other; cases other
  | push get _ ih =>
    cases rep with
    | nil => exact Nat.zero_le _
    | push other prev _ =>
      rw [get] at other
      cases other
      simpa using Nat.succ_le_succ (ih prev)

theorem Held.named_depth {C : Caps} {ctx : context.Ctx}
    {wd : eval.query.world.World} {h : heap.Heap} (hw : Held C ctx wd h)
    {rv : ReqVal} {id : Usize} (supply : Supplied wd.ctx.request id)
    (rep : ReqValRep wd.ctx.request.values.val h id.val rv) (fit : ReqStepRoom rv) :
    rv.factorsRead.length ≤ C.units ∧ ∀ f ∈ rv.factorsRead, f.1.length ≤ C.path := by
  obtain ⟨_,call,xs,rfl,meaning⟩ := spec_imp_exists (named_spec wd.ctx rep fit)
  have size := hw.named
  rw [← hw.same] at size
  obtain ⟨ys,e,len,paths⟩ := post_iff.mp (size id supply) _ call
  cases e
  refine ⟨meaning.length_eq ▸ len,?_⟩
  intro f mem
  obtain ⟨x,hx,hf⟩ := TS.forall₂_mem_right meaning f mem
  exact (paths x hx).depth hf.1

end Lemma.Size
