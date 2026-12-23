module

public import Proofs.Query.GlobalMergeChecked

@[expose] public section

open Aeneas Aeneas.Std Result WP Lemma.Proofs Lemma.Link Lemma.Link.HeapSpec

namespace Lemma.Ir.Execution

open PlanRoom Lemma.eval eval.query.table eval.query.world QueryTable WorldEnsure Globals
open QueryWorld (slice_index_usize_ok)

variable {M : Type} {host : storage.Storage M} {m : Machine} {live : M → List Event → Prop}
    {word entry place flag record slot : Usize} {bound : Nat} {ps : List Place}

open plan.occurrences.Direct.Insts

/-- Write each initial mark before the first merge it controls. Empty sets
    contribute a false mark without consuming any read slots. -/
theorem RecordHost.own_places {state : M} {prior : List Event}
    (b : RecordHost host m live word entry place flag record slot)
    (layout : RecordLayout m place flag record slot bound)
    (here : live state prior) (paid : Passed m prior)
    (own : Slice IdSet) (out : IdSet) (wanted : alloc.vec.Vec Bool) (i : Usize)
    (reads : ∀ s ∈ own.val, ReadsOk ps s)
    (space : wanted.val.length + (own.val.length - i.val) ≤ bound)
    (kept : ReadsOk ps out) (small : 2 * ps.length ≤ bound) (limit : ps.length ≤ heapRoom + 1) :
    try_own_reads_loop (table.IndexBuffer.Blanket host) (plan.typing.Slot.Blanket _ host)
        own out state wanted i ⦃ r =>
      WorldEnded m live prior id (do
        let (res,dst,_) ← try_own_reads_loop directIds (Lemma_irPlanTypingSlot _)
          own out () wanted i
        ok (res,dst)) r ⦄ := by
  unfold try_own_reads_loop
  rw [loop.eq_1]
  conv in (loop _ (out,(),wanted,i)) => rw [loop.eq_1]
  simp only [try_own_reads_loop.body]
  by_cases lt : i < Slice.len own
  case neg =>
    simp only [lt,ite_false,bind_ok,uncurry,spec_ok]
    exact .granted (writes := []) (by simp [Addressable]) (by simpa using here)
      (by simpa using paid) rfl
  have hi : i.val < own.val.length := by simpa using lt
  obtain ⟨s,pick⟩ : ∃ s, own.val[i.val]? = some s := ⟨_,List.getElem?_eq_getElem hi⟩
  have okSet := reads s (List.mem_of_getElem? pick)
  obtain ⟨empty,test,-⟩ := spec_imp_exists okSet.places.is_empty
  obtain ⟨xs,cx,mid,result⟩ := SlotsAt.write_bounded b.flags b.width here paid (v := wanted)
    (¬ empty) (by omega) layout.room layout.flags
  simp only [lt,ite_true,slice_index_usize_ok _ _ pick,bind_ok,test]
  rcases result with ⟨marks,store,push,active,pass⟩ | ⟨reason,store,stop⟩
  case inr =>
    simp only [store,uncurry,bind_ok,core.result.Result.Insts.CoreOpsTry.branch,
      WorldId.from_err,spec_ok]
    exact .stopped paid cx stop rfl
  obtain ⟨ys,cy,next,merged⟩ := b.merge_reads layout active pass kept okSet small limit
  simp only [store,uncurry,bind_ok,core.result.Result.Insts.CoreOpsTry.branch,
    Lemma_irPlanTypingSlot.store,push]
  rcases merged with ⟨changed,dst,call,alive,passing,direct,valid⟩ | ⟨reason,dst,call,stop⟩
  case inr =>
    simp only [call,uncurry,bind_ok,
      WorldId.from_err,spec_ok]
    exact WorldEnded.prepend (.stopped pass cy stop rfl) cx paid
  have size := own.property
  obtain ⟨j,inc,step⟩ := usize_add_ok (x := i) (y := 1#usize) (by simp; omega)
  have hj : j.val = i.val + 1 := by simpa using step
  obtain ⟨v,run,len⟩ := gv_push_ok wanted (¬ empty) (by have := layout.room; omega)
  rw [push,ok.injEq] at run
  cases run
  have length := congrArg List.length len
  rw [List.length_append,List.length_singleton] at length
  simp only [call,direct,uncurry,bind_ok,inc]
  refine spec_mono (b.own_places layout alive passing own dst marks j reads
    (by omega) valid small limit) ?_
  exact fun _ h => WorldEnded.prepend (WorldEnded.prepend h cy pass) cx paid
termination_by own.val.length - i.val
decreasing_by omega

end Lemma.Ir.Execution
