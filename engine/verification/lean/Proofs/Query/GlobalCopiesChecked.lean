module

public import Proofs.Query.WalkFunding
public import Proofs.Query.RustWorldGlobalLeads

@[expose] public section

open Aeneas Aeneas.Std Result WP Lemma.Proofs Lemma.Link Lemma.Link.HeapSpec

namespace Lemma.Ir.Execution

open PlanRoom Lemma.eval eval.query.table eval.query.world QueryTable
open plan.occurrences.Direct.Insts
open QueryWorld (slice_index_usize_ok)

variable {M : Type} {host : storage.Storage M} {m : Machine} {live : M → List Event → Prop}
    {word entry place flag record slot stride pair way : Usize} {bound : Nat}

/-- Each child retains the ordered reads of its source. The copy and the
    destination grow separately, in that order, even for an existing child. -/
theorem WalkHost.copy_children {state : M} {prior : List Event}
    (b : WalkHost host m live word entry place flag record slot stride pair way)
    (layout : WalkLayout m place flag record slot stride pair way bound)
    (here : live state prior) (paid : Passed m prior)
    (add : Slice eval.query.world.Reached) (into : alloc.vec.Vec eval.query.world.Reached) (i : Usize)
    (reads : ∀ a ∈ add.val, a.reads.items.val.length ≤ bound)
    (space : into.val.length + (add.val.length - i.val) ≤ bound) :
    try_push_reached_loop (table.IndexBuffer.Blanket host)
      (plan.typing.Slot.Blanket _ host) into add state i ⦃ r =>
        WorldEnded m live prior id (do
          let (res,out,_) ← try_push_reached_loop directIds (Lemma_irPlanTypingSlot _)
            into add () i
          ok (res,out)) r ⦄ := by
  unfold try_push_reached_loop
  rw [loop.eq_1]
  conv in (loop _ (into,(),i)) => rw [loop.eq_1]
  simp only [try_push_reached_loop.body]
  by_cases lt : i < Slice.len add
  case neg =>
    simp only [lt,ite_false,bind_ok,uncurry,spec_ok]
    exact .granted (writes := []) (by simp [Addressable]) (by simpa using here)
      (by simpa using paid) rfl
  have hi : i.val < add.val.length := by simpa using lt
  obtain ⟨a,pick⟩ : ∃ a, add.val[i.val]? = some a := ⟨_,List.getElem?_eq_getElem hi⟩
  have small := reads a (List.mem_of_getElem? pick)
  obtain ⟨xs,bill,mid,copyResult⟩ := b.records.merge.decision_copy b.records.width
    here paid a.reads small layout.arrays.room
  have cx := bill.layout layout.arrays.cells layout.arrays.start
  rcases copyResult with ⟨s,copy,active,pass,direct⟩ | ⟨reason,copy,stop⟩
  case inr =>
    simp only [lt,ite_true,slice_index_usize_ok _ _ pick,copy,bind_ok,uncurry,
      core.result.Result.Insts.CoreOpsTry.branch,WorldId.from_err,spec_ok]
    exact .stopped paid cx stop rfl
  obtain ⟨ys,cy,next,storeResult⟩ := SlotsAt.write_bounded b.reached b.records.width active pass
    (v := into) { a with reads := s } (by omega) layout.arrays.room layout.reached
  rcases storeResult with ⟨v,store,push,active',pass'⟩ | ⟨reason,store,stop⟩
  case inr =>
    simp only [lt,ite_true,slice_index_usize_ok _ _ pick,copy,store,bind_ok,uncurry,
      core.result.Result.Insts.CoreOpsTry.branch,WorldId.from_err,spec_ok]
    exact WorldEnded.prepend (.stopped pass cy stop rfl) cx paid
  have size := add.property
  obtain ⟨j,inc,step⟩ := usize_add_ok (x := i) (y := 1#usize) (by simp; omega)
  have hj : j.val = i.val + 1 := by simpa using step
  obtain ⟨w,okPush,len⟩ := gv_push_ok into { a with reads := s } (by have := layout.arrays.room; omega)
  rw [push,ok.injEq] at okPush
  cases okPush
  have length := congrArg List.length len
  rw [List.length_append,List.length_singleton] at length
  simp only [lt,ite_true,slice_index_usize_ok _ _ pick,copy,direct,store,
    Lemma_irPlanTypingSlot.store,push,uncurry,bind_ok,core.result.Result.Insts.CoreOpsTry.branch,inc]
  refine spec_mono (b.copy_children layout active' pass' add v j reads (by omega)) ?_
  exact fun _ h => WorldEnded.prepend (WorldEnded.prepend h cy pass) cx paid
termination_by add.val.length - i.val
decreasing_by omega

end Lemma.Ir.Execution
