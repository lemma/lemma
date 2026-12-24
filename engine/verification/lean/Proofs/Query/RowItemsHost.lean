module
public import Proofs.Query.GraphRowKeys
public import Proofs.Query.GraphAfter

@[expose] public section

open Aeneas Aeneas.Std Result WP Lemma.Proofs Lemma.Link

namespace Lemma.Ir.Execution

open PlanRoom Lemma.eval PathsSpec QueryGraph HeapSpec QueryTable
open query.table plan.occurrences.Direct.Insts

variable {M : Type} {host : storage.Storage M} {m : Machine} {live : M → List Event → Prop}
    {word entry pat edge stride : Usize} {bound : Nat}

theorem GraphHost.word_bytes (b : GraphHost host m live word entry pat edge bound) :
    bound * word.val < 2 ^ (m.bits - 1) := by
  have size := Nat.mul_le_mul_left bound b.merge.wordSize
  have := b.cells
  omega

/-- Each child is pushed in reverse order. A denial retains all earlier pushes,
including grants from the parent and from previous siblings. -/
theorem GraphHost.row_items (b : GraphHost host m live word entry pat edge bound)
    (items : Slice Usize) :
    ∀ n : Nat, ∀ (stack : alloc.vec.Vec Usize) (i : Usize), i.val = n →
    n ≤ items.val.length → stack.val.length + n ≤ bound →
    ∀ {state : M} {prior : List Event}, live state prior → Passed m prior →
    query.graph.try_push_items_back_loop (plan.typing.Slot.Blanket _ host)
      stack items state i ⦃ r => WorldEnded m live prior id
        (do let (a,t,_) ← query.graph.try_push_items_back_loop (Lemma_irPlanTypingSlot _)
              stack items () i
            ok (a,t)) r ⦄ := by
  intro n
  induction n with
  | zero =>
    intro stack i hi len size state prior here paid
    unfold query.graph.try_push_items_back_loop
    conv in (loop _ (stack,(),i)) => rw [loop.eq_1]
    rw [loop.eq_1]
    have stop : ¬ i > 0#usize := by scalar_tac
    simp only [uncurry,query.graph.try_push_items_back_loop.body,stop,↓reduceIte,bind_ok,spec_ok]
    exact .granted (writes := []) (by simp [Addressable]) (by simpa) (by simpa) rfl
  | succ n ih =>
    intro stack i hi len size state prior here paid
    unfold query.graph.try_push_items_back_loop
    conv in (loop _ (stack,(),i)) => rw [loop.eq_1]
    rw [loop.eq_1]
    have pos : i > 0#usize := by scalar_tac
    obtain ⟨j,sub,js⟩ := usize_sub_ok (x := i) (y := 1#usize) (by scalar_tac)
    have jn : j.val = n := by rw [js,hi]; simp
    obtain ⟨x,get⟩ : ∃ x, items.val[j.val]? = some x :=
      ⟨_,List.getElem?_eq_getElem (by omega)⟩
    obtain ⟨r,check,-⟩ := spec_imp_exists (Lemma.Machine.room_spec stack.len)
    simp only [query.graph.try_push_items_back_loop.body,pos,↓reduceIte,sub,bind_ok,check]
    cases r with
    | Err reason =>
      simp only [core.result.Result.Insts.CoreOpsTry.branch,bind_ok,WorldId.from_err,uncurry,spec_ok]
      exact .granted (writes := []) (by simp [Addressable]) (by simpa) (by simpa) rfl
    | Ok val =>
      simp only [core.result.Result.Insts.CoreOpsTry.branch,bind_ok,HeapSpec.slice_index_ok get]
      obtain ⟨xs,fit,z,⟨saved,store,push,h1,p1⟩ | ⟨reason,store,stop⟩⟩ :=
        SlotsAt.write_bounded b.merge.ids b.width here paid (v := stack) x (by omega) b.room b.word_bytes
      case inr =>
        simp only [store,uncurry,bind_ok,WorldId.from_err,spec_ok]
        exact WorldEnded.stopped paid fit stop rfl
      simp only [store,Lemma_irPlanTypingSlot.store,push,uncurry,bind_ok]
      refine WorldEnded.after_writes fit paid ?_
      have room := b.room
      obtain ⟨w,save,wv⟩ := spec_imp_exists (alloc.vec.Vec.push_spec stack x (by omega))
      rw [push,ok.injEq] at save
      subst w
      exact ih saved j jn (by omega) (by rw [wv,List.length_append,List.length_singleton]; omega) h1 p1

end Lemma.Ir.Execution
