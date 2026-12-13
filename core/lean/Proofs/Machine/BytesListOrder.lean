module
public import Proofs.Machine.BytesKeyMarks
public import Proofs.Machine.BytesKeyOrder

/-! The filter may skip pushes. Stable sorting builds an order over the common prefix and then copies the thunks in that order. -/

@[expose] public section

open Aeneas Aeneas.Std Result ControlFlow Lemma.Link.HeapSpec Lemma.Link Lemma.Proofs
open Lemma.eval.steps_lists Lemma.eval.steps Lemma.eval.lists

namespace Lemma.Machine.GlobalBytes

abbrev selectBody (h : eval.heap.Heap) (ts vs : Slice Usize) (z : RawCursor Usize) :=
  keep_loop.body h ts vs z.1 z.2

theorem selectedThunks {h ts vs out} (cap : ts.val.length ≤ 2^30)
    (call : keep h ts vs = ok out) :
    FilteredPositions (selectBody h ts vs) ts.val.length out := by
  refine filteredPositions (by omega) call ?_
  intro u i r body
  dsimp only [selectBody,keep_loop.body] at body
  split at body
  · split at body
    · obtain ⟨v,-,body⟩ := (bind_eq_ok ..).mp body
      obtain ⟨b,-,body⟩ := (bind_eq_ok ..).mp body
      obtain ⟨w,add,body⟩ := (bind_eq_ok ..).mp body
      obtain ⟨j,inc,body⟩ := (bind_eq_ok ..).mp body
      cases Result.ok_injective body
      refine ⟨by scalar_tac,by simpa using (usize_add_eq_ok.mp inc).2,?_⟩
      split at add
      · obtain ⟨x,-,push⟩ := (bind_eq_ok ..).mp add
        exact .inr ⟨x,push⟩
      exact .inl (Result.ok_injective add).symm
    cases Result.ok_injective body
    rfl
  cases Result.ok_injective body
  rfl

abbrev reorderBody (ts : Slice Usize) (n : Usize) (order : alloc.vec.Vec Usize) (z : RawCursor Usize) :=
  merge_sort_thunks_loop.body ts n order z.1 z.2

def OrderedThunks (h : eval.heap.Heap) (desc : Bool) (ts vs : Slice Usize) (out : alloc.vec.Vec Usize) :=
  sort_thunks h desc ts vs = ok out ∧ eval.orders.of_one_kind h vs = ok true ∧
  merge_sort_thunks h desc ts vs = ok out ∧ ∃ n keys order,
    n.val = min ts.val.length vs.val.length ∧ keys.val = vs.val.take n.val ∧
    OrderPath h desc keys order ∧
    CountedPushPath (reorderBody ts n order) n.val idBytes (alloc.vec.Vec.new _) out

theorem orderedThunks {h desc ts vs out} (cap : ts.val.length ≤ 2^30)
    (call : sort_thunks h desc ts vs = ok out) : OrderedThunks h desc ts vs out := by
  refine ⟨call,?_⟩
  unfold sort_thunks at call
  obtain ⟨b,test,call⟩ := (bind_eq_ok ..).mp call
  cases b with
  | false => simp [massert] at call
  | true =>
    simp only [massert,↓reduceIte,bind_ok] at call
    refine ⟨test,call,?_⟩
    unfold merge_sort_thunks at call
    obtain ⟨n,sel,call⟩ := (bind_eq_ok ..).mp call
    have size : n.val = min ts.val.length vs.val.length := by
      split at sel <;> cases Result.ok_injective sel <;> scalar_tac
    obtain ⟨keys,get,call⟩ := (bind_eq_ok ..).mp call
    have eq : keys.val = vs.val.take n.val := by
      simp only [core.slice.index.Slice.index,core.slice.index.SliceIndexRangeUsizeSlice.index] at get
      split at get
      · cases Result.ok_injective get
        simp [Slice.from_val,List.slice]
      simp at get
    obtain ⟨order,sort,run⟩ := (bind_eq_ok ..).mp call
    refine ⟨n,keys,order,size,eq,orderPath (by rw [eq,List.length_take]; omega) sort,
      pushPathOf (by simp; omega) (by decide) run ?_⟩
    intro u i r body
    dsimp only [reorderBody,merge_sort_thunks_loop.body] at body
    split at body
    · iterate 2 obtain ⟨x,-,body⟩ := (bind_eq_ok ..).mp body
      obtain ⟨w,push,body⟩ := (bind_eq_ok ..).mp body
      obtain ⟨j,inc,body⟩ := (bind_eq_ok ..).mp body
      cases Result.ok_injective body
      exact ⟨by scalar_tac,by simpa using (usize_add_eq_ok.mp inc).2,_,push⟩
    cases Result.ok_injective body
    exact ⟨by scalar_tac,rfl⟩

end Lemma.Machine.GlobalBytes
