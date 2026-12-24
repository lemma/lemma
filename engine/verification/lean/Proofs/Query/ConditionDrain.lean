module
public import Proofs.Query.ConditionNotify

import all Aeneas.Data.List.List
import all Aeneas.Std.Core.Core
@[expose] public section

open Aeneas Aeneas.Std Result WP Lemma.Proofs Lemma.Link Lemma.Link.HeapSpec

namespace Lemma.Ir.Execution.Conditions

open Lemma.eval query.conditions PatternWitness.Work

variable [DecidableEq Place] {places : List Place} {users : Rows}
  {rows : Slice (alloc.vec.Vec Usize)} {needs : Place → Option (List Place)} {slack : Place → Nat}

def RowsRep (places : List Place) (rows : Slice (alloc.vec.Vec Usize)) (users : Rows) :=
  ∀ (i : Nat) x, places[i]? = some x → ∃ row : alloc.vec.Vec Usize,
    rows.val[i]? = some row ∧ Row places row.val (users x)

def ResultOf (places done : List Place) (cells : alloc.vec.Vec Usize) :=
  ∃ left, Counters places cells.val left ∧ ∀ x, left x = 0 ↔ x ∈ done

theorem dispatch (unique : places.Nodup) (adj : RowsRep places rows users)
    (index : Indexed needs users places)
    (fuel : Nat) {done : List Place} {q : Queue} {cells waiting : alloc.vec.Vec Usize}
    (size : done.length + fuel = places.length)
    (valid : Valid needs slack places done q) (state : Rep places q cells.val waiting) :
    propagate_loop1 rows cells waiting ⦃ ResultOf places (drain users fuel q done) ⦄ := by
  obtain ⟨counts,stack⟩ := state
  obtain ⟨left,pending⟩ := q
  dsimp only at counts stack
  unfold propagate_loop1
  rw [loop.eq_1]
  dsimp only [uncurry]
  have empty : waiting.is_empty = ok (decide (waiting.length = 0)) := rfl
  rcases List.eq_nil_or_concat waiting.val with nil | ⟨ids,id,snoc⟩
  · have zero : waiting.length = 0 := by show waiting.val.length = 0; simp [nil]
    rw [nil,List.reverse_nil] at stack
    cases stack
    have finish : drain users fuel ⟨left,[]⟩ done = done := by cases fuel <;> rfl
    simp only [propagate_loop1.body,empty,zero,decide_true,↓reduceIte,bind_ok,spec_ok,finish]
    refine ⟨left,counts,fun x => ?_⟩
    have issued := valid.issued x
    simp only [List.count_nil,zero_add] at issued
    rw [← List.count_pos_iff]
    split at issued <;> omega
  rw [List.concat_eq_append] at snoc
  have nonempty : waiting.length ≠ 0 := by show waiting.val.length ≠ 0; simp [snoc]
  rw [snoc,List.reverse_append,List.reverse_singleton,List.singleton_append] at stack
  cases stack with
  | @cons _ x _ xs loc remaining =>
    obtain ⟨row,get,edges⟩ := adj _ x loc
    have capacity := valid.capacity.2
    rw [List.length_append] at capacity
    change (x :: xs).length + done.length ≤ _ at capacity
    rw [List.length_cons] at capacity
    cases fuel with
    | zero => omega
    | succ n =>
      have next := valid.advance index
      have space := next.capacity.2
      rw [List.length_append] at space
      obtain ⟨j,sub,eq⟩ := usize_sub_ok (x := waiting.len) (y := 1#usize)
        (by simp [alloc.vec.Vec.len,snoc])
      have jval : j.val = ids.length := by simp [alloc.vec.Vec.len,snoc] at eq; exact eq
      have top : waiting.val[j.val]? = some id := by simp [snoc,jval]
      obtain ⟨w,resize,contents⟩ := spec_imp_exists
        (alloc.vec.Vec.resize_spec core.clone.CloneUsize waiting j 0#usize (by rfl))
      have wval : w.val = ids := by rw [contents,snoc,jval]; simp [List.resize]
      simp only [propagate_loop1.body,empty,nonempty,decide_false,Bool.false_eq_true,↓reduceIte,
        bind_ok,sub,vec_index_ok top,resize,slice_index_ok get,alloc.vec.Vec.deref_mut,lift,uncurry,drain]
      rw [Std.bind_assoc]
      have rowRep : Row places ((alloc.vec.Vec.deref row).val.drop (0#usize).val) (users x) := by simpa only [deref_val,show (0#usize).val = 0 by rfl,List.drop_zero] using edges
      have rep : Rep places ⟨left,xs⟩ cells.slice.val w :=
        ⟨counts,by rw [wval]; exact remaining⟩
      refine spec_bind (row_scan (q := ⟨left,xs⟩) (cells := cells.slice) unique rowRep rep (by omega)) ?_
      rintro ⟨s,v⟩ updated
      simp only [bind_ok,uncurry]
      simpa only [propagate_loop1,propagate_loop1.body,alloc.vec.Vec.deref_mut,lift,bind_ok,uncurry] using
        (dispatch unique adj index n (by rw [List.length_cons]; omega) next updated)
termination_by fuel

end Lemma.Ir.Execution.Conditions
