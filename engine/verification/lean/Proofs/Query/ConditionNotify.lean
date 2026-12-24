module
public import Proofs.Query.ConditionStart

@[expose] public section

open Aeneas Aeneas.Std Result WP Lemma.Proofs Lemma.Link Lemma.Link.HeapSpec

namespace Lemma.Ir.Execution.Conditions

open Lemma.eval query.conditions PatternWitness.Work

variable [DecidableEq Place] {places : List Place} {left : Place → Nat}
  {idx value : Usize} {cells : Slice Usize} {x : Place}

theorem Counters.decrement (unique : places.Nodup) (counter : Counters places cells.val left)
    (key : places[idx.val]? = some x) (next : value.val = left x - 1) :
    Slice.update cells idx value ⦃ r => Counters places r.val (Function.update left x (left x - 1)) ⦄ := by
  have limit := (List.getElem?_eq_some_iff.mp key).1
  have size := counter.size
  step with Slice.update_spec cells idx value (by simpa using show idx.val < cells.val.length by omega) as ⟨r,h⟩
  rw [h,Slice.set_val_eq]
  refine ⟨by simpa using size,?_⟩
  intro i v y get atPlace
  by_cases eq : idx.val = i
  · subst i
    rw [List.getElem?_set_self (by omega)] at get
    rw [key] at atPlace
    cases get
    cases atPlace
    simpa using next
  · have ne : y ≠ x := by
      intro same
      subst y
      exact eq ((List.Nodup.getElem?_inj limit unique).mp (key.trans atPlace.symm))
    rw [Function.update_of_ne ne]
    rw [List.getElem?_set_ne eq] at get
    exact counter.value _ _ _ get atPlace

theorem growing (ys : List Place) (q : Queue) :
    q.waiting.length ≤ (ys.foldl Queue.notify q).waiting.length := by
  induction ys generalizing q with
  | nil => exact le_rfl
  | cons y ys ih =>
    rw [List.foldl_cons]
    apply le_trans _ (ih _)
    simp only [Queue.notify]
    split <;> simp

def Rep (places : List Place) (q : Queue) (cells : List Usize)
    (waiting : alloc.vec.Vec Usize) : Prop :=
  Counters places cells q.left ∧ Row places waiting.val.reverse q.waiting

theorem row_scan {row : Slice Usize} (unique : places.Nodup)
    {i : Usize} {cells : Slice Usize} {waiting : alloc.vec.Vec Usize}
    {ys : List Place} {q : Queue}
    (input : Row places (row.val.drop i.val) ys) (state : Rep places q cells.val waiting)
    (space : (ys.foldl Queue.notify q).waiting.length ≤ places.length) :
    notify_loop row cells waiting i ⦃ r =>
      Rep places (ys.foldl Queue.notify q) r.1.val r.2 ⦄ := by
  unfold notify_loop
  rw [loop.eq_1]
  dsimp only [uncurry]
  by_cases lt : i.val < row.val.length
  case neg =>
    have stop : ¬ i < Slice.len row := by simpa using lt
    rw [List.drop_eq_nil_of_le (by omega)] at input
    cases input
    simp only [notify_loop.body,stop,↓reduceIte,bind_ok,spec_ok,List.foldl_nil]
    exact state
  have more : i < Slice.len row := by simpa using lt
  rw [List.drop_eq_getElem_cons lt] at input
  cases input with
  | @cons _ y _ rest key tail =>
    have lim := (List.getElem?_eq_some_iff.mp key).1
    have size := state.1.size
    have read := List.getElem?_eq_getElem (show (row.val[i.val]).val < cells.val.length by omega)
    have value := state.1.value _ _ _ read key
    obtain ⟨j,add,inc⟩ := usize_add_ok (x := i) (y := 1#usize) (by scalar_tac)
    have succ : j.val = i.val + 1 := by scalar_tac
    rw [← succ] at tail
    have lower : row.val.length - j.val < row.val.length - i.val := by omega
    rw [List.foldl_cons] at space ⊢
    simp only [notify_loop.body,more,↓reduceIte,slice_index_ok (List.getElem?_eq_getElem lt),bind_ok]
    rw [slice_index_ok (v := cells) (u := row.val[i.val]) read,bind_ok]
    by_cases pos : cells.val[row.val[i.val].val] > 0#usize
    case neg =>
      have zero : q.left y = 0 := by scalar_tac
      have unchanged : q.notify y = q := by
        unfold Queue.notify
        rw [show q.left y - 1 = q.left y by omega,Function.update_eq_self]
        simp [zero]
      simp only [pos,↓reduceIte,add,bind_ok]
      apply row_scan unique tail _ space
      rw [unchanged]
      exact state
    obtain ⟨next,sub,dec⟩ := gv_sub1 _ (show 1 ≤ cells.val[row.val[i.val].val].val by scalar_tac)
    simp only [pos,↓reduceIte,sub,bind_ok]
    rw [Std.bind_assoc]
    refine spec_bind (Counters.decrement unique state.1 key (value := next) (by omega)) ?_
    intro updated counters
    by_cases one : cells.val[row.val[i.val].val] = 1#usize
    · have eq : q.left y = 1 := by scalar_tac
      have credit := (growing rest (q.notify y)).trans space
      simp only [Queue.notify,eq,↓reduceIte,List.length_cons] at credit
      have length := state.2.length_eq
      rw [List.length_reverse] at length
      have bound := cells.property
      obtain ⟨w,push,contents⟩ := gv_push_ok waiting row.val[i.val] (by omega)
      simp only [one,↓reduceIte,bind_ok,add]
      erw [push]
      simp only [bind_ok]
      apply row_scan unique tail _ space
      refine ⟨counters,?_⟩
      simp only [Queue.notify,eq,↓reduceIte,contents,List.reverse_append,List.reverse_singleton,
        List.singleton_append]
      exact .cons key state.2
    · have ne : q.left y ≠ 1 := by scalar_tac
      simp only [one,↓reduceIte,bind_ok,add]
      apply row_scan unique tail _ space
      exact ⟨counters,by simpa only [Queue.notify,ne,↓reduceIte] using state.2⟩
termination_by row.val.length - i.val

end Lemma.Ir.Execution.Conditions
