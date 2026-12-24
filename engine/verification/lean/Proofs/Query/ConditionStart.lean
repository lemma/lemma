module
public import Generated.Funs
public import Proofs.Query.ConditionRun
public import Proofs.Steps.GivenPathReadAtBase
public import Proofs.Heap.Slots

@[expose] public section

open Aeneas Aeneas.Std Result WP Lemma.Proofs Lemma.Link Lemma.Link.HeapSpec

namespace Lemma.Ir.Execution.Conditions

open Lemma.eval query.conditions PatternWitness.Work

def Row (places : List Place) (ids : List Usize) (ps : List Place) : Prop :=
  List.Forall₂ (fun id π => places[id.val]? = some π) ids ps

structure Counters (places : List Place) (cells : List Usize) (left : Place → Nat) : Prop where
  size : cells.length = places.length
  value : ∀ (i : Nat) (value : Usize) (π : Place), cells[i]? = some value → places[i]? = some π → value.val = left π

variable {places pending : List Place} {left : Place → Nat} {n : Usize}
  {waiting cells : alloc.vec.Vec Usize}

theorem seed {n : Usize} {waiting : alloc.vec.Vec Usize} {pending : List Place} (counter : Counters places cells.val left) (stack : Row places waiting.val.reverse pending)
    (room : waiting.val.length + n.val ≤ cells.val.length) :
    propagate_loop0 cells waiting n ⦃ r =>
      Row places r.val.reverse (((places.take n.val).filter fun π => decide (left π = 0)) ++ pending) ⦄ := by
  unfold propagate_loop0
  rw [loop.eq_1]
  dsimp only [uncurry]
  by_cases pos : n > 0#usize
  case neg =>
    have zero : n.val = 0 := by scalar_tac
    simpa only [propagate_loop0.body,pos,↓reduceIte,bind_ok,spec_ok,zero,List.take_zero,
      List.filter_nil,List.nil_append] using stack
  obtain ⟨j,sub,eq⟩ := gv_sub1 n (by scalar_tac)
  have decrease : j.val < n.val := by scalar_tac
  have lower : j.val < cells.val.length := by omega
  have here : j.val < places.length := counter.size ▸ lower
  have get := List.getElem?_eq_getElem lower
  have atPlace := List.getElem?_eq_getElem here
  have value := counter.value _ _ _ get atPlace
  rw [show n.val = j.val + 1 by omega,List.take_succ_eq_append_getElem here,List.filter_append,
    List.append_assoc]
  simp only [propagate_loop0.body,pos,↓reduceIte,sub,bind_ok,vec_index_ok get]
  by_cases ready : cells.val[j.val] = 0#usize
  · have hit : left places[j.val] = 0 := by scalar_tac
    have cap := cells.property
    obtain ⟨w,push,contents⟩ := gv_push_ok waiting j (by omega)
    simp only [ready,↓reduceIte,push,bind_ok,List.filter_cons,hit,decide_true,List.filter_nil,
      List.cons_append,List.nil_append]
    apply seed (n := j) counter
    · rw [contents,List.reverse_append,List.reverse_singleton,List.singleton_append]
      exact .cons atPlace stack
    · rw [contents,List.length_append,List.length_singleton]
      omega
  · have miss : left places[j.val] ≠ 0 := by scalar_tac
    simp only [ready,↓reduceIte,bind_ok,List.filter_cons,miss,decide_false,Bool.false_eq_true,
      List.filter_nil,List.nil_append]
    exact seed (n := j) counter stack (by omega)
termination_by n.val

end Lemma.Ir.Execution.Conditions
