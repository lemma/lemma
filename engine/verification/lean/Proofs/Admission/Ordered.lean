module
public import Proofs.Admission.Size
public import Proofs.Plan.RoomTypes
public import Proofs.Plan.TypesDim1

@[expose] public section

open Aeneas Aeneas.Std Result WP Lemma.Ir Lemma.Proofs

namespace Lemma.Link.Admission
open HeapSpec Lemma.Ir.Execution PlanRoom

def OrderedAt {T : Type} (xs : List T) (id : T → Nat) (good : T → Prop) (i : Nat) :=
  ∀ j, i ≤ j → ∀ h : j < xs.length, id xs[j] < nameLimit ∧ good xs[j] ∧
    (0 < j → id xs[j-1] < id xs[j])

theorem OrderedAt.all {T : Type} {xs : List T} {id : T → Nat} {good : T → Prop}
    (ordered : OrderedAt xs id good 0) :
    (xs.map id).Pairwise (· < ·) ∧ ∀ x ∈ xs, id x < nameLimit ∧ good x := by
  constructor
  · rw [List.pairwise_map,List.pairwise_iff_getElem]
    intro i j hi hj lt
    induction j with
    | zero => omega
    | succ j ih =>
      have step := (ordered (j+1) (by omega) hj).2.2 (by omega)
      simp only [Nat.add_sub_cancel] at step
      by_cases eq : i = j
      · subst j; exact step
      exact lt_trans (ih (by omega) (by omega)) step
  · intro x mem
    obtain ⟨i,lt,rfl⟩ := List.mem_iff_getElem.mp mem
    exact ⟨(ordered i (by omega) lt).1,(ordered i (by omega) lt).2.1⟩

theorem ordered_ids {xs : Slice Usize} {i : Usize} {b : Bool}
    (run : plan.admission.ids_loop xs i b = ok true) :
    b = true ∧ OrderedAt xs.val (·.val) (fun _ => True) i.val := by
  rw [plan.admission.ids_loop,loop] at run
  obtain ⟨step,call,rest⟩ := (bind_eq_ok ..).mp run
  cases b with
  | false =>
    simp [plan.admission.ids_loop.body,ok.injEq] at call
    subst step
    simp [ok.injEq] at rest
  | true =>
    refine ⟨rfl,?_⟩
    simp only [plan.admission.ids_loop.body,ite_true] at call
    by_cases more : i < Slice.len xs
    · have lt : i.val < xs.val.length := by scalar_tac
      have read : Slice.index_usize xs i = ok xs.val[i.val] :=
        slice_index_ok (List.getElem?_eq_getElem lt)
      simp only [more,ite_true,read,bind_ok,input_named] at call
      obtain ⟨valid,check,last⟩ := (bind_eq_ok ..).mp call
      obtain ⟨n,inc,eq⟩ := usize_add_ok (x := i) (y := 1#usize) (by scalar_tac)
      have hn : n.val = i.val + 1 := by simpa using eq
      simp only [inc,bind_ok,ok.injEq] at last
      subst step
      change plan.admission.ids_loop xs n valid = _ at rest
      obtain ⟨rfl,tail⟩ := ordered_ids rest
      intro j lo hi
      by_cases same : i.val = j
      · subst j
        split at check
        next named =>
          refine ⟨of_decide_eq_true named,True.intro,?_⟩
          intro pos
          have ne : i ≠ 0#usize := by scalar_tac
          obtain ⟨p,sub,hp⟩ := usize_sub_ok (x := i) (y := 1#usize) (by scalar_tac)
          have pred : p.val = i.val - 1 := by simpa using hp
          have small : p.val < xs.val.length := by omega
          have prev : Slice.index_usize xs p = ok xs.val[p.val] :=
            slice_index_ok (List.getElem?_eq_getElem small)
          simp [ne,sub,prev,ok.injEq] at check
          simpa only [pred] using check
        next => cases ok_injective check
      exact tail j (by omega) hi
    · have le : xs.val.length ≤ i.val := by scalar_tac
      intro j lo hi
      omega
termination_by xs.val.length - i.val
decreasing_by omega

theorem ordered_dim {xs : alloc.vec.Vec (Usize × I64)} {i : Usize} {b : Bool}
    (run : plan.admission.measure_loop xs i b = ok true) :
    b = true ∧ OrderedAt xs.val (·.1.val) (fun x => x.2.val ≠ 0) i.val := by
  rw [plan.admission.measure_loop,loop] at run
  obtain ⟨step,call,rest⟩ := (bind_eq_ok ..).mp run
  cases b with
  | false =>
    simp [plan.admission.measure_loop.body,ok.injEq] at call
    subst step
    simp [ok.injEq] at rest
  | true =>
    refine ⟨rfl,?_⟩
    simp only [plan.admission.measure_loop.body,ite_true] at call
    by_cases more : i < xs.len
    · have lt : i.val < xs.val.length := by scalar_tac
      have read := vec_index_ok (v := xs) (u := i) (List.getElem?_eq_getElem lt)
      simp only [more,ite_true,read,bind_ok,uncurry,input_named] at call
      obtain ⟨valid,check,last⟩ := (bind_eq_ok ..).mp call
      obtain ⟨n,inc,eq⟩ := usize_add_ok (x := i) (y := 1#usize) (by scalar_tac)
      have hn : n.val = i.val + 1 := by simpa using eq
      simp only [inc,bind_ok,ok.injEq] at last
      subst step
      change plan.admission.measure_loop xs n valid = _ at rest
      obtain ⟨rfl,tail⟩ := ordered_dim rest
      intro j lo hi
      by_cases same : i.val = j
      · subst j
        split at check
        next named =>
          split at check
          case isFalse => cases ok_injective check
          rename_i nonzero
          refine ⟨of_decide_eq_true named,?_,?_⟩
          · simp at nonzero; exact fun eq => nonzero (by scalar_tac)
          intro pos
          have ne : i ≠ 0#usize := by scalar_tac
          obtain ⟨p,sub,hp⟩ := usize_sub_ok (x := i) (y := 1#usize) (by scalar_tac)
          have pred : p.val = i.val - 1 := by simpa using hp
          have small : p.val < xs.val.length := by omega
          have prev := vec_index_ok (v := xs) (u := p) (List.getElem?_eq_getElem small)
          simp only [ne,ite_false,sub,bind_ok,prev,uncurry,ok.injEq,decide_eq_true_eq] at check
          simpa only [pred] using (show xs.val[p.val].1.val < xs.val[i.val].1.val from check)
        next => cases ok_injective check
      exact tail j (by omega) hi
    · have le : xs.val.length ≤ i.val := by scalar_tac
      intro j lo hi
      omega
termination_by xs.val.length - i.val
decreasing_by omega

end Lemma.Link.Admission
