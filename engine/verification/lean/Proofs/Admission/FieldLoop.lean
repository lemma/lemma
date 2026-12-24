module
public import Proofs.Admission.Index

@[expose] public section

open Aeneas Aeneas.Std Result WP Lemma.Ir Lemma.Proofs

namespace Lemma.Link.Admission
open HeapSpec Lemma.Ir.Execution ControlFlow

variable {T S : Type}

/-- A successful field check cannot have left its loop early. Both
orders of the cursor and the flag occur in the translated loops. -/
theorem fields_checked (xs : alloc.vec.Vec T) (state : Usize → Bool → S)
    (body : S → Result (ControlFlow S Bool)) (good : T → Prop)
    (halt : ∀ i, body (state i false) = ok (done false))
    (advance : ∀ (i : Usize) (lt : i.val < xs.val.length) step, body (state i true) = ok step →
      ∃ (j : Usize) (b : Bool), step = cont (state j b) ∧ j.val = i.val + 1 ∧ (b = true → good xs.val[i.val]))
    {i : Usize} {b : Bool} (run : loop body (state i b) = ok true) :
    b = true ∧ ∀ j, i.val ≤ j → ∀ lt : j < xs.val.length, good xs.val[j] := by
  rw [loop] at run
  obtain ⟨step,call,rest⟩ := (bind_eq_ok ..).mp run
  cases b with
  | false =>
    rw [halt,ok.injEq] at call
    subst step
    cases ok_injective rest
  | true =>
    refine ⟨rfl,?_⟩
    intro k lo hi
    have lt : i.val < xs.val.length := by omega
    obtain ⟨j,b,rfl,eq,valid⟩ := advance i lt step call
    obtain ⟨yes,tail⟩ := fields_checked xs state body good halt advance (i := j) (b := b) rest
    by_cases same : k = i.val
    · subst k; exact valid yes
    exact tail k (by omega) hi
termination_by xs.val.length - i.val
decreasing_by omega

theorem check_fields (xs : alloc.vec.Vec T) (state : Usize → Bool → S)
    (body : S → Result (ControlFlow S Bool)) (good : T → Prop)
    (halt : ∀ i, body (state i false) = ok (done false))
    (advance : ∀ (i : Usize) (lt : i.val < xs.val.length) step, body (state i true) = ok step →
      ∃ (j : Usize) (b : Bool), step = cont (state j b) ∧ j.val = i.val + 1 ∧ (b = true → good xs.val[i.val]))
    {b : Bool} (run : loop body (state 0#usize b) = ok true) :
    b = true ∧ ∀ x ∈ xs.val, good x := by
  obtain ⟨valid,all⟩ := fields_checked xs state body good halt advance run
  refine ⟨valid,?_⟩
  intro x mem
  obtain ⟨i,lt,rfl⟩ := List.mem_iff_getElem.mp mem
  exact all i (by simp) lt

theorem exponent_ok {z : I64} (h : plan.admission.exponent z = ok true) : Exponent z.val := by
  unfold plan.admission.exponent at h
  split at h
  · simp [ok.injEq] at h
    unfold Exponent exponentLimit
    constructor <;> scalar_tac
  · cases ok_injective h

theorem argument_fields {args : alloc.vec.Vec ir.program.Argument} {b : Bool}
    (call : plan.admission.valid_node_loop0 args 0#usize b = ok true) :
    b = true ∧ ∀ x ∈ args.val, x.label.val < nameLimit := by
  refine check_fields args Prod.mk
    (fun (i,b) => plan.admission.valid_node_loop0.body args i b)
    (fun x => x.label.val < nameLimit) (fun _ => rfl) ?_ call
  intro i lt step body
  have more : i < args.len := by scalar_tac
  obtain ⟨j,inc,eq⟩ := usize_add_ok (x := i) (y := 1#usize) (by scalar_tac)
  simp only [plan.admission.valid_node_loop0.body,more,ite_true,
    vec_index_ok (List.getElem?_eq_getElem lt),input_named,inc,bind_ok,ok.injEq] at body
  subst step
  exact ⟨j,_,rfl,by simpa using eq,of_decide_eq_true⟩

theorem factor_fields {fs : alloc.vec.Vec ir.program.Factor} {b : Bool}
    (call : plan.admission.valid_node_loop1 fs 0#usize b = ok true) :
    b = true ∧ ∀ x ∈ fs.val, x.measure.val < nameLimit ∧ x.unit.val < nameLimit ∧
      Exponent x.exponent.val := by
  refine check_fields fs Prod.mk
    (fun (i,b) => plan.admission.valid_node_loop1.body fs i b)
    (fun x => x.measure.val < nameLimit ∧ x.unit.val < nameLimit ∧ Exponent x.exponent.val)
    (fun _ => rfl) ?_ call
  intro i lt step body
  have more : i < fs.len := by scalar_tac
  obtain ⟨j,inc,eq⟩ := usize_add_ok (x := i) (y := 1#usize) (by scalar_tac)
  simp only [plan.admission.valid_node_loop1.body,more,ite_true,
    vec_index_ok (List.getElem?_eq_getElem lt),input_named,inc,bind_ok] at body
  obtain ⟨b,check,endStep⟩ := (bind_eq_ok ..).mp body
  cases ok_injective endStep
  refine ⟨j,b,rfl,by simpa using eq,?_⟩
  rintro rfl
  split at check
  · rename_i measure
    split at check
    · rename_i unit
      exact ⟨of_decide_eq_true measure,of_decide_eq_true unit,exponent_ok check⟩
    · cases ok_injective check
  · cases ok_injective check

theorem row_fields {xs : alloc.vec.Vec (Usize × Usize)} {b : Bool}
    (call : plan.admission.declarations.member_loop xs b 0#usize = ok true) :
    b = true ∧ ∀ p ∈ xs.val, p.1.val < nameLimit ∧ p.2.val < nameLimit := by
  refine check_fields xs (fun i flag => (flag,i))
    (fun (b,i) => plan.admission.declarations.member_loop.body xs b i)
    (fun p => p.1.val < nameLimit ∧ p.2.val < nameLimit) (fun _ => rfl) ?_ call
  intro i lt step body
  have more : i < xs.len := by scalar_tac
  obtain ⟨j,inc,eq⟩ := usize_add_ok (x := i) (y := 1#usize) (by scalar_tac)
  simp only [plan.admission.declarations.member_loop.body,more,ite_true,uncurry,
    vec_index_ok (List.getElem?_eq_getElem lt),input_named,inc,bind_ok] at body
  obtain ⟨b,check,endStep⟩ := (bind_eq_ok ..).mp body
  cases ok_injective endStep
  refine ⟨j,b,rfl,by simpa using eq,?_⟩
  rintro rfl
  split at check
  · rename_i first
    exact ⟨of_decide_eq_true first,of_decide_eq_true (ok_injective check)⟩
  · cases ok_injective check

theorem measure_fields {xs : alloc.vec.Vec (Usize × I64)} {b : Bool}
    (call : plan.admission.declarations.factors_loop xs b 0#usize = ok true) :
    b = true ∧ ∀ p ∈ xs.val, p.1.val < nameLimit ∧ Exponent p.2.val := by
  refine check_fields xs (fun i flag => (flag,i))
    (fun (b,i) => plan.admission.declarations.factors_loop.body xs b i)
    (fun p => p.1.val < nameLimit ∧ Exponent p.2.val) (fun _ => rfl) ?_ call
  intro i lt step body
  have more : i < xs.len := by scalar_tac
  obtain ⟨j,inc,eq⟩ := usize_add_ok (x := i) (y := 1#usize) (by scalar_tac)
  simp only [plan.admission.declarations.factors_loop.body,more,ite_true,uncurry,
    vec_index_ok (List.getElem?_eq_getElem lt),input_named,inc,bind_ok] at body
  obtain ⟨b,check,endStep⟩ := (bind_eq_ok ..).mp body
  cases ok_injective endStep
  refine ⟨j,b,rfl,by simpa using eq,?_⟩
  rintro rfl
  split at check
  · rename_i first
    exact ⟨of_decide_eq_true first,exponent_ok check⟩
  · cases ok_injective check

end Lemma.Link.Admission
