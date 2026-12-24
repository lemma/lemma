module
public import Proofs.Admission.DecodeMember
public import Proofs.Admission.NodeParts

@[expose] public section

open Aeneas Aeneas.Std Result WP Lemma.Ir Lemma.Proofs

namespace Lemma.Link.Admission
open HeapSpec Lemma.Ir.Execution PlanRoom

open ControlFlow plan.admission.declarations

private theorem scanned_to_end {T : Type} (xs : alloc.vec.Vec T)
    (body : Usize → Result (ControlFlow Usize (alloc.vec.Vec T × Usize))) (good : T → Prop)
    (advance : ∀ (i : Usize) (lt : i.val < xs.val.length) step, body i = ok step →
      step = done (xs,i) ∨ ∃ j, step = cont j ∧ j.val = i.val + 1 ∧ good xs.val[i.val])
    {v : alloc.vec.Vec T} {last : Usize} (i : Usize)
    (run : loop body i = ok (v,last)) (complete : last = v.len) :
    ∀ k, i.val ≤ k → ∀ lt : k < xs.val.length, good xs.val[k] := by
  intro k lo hi
  have lt : i.val < xs.val.length := by omega
  rw [loop] at run
  obtain ⟨step,call,rest⟩ := (bind_eq_ok ..).mp run
  rcases advance i lt step call with rfl | ⟨j,rfl,hj,ok⟩
  · cases ok_injective rest
    scalar_tac
  · by_cases eq : k = i.val
    · subst k; exact ok
    exact scanned_to_end xs body good advance j rest complete k (by omega) hi
termination_by xs.val.length - i.val
decreasing_by omega

theorem measure_checks {p : ir.program.Program} (call : measures p = ok true) :
    ∀ m ∈ p.measures.val, factors m = ok true := by
  unfold measures at call
  obtain ⟨⟨v,k⟩,run,endCheck⟩ := (bind_eq_ok ..).mp call
  have complete : k = v.len := of_decide_eq_true (ok_injective endCheck)
  intro m mem
  obtain ⟨j,lt,rfl⟩ := List.getElem_of_mem mem
  refine scanned_to_end p.measures (measures_loop.body p) (fun d => factors d = ok true)
    ?_ 0#usize run complete j (by simp) lt
  intro i hi step h
  have more : i < p.measures.len := by scalar_tac
  simp only [measures_loop.body,more,ite_true,vec_index_ok (List.getElem?_eq_getElem hi),bind_ok] at h
  obtain ⟨b,good,tail⟩ := (bind_eq_ok ..).mp h
  cases b with
  | false => exact .inl (ok_injective tail).symm
  | true =>
    obtain ⟨u,inc,eq⟩ := usize_add_ok (x := i) (y := 1#usize) (by scalar_tac)
    simp only [ite_true,inc,bind_ok,ok.injEq] at tail
    exact .inr ⟨u,tail.symm,by simpa using eq,good⟩

theorem row_checks {t : ir.program.Table} (call : row_names t = ok true) :
    ∀ r ∈ t.rows.val, r.name.val < nameLimit := by
  unfold row_names at call
  obtain ⟨⟨v,k⟩,run,endCheck⟩ := (bind_eq_ok ..).mp call
  have complete : k = v.len := of_decide_eq_true (ok_injective endCheck)
  intro r mem
  obtain ⟨j,lt,rfl⟩ := List.getElem_of_mem mem
  refine scanned_to_end t.rows (row_names_loop.body t) (fun r => r.name.val < nameLimit)
    ?_ 0#usize run complete j (by simp) lt
  intro i hi step h
  have more : i < t.rows.len := by scalar_tac
  obtain ⟨u,inc,eq⟩ := usize_add_ok (x := i) (y := 1#usize) (by scalar_tac)
  simp only [row_names_loop.body,more,ite_true,vec_index_ok (List.getElem?_eq_getElem hi),
    input_named,bind_ok,inc,decide_eq_true_eq] at h
  split at h
  · exact .inr ⟨u,(ok_injective h).symm,by simpa using eq,by assumption⟩
  · exact .inl (ok_injective h).symm

theorem member_checks {d : ir.program.Definition} (call : members d = ok true) :
    d.members.val.length < nameLimit ∧ d.key.val.length < nameLimit ∧
    (∀ x ∈ d.key.val, x.val < nameLimit) ∧ ∀ m ∈ d.members.val, member m = ok true := by
  unfold members at call
  simp only [input_named,bind_ok,decide_eq_true_eq] at call
  obtain ⟨len,initial,tail⟩ := (bind_eq_ok ..).mp call
  obtain ⟨b,keys,ms⟩ := (bind_eq_ok ..).mp tail
  have main : b = true ∧ ∀ m ∈ d.members.val, member m = ok true := by
    refine check_fields d.members (fun i flag => (flag,i))
      (fun (b,i) => members_loop1.body d.members b i) (fun m => member m = ok true)
      (fun _ => rfl) ?_ ms
    intro i hi step h
    have more : i < d.members.len := by scalar_tac
    obtain ⟨u,inc,eq⟩ := usize_add_ok (x := i) (y := 1#usize) (by scalar_tac)
    simp only [members_loop1.body,more,ite_true,vec_index_ok (List.getElem?_eq_getElem hi),
      inc,bind_ok] at h
    obtain ⟨flag,okMember,last⟩ := (bind_eq_ok ..).mp h
    exact ⟨u,flag,(ok_injective last).symm,by simpa using eq,fun yes => yes ▸ okMember⟩
  obtain ⟨rfl,all⟩ := main
  have names : len = true ∧ ∀ x ∈ d.key.val, x.val < nameLimit := by
    refine check_fields d.key (fun i flag => (flag,i))
      (fun (b,i) => members_loop0.body d.key b i) (fun x => x.val < nameLimit)
      (fun _ => rfl) ?_ keys
    intro i hi step h
    have more : i < d.key.len := by scalar_tac
    obtain ⟨u,inc,eq⟩ := usize_add_ok (x := i) (y := 1#usize) (by scalar_tac)
    simp only [members_loop0.body,more,ite_true,vec_index_ok (List.getElem?_eq_getElem hi),
      inc,input_named,bind_ok] at h
    cases ok_injective h
    exact ⟨u,_,rfl,by simpa using eq,of_decide_eq_true⟩
  obtain ⟨rfl,keyNames⟩ := names
  split at initial
  · exact ⟨by scalar_tac,by simpa [ok.injEq] using initial,keyNames,all⟩
  · cases ok_injective initial

end Lemma.Link.Admission
