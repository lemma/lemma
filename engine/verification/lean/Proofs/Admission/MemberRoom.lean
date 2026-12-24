module
public import Proofs.Admission.Operands
public import Proofs.Admission.NodeParts

@[expose] public section

open Aeneas Aeneas.Std Result WP Lemma.Ir Lemma.Proofs

namespace Lemma.Link.Admission
open HeapSpec Lemma.Ir.Execution PlanRoom

def MemberFits (m : ir.program.Member) : Prop :=
  ∃ k, plan.room.largest_ty m.ty = ok k ∧ k.val ≤ stepRoom / 2

private theorem members_fit {ms : alloc.vec.Vec ir.program.Member} {k b n w : Usize}
    (i : Usize) (run : plan.room.largest_member_loop0_loop0 k b ms i = ok (n,w))
    (endBound : n.val ≤ stepRoom / 2) :
    k.val ≤ stepRoom / 2 ∧ ∀ m ∈ ms.val.drop i.val, MemberFits m := by
  rw [plan.room.largest_member_loop0_loop0, loop] at run
  obtain ⟨step,call,rest⟩ := (bind_eq_ok ..).mp run
  by_cases more : i < ms.len
  · have lt : i.val < ms.val.length := by scalar_tac
    obtain ⟨j,inc,eq⟩ := usize_add_ok (x := i) (y := 1#usize) (by scalar_tac)
    have hj : j.val = i.val + 1 := by simpa using eq
    simp only [plan.room.largest_member_loop0_loop0.body,more,ite_true,
      vec_index_ok (List.getElem?_eq_getElem lt),bind_ok,inc] at call
    obtain ⟨t,ty,res⟩ := (bind_eq_ok ..).mp call
    obtain ⟨r,largest,res⟩ := (bind_eq_ok ..).mp res
    obtain ⟨u,_,done⟩ := (bind_eq_ok ..).mp res
    cases ok_injective done
    obtain ⟨bound,tail⟩ := members_fit (ms := ms) (k := r) (b := u) j rest endBound
    obtain ⟨left,right⟩ := larger_left_right largest bound
    rw [List.drop_eq_getElem_cons lt,List.forall_mem_cons,← hj]
    exact ⟨left,⟨t,ty,right⟩,tail⟩
  · simp only [plan.room.largest_member_loop0_loop0.body,more,ite_false,ok.injEq] at call
    subst step
    cases ok_injective rest
    rw [List.drop_eq_nil_of_le (by scalar_tac)]
    exact ⟨endBound,by simp⟩
termination_by ms.val.length - i.val
decreasing_by omega

theorem definitions_fit {ds : Slice ir.program.Definition} {k b n w : Usize}
    (i : Usize) (run : plan.room.largest_member_loop0 ds k b i = ok (n,w))
    (endBound : n.val ≤ stepRoom / 2) :
    k.val ≤ stepRoom / 2 ∧ ∀ d ∈ ds.val.drop i.val, ∀ m ∈ d.members.val, MemberFits m := by
  rw [plan.room.largest_member_loop0, loop] at run
  obtain ⟨step,call,rest⟩ := (bind_eq_ok ..).mp run
  by_cases more : i < ds.len
  · have lt : i.val < ds.val.length := by scalar_tac
    obtain ⟨j,inc,eq⟩ := usize_add_ok (x := i) (y := 1#usize) (by scalar_tac)
    have hj : j.val = i.val + 1 := by simpa using eq
    have read : Slice.index_usize ds i = ok ds.val[i.val] :=
      slice_index_ok (List.getElem?_eq_getElem lt)
    simp only [plan.room.largest_member_loop0.body,more,ite_true,read,bind_ok] at call
    obtain ⟨⟨r,u⟩,members,done⟩ := (bind_eq_ok ..).mp call
    simp only [uncurry,inc,bind_ok,ok.injEq] at done
    subst step
    obtain ⟨bound,tail⟩ := definitions_fit (ds := ds) (k := r) (b := u) j rest endBound
    obtain ⟨left,right⟩ := members_fit 0#usize members bound
    rw [List.drop_eq_getElem_cons lt,List.forall_mem_cons,← hj]
    exact ⟨left,by simpa using right,tail⟩
  · simp only [plan.room.largest_member_loop0.body,more,ite_false,ok.injEq] at call
    subst step
    cases ok_injective rest
    rw [List.drop_eq_nil_of_le (by scalar_tac)]
    exact ⟨endBound,by simp⟩
termination_by ds.val.length - i.val
decreasing_by omega

end Lemma.Link.Admission
