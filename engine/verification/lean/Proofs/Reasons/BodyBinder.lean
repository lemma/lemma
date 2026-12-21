module
public import Proofs.Reasons.ScopeAdd
public import Proofs.Plan.Pl2Base
public import Proofs.Heap.Slots

@[expose] public section

open Aeneas Aeneas.Std Result WP Lemma.Proofs

namespace Lemma.Link.SC

open plan.scope_reasons HeapSpec

/-- At the cursor the carried binder belongs between the processed prefix
and the untouched suffix. Moving it forwards leaves the owned types intact. -/
def Carries (target : List ir.syntax.Ty) (bs : alloc.vec.Vec ir.syntax.Ty)
    (value : ir.syntax.Ty) (i : Usize) : Prop :=
  ∃ front back, bs.val = front ++ back ∧ front.length = i.val ∧ target = front ++ value :: back

theorem Carries.next {target : List ir.syntax.Ty} {bs : alloc.vec.Vec ir.syntax.Ty}
    {value : ir.syntax.Ty} {i j : Usize} (inv : Carries target bs value i)
    (more : i < bs.len) (succ : j.val = i.val + 1) :
    ∃ t, bs.val[i.val]? = some t ∧ Carries target (bs.set i value) t j := by
  obtain ⟨front,back,eq,len,order⟩ := inv
  have lt := (vec_len_lt bs i).mp more
  rw [eq,List.length_append] at lt
  cases back with
  | nil => simp at lt; omega
  | cons h tail =>
    refine ⟨h,by simp [eq,← len],front ++ [value],tail,?_,?_,?_⟩
    · simp [alloc.vec.Vec.set_val_eq,eq,← len,List.set_append_right]
    · simp [len,succ]
    · simp [order]

theorem Carries.done {target : List ir.syntax.Ty} {bs : alloc.vec.Vec ir.syntax.Ty}
    {value : ir.syntax.Ty} {i : Usize} (inv : Carries target bs value i)
    (last : ¬ i < bs.len) : target = bs.val ++ [value] := by
  obtain ⟨front,back,eq,len,order⟩ := inv
  rw [vec_len_lt,eq,List.length_append] at last
  have empty : back.length = 0 := by omega
  simp [eq,order,List.length_eq_zero_iff.mp empty]

theorem shift_binders (s : plan.typing.Scope) (head : ir.syntax.Ty) :
    ∃ bs carry, enter_body_loop s head 0#usize = ok (s.definition,bs,carry) ∧
      bs.val ++ [carry] = head :: s.binders.val ∧ bs.val.length = s.binders.val.length := by
  have move : enter_body_loop s head 0#usize ⦃ r =>
      r.1 = s.definition ∧ r.2.1.val ++ [r.2.2] = head :: s.binders.val ⦄ := by
    unfold enter_body_loop enter_body_loop.body
    apply loop.spec_decr_nat
      (measure := fun (q : plan.typing.Scope × ir.syntax.Ty × Usize) => Usize.max - q.2.2.val)
      (inv := fun q => q.1.definition = s.definition ∧
        Carries (head :: s.binders.val) q.1.binders q.2.1 q.2.2)
    · rintro ⟨parent,carry,i⟩ ⟨same,inv⟩
      simp only at same inv ⊢
      by_cases more : i < parent.binders.len
      · obtain ⟨j,inc,step⟩ := usize_add_ok (x := i) (y := 1#usize) (by scalar_tac)
        obtain ⟨t,read,next⟩ := inv.next more (j := j) (by scalar_tac)
        simp only [more,ite_true,alloc.vec.Vec.index_mut_slice_index,vec_idx_mut i read,
          bind_ok,uncurry,core.mem.swap,inc,spec_ok]
        exact ⟨⟨same,next⟩,by scalar_tac⟩
      · simp only [more,ite_false,spec_ok]
        exact ⟨same,(inv.done more).symm⟩
    · exact ⟨rfl,[],s.binders.val,rfl,rfl,rfl⟩
  obtain ⟨⟨d,bs,carry⟩,run,eq,order⟩ := spec_imp_exists move
  simp only at eq order
  subst d
  exact ⟨bs,carry,run,order,by simpa using congrArg List.length order⟩

theorem enter_body_spec (s : plan.typing.Scope) (head : ir.syntax.Ty)
    (room : s.binders.val.length + 1 ≤ Usize.max) :
    ∃ inner, enter_body directReports () s head = ok (.Ok inner,()) ∧
      inner.definition = s.definition ∧ inner.binders.val = head :: s.binders.val := by
  obtain ⟨bs,carry,move,order,len⟩ := shift_binders s head
  obtain ⟨v,push,eq⟩ := spec_imp_exists (alloc.vec.Vec.push_spec bs carry (by omega))
  refine ⟨⟨s.definition,v⟩,?_,rfl,eq.trans order⟩
  simp only [enter_body,move,bind_ok,uncurry,
    plan.occurrences.Direct.Insts.Lemma_irPlanReportsReportBuffer.binder,push,
    core.result.Result.Insts.CoreOpsTry.branch]

end Lemma.Link.SC
