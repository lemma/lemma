module
public import Proofs.Plan.ScopeResolves

/-! `copy_scope`, `push_scope` and the pushes of the parts of an expression, of
`engine/src/core/plan/scope.rs`. The clones of types are the types (`TypesCloneTy`). -/

@[expose] public section

open Aeneas Aeneas.Std Result ControlFlow WP

namespace Lemma.Link

open Lemma.Ir Lemma.Proofs

theorem scopeA_copy_loop (hCT : TypesCloneTy) (s : plan.typing.Scope)
    (b0 : alloc.vec.Vec ir.syntax.Ty) (i : Usize) (hi : i.val ≤ s.binders.val.length)
    (hcap : b0.val.length + (s.binders.val.length - i.val) ≤ Usize.max) :
    plan.scope.copy_scope_loop s b0 i ⦃ r =>
      r.1 = s.definition ∧ r.2.val = b0.val ++ s.binders.val.drop i.val ⦄ := by
  unfold plan.scope.copy_scope_loop
  apply loop.spec_decr_nat
    (measure := fun (q : alloc.vec.Vec ir.syntax.Ty × Usize) => s.binders.val.length - q.2.val)
    (inv := fun q => q.2.val ≤ s.binders.val.length ∧
      q.1.val.length + (s.binders.val.length - q.2.val) ≤ Usize.max ∧
      b0.val ++ s.binders.val.drop i.val = q.1.val ++ s.binders.val.drop q.2.val)
  · rintro ⟨o, j⟩ ⟨hj, hl, he⟩
    simp only at hj hl he ⊢
    unfold plan.scope.copy_scope_loop.body
    simp only []
    by_cases hlt : j.val < s.binders.val.length
    · have hlt' : j < alloc.vec.Vec.len s.binders := by simpa [UScalar.lt_equiv] using hlt
      simp only [hlt', ite_true]
      step as ⟨t, ht⟩
      rw [hCT t]
      simp only [bind_ok]
      step as ⟨o1, ho1⟩
      step as ⟨j1, hj1⟩
      have hol : o1.val.length = o.val.length + 1 := by simp [ho1]
      refine ⟨by omega, by omega, ?_, by omega⟩
      rw [he, ho1, hj1, List.drop_eq_getElem_cons hlt, ht]
      simp
    · have hlt' : ¬ j < alloc.vec.Vec.len s.binders := by simp [UScalar.lt_equiv, hlt]
      simp only [hlt', ite_false, spec_ok]
      refine ⟨trivial, ?_⟩
      rw [List.drop_of_length_le (l := s.binders.val) (i := j.val) (by omega)] at he
      simpa using he.symm
  · exact ⟨hi, by omega, rfl⟩

theorem scopeA_copy_scope (hCT : TypesCloneTy) (s : plan.typing.Scope) :
    plan.scope.copy_scope s = ok s := by
  unfold plan.scope.copy_scope
  have h := scopeA_copy_loop hCT s (alloc.vec.Vec.new ir.syntax.Ty) 0#usize (by simp) (by
    simp)
  obtain ⟨r, hr, h1, h2⟩ := scopeA_spec_ex h
  rw [hr]
  obtain ⟨i, b⟩ := r
  obtain ⟨d, bs⟩ := s
  simp only at h1 h2
  subst h1
  have hb : b = bs := alloc.vec.Vec.ext _ _ (by simpa using h2)
  subst hb
  simp

theorem scopeA_push_loop (hCT : TypesCloneTy) (s : plan.typing.Scope)
    (b0 : alloc.vec.Vec ir.syntax.Ty) (i : Usize) (hi : i.val ≤ s.binders.val.length)
    (hcap : b0.val.length + (s.binders.val.length - i.val) ≤ Usize.max) :
    plan.scope.push_scope_loop s b0 i ⦃ r =>
      r.1 = s.definition ∧ r.2.val = b0.val ++ s.binders.val.drop i.val ⦄ := by
  unfold plan.scope.push_scope_loop
  apply loop.spec_decr_nat
    (measure := fun (q : alloc.vec.Vec ir.syntax.Ty × Usize) => s.binders.val.length - q.2.val)
    (inv := fun q => q.2.val ≤ s.binders.val.length ∧
      q.1.val.length + (s.binders.val.length - q.2.val) ≤ Usize.max ∧
      b0.val ++ s.binders.val.drop i.val = q.1.val ++ s.binders.val.drop q.2.val)
  · rintro ⟨o, j⟩ ⟨hj, hl, he⟩
    simp only at hj hl he ⊢
    unfold plan.scope.push_scope_loop.body
    simp only []
    by_cases hlt : j.val < s.binders.val.length
    · have hlt' : j < alloc.vec.Vec.len s.binders := by simpa [UScalar.lt_equiv] using hlt
      simp only [hlt', ite_true]
      step as ⟨t, ht⟩
      rw [hCT t]
      simp only [bind_ok]
      step as ⟨o1, ho1⟩
      step as ⟨j1, hj1⟩
      have hol : o1.val.length = o.val.length + 1 := by simp [ho1]
      refine ⟨by omega, by omega, ?_, by omega⟩
      rw [he, ho1, hj1, List.drop_eq_getElem_cons hlt, ht]
      simp
    · have hlt' : ¬ j < alloc.vec.Vec.len s.binders := by simp [UScalar.lt_equiv, hlt]
      simp only [hlt', ite_false, spec_ok]
      refine ⟨trivial, ?_⟩
      rw [List.drop_of_length_le (l := s.binders.val) (i := j.val) (by omega)] at he
      simpa using he.symm
  · exact ⟨hi, by omega, rfl⟩

theorem scopeA_push_scope (hCT : TypesCloneTy) (s : plan.typing.Scope) (t : ir.syntax.Ty)
    (hcap : s.binders.val.length + 1 ≤ Usize.max) :
    ∃ r, plan.scope.push_scope s t = ok r ∧ r.definition = s.definition ∧
      r.binders.val = t :: s.binders.val := by
  unfold plan.scope.push_scope
  have hnew : (alloc.vec.Vec.new ir.syntax.Ty).val.length < Usize.max := by simp; scalar_tac
  have hs : alloc.vec.Vec.push (alloc.vec.Vec.new ir.syntax.Ty) t ⦃ b => b.val = [t] ⦄ := by
    refine spec_mono (alloc.vec.Vec.push_spec _ t hnew) ?_
    intro b hb; simpa using hb
  obtain ⟨b0, hb0, hb0v⟩ := scopeA_spec_ex hs
  rw [hb0]
  simp only [bind_ok]
  have h := scopeA_push_loop hCT s b0 0#usize (by simp) (by simp [hb0v]; omega)
  obtain ⟨r, hr, h1, h2⟩ := scopeA_spec_ex h
  rw [hr]
  obtain ⟨i, b⟩ := r
  simp only at h1 h2
  refine ⟨{ definition := i, binders := b }, by simp, ?_, ?_⟩
  · exact h1
  · simpa [hb0v] using h2

theorem scopeA_resolves_push (hCT : TypesCloneTy) (scope : plan.typing.Scope)
    (parts : alloc.vec.Vec Usize) (stack : alloc.vec.Vec (Usize × plan.typing.Scope))
    (i : Usize) (hi : i.val ≤ parts.val.length)
    (hcap : stack.val.length + (parts.val.length - i.val) ≤ Usize.max) :
    plan.scope.resolves_loop0_loop0 stack scope parts i ⦃ r =>
      r.val = stack.val ++ (parts.val.drop i.val).map (fun p => (p, scope)) ⦄ := by
  unfold plan.scope.resolves_loop0_loop0
  apply loop.spec_decr_nat
    (measure := fun (q : alloc.vec.Vec (Usize × plan.typing.Scope) × Usize) =>
      parts.val.length - q.2.val)
    (inv := fun q => q.2.val ≤ parts.val.length ∧
      q.1.val.length + (parts.val.length - q.2.val) ≤ Usize.max ∧
      stack.val ++ (parts.val.drop i.val).map (fun p => (p, scope)) =
        q.1.val ++ (parts.val.drop q.2.val).map (fun p => (p, scope)))
  · rintro ⟨o, j⟩ ⟨hj, hl, he⟩
    simp only at hj hl he ⊢
    unfold plan.scope.resolves_loop0_loop0.body
    simp only []
    by_cases hlt : j.val < parts.val.length
    · have hlt' : j < alloc.vec.Vec.len parts := by simpa [UScalar.lt_equiv] using hlt
      simp only [hlt', ite_true]
      step as ⟨p, hp⟩
      rw [scopeA_copy_scope hCT scope]
      simp only [bind_ok]
      step as ⟨o1, ho1⟩
      step as ⟨j1, hj1⟩
      have hol : o1.val.length = o.val.length + 1 := by simp [ho1]
      refine ⟨by omega, by omega, ?_, by omega⟩
      rw [he, ho1, hj1, List.drop_eq_getElem_cons hlt, hp]
      simp only [List.map_cons, List.append_assoc, List.singleton_append]
    · have hlt' : ¬ j < alloc.vec.Vec.len parts := by simp [UScalar.lt_equiv, hlt]
      simp only [hlt', ite_false, spec_ok]
      rw [List.drop_of_length_le (l := parts.val) (i := j.val) (by omega)] at he
      simpa using he.symm
  · exact ⟨hi, by omega, rfl⟩

end Lemma.Link
