module
public import Proofs.Plan.ScopeLookup
public import Proofs.Plan.OccRep
public import Proofs.Plan.TypesClone
public import Proofs.Plan.TypesElems
public import Proofs.Plan.PremisesBasic
public import Proofs.Plan.TypingNarrowMain

/-! Facts that the proofs of `ranked` use about scopes, factors and evidence trees (copies of the
helpers of the scope proofs, which are another package's). -/

@[expose] public section

open Aeneas Aeneas.Std Result ControlFlow WP

namespace Lemma.Link

open Lemma.Ir Lemma.Proofs

theorem rkB_copy_loop (hCT : TypesCloneTy) (s : plan.typing.Scope)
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

theorem rkB_copy_scope (hCT : TypesCloneTy) (s : plan.typing.Scope) :
    plan.scope.copy_scope s = ok s := by
  unfold plan.scope.copy_scope
  have h := rkB_copy_loop hCT s (alloc.vec.Vec.new ir.syntax.Ty) 0#usize (by simp) (by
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

theorem rkB_push_loop (hCT : TypesCloneTy) (s : plan.typing.Scope)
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

theorem rkB_push_scope (hCT : TypesCloneTy) (s : plan.typing.Scope) (t : ir.syntax.Ty)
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
  have h := rkB_push_loop hCT s b0 0#usize (by simp) (by simp [hb0v]; omega)
  obtain ⟨r, hr, h1, h2⟩ := scopeA_spec_ex h
  rw [hr]
  obtain ⟨i, b⟩ := r
  simp only at h1 h2
  refine ⟨{ definition := i, binders := b }, by simp, ?_, ?_⟩
  · exact h1
  · simpa [hb0v] using h2


theorem rkB_exprrep_node {nodes : List ir.program.Node} {i : Nat} {e : Expr}
    (h : ExprRep nodes i e) : ∃ n, nodes[i]? = some n := by
  cases h <;> exact ⟨_, by assumption⟩

/-- The inputs of the decisions that use the least type: the data stand for a program, in a scope
of well formed binders. -/
structure RkEnv (rp : ir.program.Program) (ra : ir.annotations.Annotations) (P : Program)
    (A : Annotations) (s : plan.typing.Scope) (Γ : Scope) : Prop where
  inp : PlanInputs rp ra P A
  scopeWF : Γ.WF P
  rep : ScopeRep s Γ

theorem rkB_factors_get {nodes : List ir.program.Node} {fs : List ir.program.Factor}
    {fl : List (Expr × Nat × Nat × Int)} (h : FactorsRep nodes fs fl) {j : Nat}
    {f : ir.program.Factor} (hj : fs[j]? = some f) :
    ∃ x, fl[j]? = some x ∧ ExprRep nodes f.instance.val x.1 ∧ NatRep f.measure x.2.1 ∧
      NatRep f.unit x.2.2.1 := by
  induction fs generalizing fl j with
  | nil => simp at hj
  | cons y ys ih =>
    cases h with
    | cons he hm hu hz hr =>
      cases j with
      | zero => simp at hj; subst hj; exact ⟨_, rfl, he, hm, hu⟩
      | succ j => exact ih hr hj

theorem rkB_factors_length {nodes : List ir.program.Node} {fs : List ir.program.Factor}
    {fl : List (Expr × Nat × Nat × Int)} (h : FactorsRep nodes fs fl) :
    fs.length = fl.length := by
  induction fs generalizing fl with
  | nil => cases h; rfl
  | cons y ys ih => cases h with | cons he hm hu hz hr => simp [ih hr]

theorem rkB_size_node (r l n t : Nat) (ps : List Ann) :
    (Ann.node r l n t ps).size = 1 + (ps.map Ann.size).sum := by
  rw [Ann.size]
  congr 1
  exact congrArg List.sum (List.attach_map_val (l := ps) (f := Ann.size))

/-- A tree of the shape of an expression has the parts of the shape of its parts. -/
theorem rkB_fits_parts {t : Ann} {e : Expr} (h : Ann.Fits t e) :
    t.parts.length = e.parts.length ∧ ∀ p ∈ t.parts.zip e.parts, Ann.Fits p.1 p.2 := by
  cases h with
  | node hl h => exact ⟨hl, h⟩

theorem rkB_size_eq (t : Ann) : t.size = 1 + (t.parts.map Ann.size).sum := by
  cases t with
  | node r l n tt ps => rw [rkB_size_node]; rfl

theorem rkB_parts_of_bodyOp {e l b : Expr} (h : e.bodyOp? = some (l, b)) : e.parts = [l, b] := by
  cases e <;> simp_all [Expr.bodyOp?, Expr.parts]

end Lemma.Link
