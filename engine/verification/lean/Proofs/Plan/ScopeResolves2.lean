module
public import Proofs.Plan.OccParts
public import Proofs.Plan.ScopeResolves
public import Proofs.Plan.RankingBasics

/-! `copy_scope`, `push_scope` and the pushes of the parts of an expression, of
`engine/src/core/plan/scope.rs`. The clones of types are the types (`TypesCloneTy`). -/

@[expose] public section

open Aeneas Aeneas.Std Result ControlFlow WP

namespace Lemma.Link

open Lemma.Ir Lemma.Proofs

theorem scopeA_resolves_push (hCT : TypesCloneTy) (scope : plan.typing.Scope)
    (node : ir.program.Node) (parts : alloc.vec.Vec Usize)
    (view : ids parts = nodeParts node) (stack : alloc.vec.Vec (Usize × plan.typing.Scope))
    (i : Usize) (hi : i.val ≤ parts.val.length)
    (hcap : stack.val.length + (parts.val.length - i.val) ≤ Usize.max) :
    plan.scope.resolves_loop0_loop0 stack scope node parts.len i ⦃ r =>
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
    by_cases hlt : j.val < parts.val.length
    · have hlt' : j < alloc.vec.Vec.len parts := by simpa [UScalar.lt_equiv] using hlt
      simp only [hlt', ite_true]
      have hp := operand_read view j (List.getElem?_eq_getElem hlt)
      rw [hp]
      simp only [bind_ok]
      rw [rkB_copy_scope hCT scope]
      simp only [bind_ok]
      step as ⟨o1, ho1⟩
      step as ⟨j1, hj1⟩
      have hol : o1.val.length = o.val.length + 1 := by simp [ho1]
      refine ⟨by omega, by omega, ?_, by omega⟩
      rw [he, ho1, hj1, List.drop_eq_getElem_cons hlt]
      simp only [List.map_cons, List.append_assoc, List.singleton_append]
    · have hlt' : ¬ j < alloc.vec.Vec.len parts := by simp [UScalar.lt_equiv, hlt]
      simp only [hlt', ite_false, spec_ok]
      rw [List.drop_of_length_le (l := parts.val) (i := j.val) (by omega)] at he
      simpa using he.symm
  · exact ⟨hi, by omega, rfl⟩

end Lemma.Link
