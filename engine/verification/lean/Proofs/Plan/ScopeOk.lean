module
public import Proofs.Plan.ScopeFits2

/-! `scope_ok` of `engine/src/core/plan/scope.rs`. -/

@[expose] public section

open Aeneas Aeneas.Std Result ControlFlow WP

namespace Lemma.Link

open Lemma.Ir Lemma.Proofs

/-- The label of a member is the label of an argument. -/
theorem scopeA_bound_loop (args : Slice ir.program.Argument) (v : alloc.vec.Vec ir.program.Member)
    (i : Usize) (m : ir.program.Member) (hm : v.val[i.val]? = some m) (bound : Bool) :
    plan.scope.closed_loop0_loop0 args v i bound 0#usize ⦃ r =>
      r = true ↔ bound = true ∨ ∃ a ∈ args.val, a.label = m.label ⦄ := by
  unfold plan.scope.closed_loop0_loop0
  have hi : i.val < v.val.length := (List.getElem?_eq_some_iff.mp hm).1
  apply loop.spec_decr_nat
    (measure := fun (q : Bool × Usize) => args.val.length - q.2.val)
    (inv := fun q => q.2.val ≤ args.val.length ∧
      (q.1 = true ↔ bound = true ∨ ∃ a ∈ args.val.take q.2.val, a.label = m.label))
  · rintro ⟨b, j⟩ ⟨hj, hb⟩
    simp only at hj hb ⊢
    unfold plan.scope.closed_loop0_loop0.body
    simp only []
    by_cases hlt : j.val < args.val.length
    · have hlt' : j < Slice.len args := by simpa [Slice.len, UScalar.lt_equiv] using hlt
      simp only [hlt', ite_true]
      step as ⟨a, ha⟩
      step as ⟨m', hm'⟩
      have hm2 : m' = m := by
        rw [hm']; have := List.getElem?_eq_getElem hi; rw [hm] at this; exact (Option.some.inj this).symm
      subst hm2
      have hj1 : j.val + 1 ≤ Usize.max := by have := args.property; omega
      by_cases he : a.label = m'.label
      · simp only [he, ite_true, bind_ok]
        step as ⟨j1, hj1'⟩
        refine ⟨by omega, ?_, by omega⟩
        simp only [true_iff]
        right
        refine ⟨a, ?_, he⟩
        rw [hj1', List.take_add_one, List.getElem?_eq_getElem hlt]
        simp [← ha]
      · simp only [he, ite_false, bind_ok]
        step as ⟨j1, hj1'⟩
        refine ⟨by omega, ?_, by omega⟩
        rw [hb, hj1', List.take_add_one, List.getElem?_eq_getElem hlt]
        simp only [Option.toList_some, List.mem_append, List.mem_singleton]
        constructor
        · rintro (h | ⟨x, hx, hl⟩)
          · exact Or.inl h
          · exact Or.inr ⟨x, Or.inl hx, hl⟩
        · rintro (h | ⟨x, hx | hx, hl⟩)
          · exact Or.inl h
          · exact Or.inr ⟨x, hx, hl⟩
          · subst hx; exact absurd (by rw [ha]; exact hl) he
    · have hlt' : ¬ j < Slice.len args := by simp [Slice.len, UScalar.lt_equiv, hlt]
      simp only [hlt', ite_false, spec_ok]
      rw [hb, List.take_of_length_le (by omega)]
  · refine ⟨by simp, ?_⟩
    simp

end Lemma.Link
