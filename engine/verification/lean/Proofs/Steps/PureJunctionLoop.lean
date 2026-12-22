module
public import Proofs.Steps.PureJunction

/-! The loop of `junction`. -/

@[expose] public section

open Aeneas Aeneas.Std Result ControlFlow WP Lemma.Proofs

namespace Lemma.Link

open Lemma.Ir

theorem s1_junction_loop (heap : eval.heap.Heap) (os : Slice eval.outcome.Outcome) (b : Bool)
    (P : eval.outcome.Outcome → Bool) (hP : ∀ x ∈ os.val, eval.outcomes.is_bool heap b x = ok (P x))
    (found : Bool) (i : Usize) (hi : i.val ≤ os.val.length) :
    eval.outcomes.junction_value_loop heap b os found i
      ⦃ r => (r = true ↔ found = true ∨ ∃ x ∈ os.val.drop i.val, P x = true) ⦄ := by
  unfold eval.outcomes.junction_value_loop
  apply loop.spec_decr_nat (measure := fun (q : Bool × Usize) => os.val.length - q.2.val)
    (inv := fun q => q.2.val ≤ os.val.length ∧
      ((q.1 = true ∨ ∃ x ∈ os.val.drop q.2.val, P x = true) ↔
        (found = true ∨ ∃ x ∈ os.val.drop i.val, P x = true)))
  · rintro ⟨f, j⟩ ⟨hj, hq⟩
    simp only at hj hq ⊢
    unfold eval.outcomes.junction_value_loop.body
    cases f
    · simp only [Bool.false_eq_true, ↓reduceIte]
      by_cases hlt : j < Slice.len os
      · have hlt' : j.val < os.val.length := by have := Slice.len_val os; scalar_tac
        simp only [hlt, ↓reduceIte]
        step as ⟨x, hx⟩
        have hxm : x ∈ os.val := by rw [hx]; exact List.getElem_mem hlt'
        rw [hP x hxm]
        simp only [bind_ok]
        step as ⟨j', hj'⟩
        refine ⟨by scalar_tac, ?_, by scalar_tac⟩
        have hd : os.val.drop j.val = x :: os.val.drop (j.val + 1) := by
          rw [List.drop_eq_getElem_cons hlt', hx]
        rw [hj']
        have hq' : (∃ y ∈ x :: os.val.drop (j.val + 1), P y = true) ↔
            (found = true ∨ ∃ y ∈ os.val.drop i.val, P y = true) := by
          rw [hd] at hq; simpa using hq
        rw [← hq']
        simp only [List.mem_cons, exists_eq_or_imp]
      · simp only [hlt, ↓reduceIte, spec_ok]
        have : j.val = os.val.length := by have := Slice.len_val os; scalar_tac
        rw [this] at hq
        constructor
        · intro h; simp at h
        · intro h
          have := hq.mpr h
          simp at this
    · simp only [↓reduceIte, spec_ok]
      exact ⟨fun _ => hq.mp (Or.inl rfl), fun _ => trivial⟩
  · exact ⟨hi, Iff.rfl⟩


end Lemma.Link
