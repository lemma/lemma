module
public import Proofs.Reasons.TypingSpecs

/-! Loops of the size spot over the rows (`engine/src/core/plan/typing_reasons.rs`): the flag that some row
(or every row) has a property, as a loop of a body that decides one row. -/

@[expose] public section

open Aeneas Aeneas.Std Result ControlFlow WP Lemma Lemma.Ir Lemma.Proofs

namespace Lemma.Link

/-- A loop that or's the property of every index below `n` into the flag. -/
theorem or_loop (n : Nat)
    (body : Bool → Usize → Result (ControlFlow (Bool × Usize) Bool)) (Q : Nat → Prop)
    (hstep : ∀ (acc : Bool) (k : Usize), k.val < n → ∃ acc' k1, body acc k = ok (cont (acc', k1)) ∧
      k1.val = k.val + 1 ∧ (acc' = true ↔ acc = true ∨ Q k.val))
    (hdone : ∀ (acc : Bool) (k : Usize), ¬ k.val < n → body acc k = ok (done acc))
    (acc0 : Bool) :
    loop (fun (q : Bool × Usize) => body q.1 q.2) (acc0, 0#usize) ⦃ r =>
      r = true ↔ acc0 = true ∨ ∃ j, j < n ∧ Q j ⦄ := by
  apply loop.spec_decr_nat (measure := fun (q : Bool × Usize) => n - q.2.val)
    (inv := fun q => q.2.val ≤ n ∧ (q.1 = true ↔ acc0 = true ∨ ∃ j, j < q.2.val ∧ Q j))
  · rintro ⟨fd, k⟩ ⟨hk, hfd⟩
    simp only at hk hfd
    by_cases h2 : k.val < n
    · obtain ⟨acc', k1, hb, hk1, hq⟩ := hstep fd k h2
      rw [hb]
      simp only [spec_ok]
      refine ⟨⟨by omega, ?_⟩, by omega⟩
      rw [hq, hfd]
      constructor
      · rintro ((h | ⟨j, hj, hQ⟩) | h)
        · exact Or.inl h
        · exact Or.inr ⟨j, by omega, hQ⟩
        · exact Or.inr ⟨k.val, by omega, h⟩
      · rintro (h | ⟨j, hj, hQ⟩)
        · exact Or.inl (Or.inl h)
        · rcases Nat.lt_or_ge j k.val with hl | hl
          · exact Or.inl (Or.inr ⟨j, hl, hQ⟩)
          · have : j = k.val := by omega
            exact Or.inr (this ▸ hQ)
    · rw [hdone fd k h2]
      simp only [spec_ok]
      rw [hfd]
      constructor
      · rintro (h | ⟨j, hj, hQ⟩)
        · exact Or.inl h
        · exact Or.inr ⟨j, by omega, hQ⟩
      · rintro (h | ⟨j, hj, hQ⟩)
        · exact Or.inl h
        · exact Or.inr ⟨j, by omega, hQ⟩
  · exact ⟨by simp, by simp⟩

/-- A loop that and's the property of every index below `n` into the flag. -/
theorem and_loop (n : Nat)
    (body : Bool → Usize → Result (ControlFlow (Bool × Usize) Bool)) (Q : Nat → Prop)
    (hstep : ∀ (acc : Bool) (k : Usize), k.val < n → ∃ acc' k1, body acc k = ok (cont (acc', k1)) ∧
      k1.val = k.val + 1 ∧ (acc' = true ↔ acc = true ∧ Q k.val))
    (hdone : ∀ (acc : Bool) (k : Usize), ¬ k.val < n → body acc k = ok (done acc))
    (acc0 : Bool) :
    loop (fun (q : Bool × Usize) => body q.1 q.2) (acc0, 0#usize) ⦃ r =>
      r = true ↔ acc0 = true ∧ ∀ j, j < n → Q j ⦄ := by
  apply loop.spec_decr_nat (measure := fun (q : Bool × Usize) => n - q.2.val)
    (inv := fun q => q.2.val ≤ n ∧ (q.1 = true ↔ acc0 = true ∧ ∀ j, j < q.2.val → Q j))
  · rintro ⟨fd, k⟩ ⟨hk, hfd⟩
    simp only at hk hfd
    by_cases h2 : k.val < n
    · obtain ⟨acc', k1, hb, hk1, hq⟩ := hstep fd k h2
      rw [hb]
      simp only [spec_ok]
      refine ⟨⟨by omega, ?_⟩, by omega⟩
      rw [hq, hfd]
      constructor
      · rintro ⟨⟨h0, h⟩, hQ⟩
        refine ⟨h0, fun j hj => ?_⟩
        rcases Nat.lt_or_ge j k.val with hl | hl
        · exact h j hl
        · have : j = k.val := by omega
          exact this ▸ hQ
      · rintro ⟨h0, h⟩
        exact ⟨⟨h0, fun j hj => h j (by omega)⟩, h k.val (by omega)⟩
    · rw [hdone fd k h2]
      simp only [spec_ok]
      rw [hfd]
      constructor
      · rintro ⟨h0, h⟩
        exact ⟨h0, fun j hj => h j (by omega)⟩
      · rintro ⟨h0, h⟩
        exact ⟨h0, fun j hj => h j (by omega)⟩
  · exact ⟨by simp, by simp⟩

end Lemma.Link
