module
public import Proofs.Reasons.TypingSpecs

/-! Loops of the size spot over the rows (`engine/src/core/plan/typing_reasons.rs`): the flag that some row
has a property, as a loop of a body that decides one row. -/

@[expose] public section

open Aeneas Aeneas.Std Result ControlFlow WP Lemma Lemma.Ir Lemma.Proofs

namespace Lemma.Link

/-- A loop that or's the property of every index below `n` into the flag. -/
theorem or_loop {ι : Type} (n : Nat) (start : ι) (pos : ι → Nat) (valid : ι → Prop)
    (initial : valid start) (zero : pos start = 0)
    (body : Bool → ι → Result (ControlFlow (Bool × ι) Bool)) (Q : Nat → Prop)
    (hstep : ∀ (acc : Bool) (k : ι), valid k → pos k < n →
      ∃ acc' k1, body acc k = ok (cont (acc',k1)) ∧ valid k1 ∧
        pos k1 = pos k + 1 ∧ (acc' = true ↔ acc = true ∨ Q (pos k)))
    (hdone : ∀ (acc : Bool) (k : ι), valid k → pos k = n → body acc k = ok (done acc))
    (acc0 : Bool) :
    loop (fun (q : Bool × ι) => body q.1 q.2) (acc0, start) ⦃ r =>
      r = true ↔ acc0 = true ∨ ∃ j, j < n ∧ Q j ⦄ := by
  apply loop.spec_decr_nat (measure := fun (q : Bool × ι) => n - pos q.2)
    (inv := fun q => valid q.2 ∧ pos q.2 ≤ n ∧ (q.1 = true ↔ acc0 = true ∨ ∃ j, j < pos q.2 ∧ Q j))
  · rintro ⟨fd, k⟩ ⟨okCursor,hk,hfd⟩
    simp only at hk hfd
    by_cases h2 : pos k < n
    · obtain ⟨acc', k1, hb, next, hk1, hq⟩ := hstep fd k okCursor h2
      rw [hb]
      simp only [spec_ok]
      refine ⟨⟨next,by omega,?_⟩,by omega⟩
      rw [hq, hfd]
      constructor
      · rintro ((h | ⟨j, hj, hQ⟩) | h)
        · exact Or.inl h
        · exact Or.inr ⟨j,by omega,hQ⟩
        · exact Or.inr ⟨pos k,by omega,h⟩
      · rintro (h | ⟨j, hj, hQ⟩)
        · exact Or.inl (Or.inl h)
        · by_cases before : j < pos k
          · exact Or.inl (Or.inr ⟨j,before,hQ⟩)
          · have eq : j = pos k := by omega
            exact Or.inr (eq ▸ hQ)
    · have eq : pos k = n := by omega
      rw [hdone fd k okCursor eq]
      simpa only [spec_ok,eq] using hfd
  · exact ⟨initial,by simp [zero],by simp [zero]⟩

end Lemma.Link
