module
public import Proofs.Plan.MeasuresLookupBase

/-! Loops of `engine/src/core/plan/measures.rs` that check every index or every pair of indexes, as far
as `MeasuresBase` does not give them (package PM-A): a loop that ends with more than the flag, and
a loop over pairs that starts with any flag. -/

@[expose] public section

open Aeneas Aeneas.Std Result ControlFlow WP Lemma.Proofs

namespace Lemma.Link.Meas

open Lemma.Ir

/-- A loop that checks every index and ends with a function of the flag. -/
theorem scan_all_fin_spec {γ : Type} {n : Nat} (fin : Bool → γ)
    (body : Bool → Usize → Result (ControlFlow (Bool × Usize) γ))
    (f : Usize → Result Bool) {P : Nat → Prop}
    (hbody : ∀ fl i, i.val ≤ n → body fl i =
      if fl = true then
        (if i.val < n then (do let b ← f i; let i' ← i + 1#usize; ok (cont (b, i')))
        else ok (done (fin fl)))
      else ok (done (fin fl)))
    (hf : ∀ i : Usize, i.val < n → f i ⦃ b => b = true ↔ P i.val ⦄)
    (fl0 : Bool) (i : Usize) (hi : i.val ≤ n) (hn : n ≤ Usize.max) :
    loop (fun (q : Bool × Usize) => body q.1 q.2) (fl0, i) ⦃ r =>
      ∃ b, r = fin b ∧ (b = true ↔ fl0 = true ∧ ∀ j, i.val ≤ j → j < n → P j) ⦄ := by
  apply loop.spec_decr_nat (measure := fun (q : Bool × Usize) => n - q.2.val)
    (inv := fun q => i.val ≤ q.2.val ∧ q.2.val ≤ n ∧
      (q.1 = true ↔ fl0 = true ∧ ∀ j, i.val ≤ j → j < q.2.val → P j))
  · rintro ⟨fd, k⟩ ⟨hik, hk, hfd⟩
    simp only at hik hk hfd
    rw [hbody _ _ hk]
    cases fd with
    | false =>
      simp only [Bool.false_eq_true, ite_false, spec_ok]
      refine ⟨false, rfl, iff_of_false (by simp) ?_⟩
      rintro ⟨h0, h⟩
      exact absurd (hfd.mpr ⟨h0, fun j a b => h j a (by omega)⟩) (by simp)
    | true =>
      simp only [ite_true]
      by_cases h2 : k.val < n
      · simp only [h2, ite_true]
        have hfk := hf k h2
        have hk1 : k.val + 1 ≤ Usize.max := by omega
        step with hfk as ⟨b, hb⟩
        step as ⟨k', hk'⟩
        refine ⟨by omega, by omega, ?_, by omega⟩
        rw [hb]
        obtain ⟨h0, h⟩ := hfd.mp rfl
        constructor
        · intro hp
          refine ⟨h0, fun j a c => ?_⟩
          rcases Nat.lt_or_ge j k.val with hl | hl
          · exact h j a hl
          · have : j = k.val := by omega
            exact this ▸ hp
        · rintro ⟨-, h'⟩
          exact h' k.val hik (by omega)
      · simp only [h2, ite_false, spec_ok]
        have : k.val = n := by omega
        exact ⟨true, rfl, by simpa [this] using hfd⟩
  · exact ⟨le_rfl, hi, fun h => ⟨h, fun j a b => absurd (lt_of_le_of_lt a b) (lt_irrefl _)⟩,
      fun h => h.1⟩

/-- A loop over every pair of indexes with any flag to start with. -/
theorem scan_pairs0_spec {n : Nat} (hn : n ≤ Usize.max)
    (body : Bool → Usize → Result (ControlFlow (Bool × Usize) Bool))
    (inner : Usize → Usize → Result Bool) {Q : Nat → Nat → Prop}
    (hbody : ∀ fl i, i.val ≤ n → body fl i =
      if fl = true then
        (if i.val < n then
          (do let b ← (do let j ← i + 1#usize; inner i j); let i' ← i + 1#usize; ok (cont (b, i')))
        else ok (done fl))
      else ok (done fl))
    (hinner : ∀ i j : Usize, i.val < n → j.val = i.val + 1 →
      inner i j ⦃ r => r = true ↔ ∀ k, j.val ≤ k → k < n → Q i.val k ⦄) (fl0 : Bool) :
    loop (fun (q : Bool × Usize) => body q.1 q.2) (fl0, 0#usize) ⦃ r =>
      r = true ↔ fl0 = true ∧ ∀ i k, i < k → k < n → Q i k ⦄ := by
  have h := scan_all_spec hn body (fun i => do let j ← i + 1#usize; inner i j)
    (P := fun i => ∀ k, i + 1 ≤ k → k < n → Q i k) hbody ?_ fl0 0#usize (by simp)
  · refine spec_mono h ?_
    intro r hr
    rw [hr]
    constructor
    · rintro ⟨h0, h⟩; exact ⟨h0, fun i k hik hkn => h i (by simp) (by omega) k (by omega) hkn⟩
    · rintro ⟨h0, h⟩; exact ⟨h0, fun i _ hi k hk hkn => h i k (by omega) hkn⟩
  · intro i hi
    have hi1 : i.val + 1 ≤ Usize.max := by omega
    step as ⟨j, hj⟩
    exact spec_mono (hinner i j hi (by simpa using hj)) (fun r hr => by rw [hr, hj])

end Lemma.Link.Meas
