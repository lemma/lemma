module
public import Proofs.Math.Basic
public import Specification.Link.Static

/-! Loops that look for or check something at every index (`engine/src/core/plan/measures.rs`). -/

@[expose] public section

open Aeneas Aeneas.Std Result ControlFlow WP

namespace Lemma.Link.Meas

/-- A loop that looks for an index with a property. -/
theorem scan_any_spec {n : Nat} (hn : n ≤ Usize.max)
    (body : Bool → Usize → Result (ControlFlow (Bool × Usize) Bool))
    (f : Usize → Result Bool) {P : Nat → Prop}
    (hbody : ∀ found i, i.val ≤ n → body found i =
      if found = true then ok (done found) else
      if i.val < n then (do let b ← f i; let i' ← i + 1#usize; ok (cont (b, i')))
      else ok (done found))
    (hf : ∀ i : Usize, i.val < n → f i ⦃ b => b = true ↔ P i.val ⦄)
    (found : Bool) (i : Usize) (hi : i.val ≤ n) :
    loop (fun (q : Bool × Usize) => body q.1 q.2) (found, i) ⦃ r => r = true ↔ found = true ∨ ∃ j, i.val ≤ j ∧ j < n ∧ P j ⦄ := by
  apply loop.spec_decr_nat (measure := fun (q : Bool × Usize) => n - q.2.val)
    (inv := fun q => i.val ≤ q.2.val ∧ q.2.val ≤ n ∧ (q.1 = true ↔ found = true ∨ ∃ j, i.val ≤ j ∧ j < q.2.val ∧ P j))
  · rintro ⟨fd, k⟩ ⟨hik, hk, hfd⟩
    simp only at hik hk hfd
    rw [hbody _ _ hk]
    cases fd with
    | true =>
      simp only [ite_true, spec_ok]
      refine iff_of_true trivial ?_
      rcases hfd.mp rfl with h | ⟨j, hj1, hj2, hj3⟩
      · exact Or.inl h
      · exact Or.inr ⟨j, hj1, by omega, hj3⟩
    | false =>
      simp only [Bool.false_eq_true, ite_false]
      by_cases h2 : k.val < n
      · simp only [h2, ite_true]
        have hfk := hf k h2
        have hk1 : k.val + 1 ≤ Usize.max := by omega
        step with hfk as ⟨b, hb⟩
        step as ⟨k', hk'⟩
        refine ⟨by omega, by omega, ?_, by omega⟩
        rw [hb]
        constructor
        · intro hp; exact Or.inr ⟨k.val, by omega, by omega, hp⟩
        · rintro (h | ⟨j, hj1, hj2, hj3⟩)
          · exact absurd (hfd.mpr (Or.inl h)) (by simp)
          · rcases Nat.lt_or_ge j k.val with hl | hl
            · exact absurd (hfd.mpr (Or.inr ⟨j, hj1, hl, hj3⟩)) (by simp)
            · have : j = k.val := by omega
              exact this ▸ hj3
      · simp only [h2, ite_false, spec_ok]
        have : k.val = n := by omega
        simpa [this] using hfd
  · exact ⟨le_rfl, hi, fun h => Or.inl h, fun h => h.elim id fun ⟨j, a, b, _⟩ => absurd (lt_of_le_of_lt a b) (lt_irrefl _)⟩

/-- A loop that checks every index. -/
theorem scan_all_spec {n : Nat} (hn : n ≤ Usize.max)
    (body : Bool → Usize → Result (ControlFlow (Bool × Usize) Bool))
    (f : Usize → Result Bool) {P : Nat → Prop}
    (hbody : ∀ fl i, i.val ≤ n → body fl i =
      if fl = true then
        (if i.val < n then (do let b ← f i; let i' ← i + 1#usize; ok (cont (b, i')))
        else ok (done fl))
      else ok (done fl))
    (hf : ∀ i : Usize, i.val < n → f i ⦃ b => b = true ↔ P i.val ⦄)
    (fl0 : Bool) (i : Usize) (hi : i.val ≤ n) :
    loop (fun (q : Bool × Usize) => body q.1 q.2) (fl0, i) ⦃ r =>
      r = true ↔ fl0 = true ∧ ∀ j, i.val ≤ j → j < n → P j ⦄ := by
  apply loop.spec_decr_nat (measure := fun (q : Bool × Usize) => n - q.2.val)
    (inv := fun q => i.val ≤ q.2.val ∧ q.2.val ≤ n ∧
      (q.1 = true ↔ fl0 = true ∧ ∀ j, i.val ≤ j → j < q.2.val → P j))
  · rintro ⟨fd, k⟩ ⟨hik, hk, hfd⟩
    simp only at hik hk hfd
    rw [hbody _ _ hk]
    cases fd with
    | false =>
      simp only [Bool.false_eq_true, ite_false, spec_ok]
      refine iff_of_false (by simp) ?_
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
        simpa [this] using hfd
  · exact ⟨le_rfl, hi, fun h => ⟨h, fun j a b => absurd (lt_of_le_of_lt a b) (lt_irrefl _)⟩,
      fun h => h.1⟩

/-- A loop over every pair of indexes: the inner loop starts after the outer index. -/
theorem scan_pairs_spec {n : Nat} (hn : n ≤ Usize.max)
    (body : Bool → Usize → Result (ControlFlow (Bool × Usize) Bool))
    (inner : Usize → Usize → Result Bool) {Q : Nat → Nat → Prop}
    (hbody : ∀ fl i, i.val ≤ n → body fl i =
      if fl = true then
        (if i.val < n then
          (do let b ← (do let j ← i + 1#usize; inner i j); let i' ← i + 1#usize; ok (cont (b, i')))
        else ok (done fl))
      else ok (done fl))
    (hinner : ∀ i j : Usize, i.val < n → j.val = i.val + 1 →
      inner i j ⦃ r => r = true ↔ ∀ k, j.val ≤ k → k < n → Q i.val k ⦄) :
    loop (fun (q : Bool × Usize) => body q.1 q.2) (true, 0#usize) ⦃ r =>
      r = true ↔ ∀ i k, i < k → k < n → Q i k ⦄ := by
  have h := scan_all_spec hn body (fun i => do let j ← i + 1#usize; inner i j)
    (P := fun i => ∀ k, i + 1 ≤ k → k < n → Q i k) hbody ?_ true 0#usize (by simp)
  · refine spec_mono h ?_
    intro r hr
    rw [hr]
    simp only [true_and]
    constructor
    · intro h i k hik hkn; exact h i (by simp) (by omega) k (by omega) hkn
    · intro h i _ hi k hk hkn; exact h i k (by omega) hkn
  · intro i hi
    have hi1 : i.val + 1 ≤ Usize.max := by omega
    step as ⟨j, hj⟩
    exact spec_mono (hinner i j hi (by simpa using hj)) (fun r hr => by rw [hr, hj])

/-- The first value that a function gives from an index on. -/
def FirstSome {α : Type} (G : Nat → Option α) (i n : Nat) (r : Option α) : Prop :=
  (r = none ∧ ∀ j, i ≤ j → j < n → G j = none) ∨
    ∃ j v, i ≤ j ∧ j < n ∧ G j = some v ∧ r = some v ∧ ∀ j', i ≤ j' → j' < j → G j' = none

/-- A loop that looks for the first index that gives a value. -/
theorem scan_find_spec {α γ κ : Type} {n : Nat} (hn : n ≤ Usize.max) (fin : Option α → γ)
    (view : α → κ)
    (body : Option α → Usize → Result (ControlFlow (Option α × Usize) γ))
    (f : Usize → Result (Option α)) (G : Nat → Option κ)
    (hbody : ∀ found i, i.val ≤ n → body found i =
      if found.isNone then
        (if i.val < n then (do let b ← f i; let i' ← i + 1#usize; ok (cont (b, i')))
        else ok (done (fin found)))
      else ok (done (fin found)))
    (hf : ∀ i : Usize, i.val < n → f i ⦃ o => o.map view = G i.val ⦄)
    (found : Option α) (i : Usize) (hi : i.val ≤ n) :
    loop (fun (q : Option α × Usize) => body q.1 q.2) (found, i) ⦃ r =>
      ∃ o, r = fin o ∧ (found.isSome → o = found) ∧
        (found = none → FirstSome G i.val n (o.map view)) ⦄ := by
  apply loop.spec_decr_nat (measure := fun (q : Option α × Usize) => n - q.2.val)
    (inv := fun q => i.val ≤ q.2.val ∧ q.2.val ≤ n ∧
      (found.isSome → q.1 = found) ∧
      (found = none → (q.1 = none ∧ ∀ j, i.val ≤ j → j < q.2.val → G j = none) ∨
        ∃ j v, i.val ≤ j ∧ j < q.2.val ∧ G j = some v ∧ q.1.map view = some v ∧
          ∀ j', i.val ≤ j' → j' < j → G j' = none))
  · rintro ⟨fd, k⟩ ⟨hik, hk, h1, h2⟩
    simp only at hik hk h1 h2
    rw [hbody _ _ hk]
    cases hfd : fd.isNone
    · simp only [Bool.false_eq_true, ite_false, spec_ok]
      refine ⟨fd, rfl, h1, fun h0 => ?_⟩
      rcases h2 h0 with ⟨h, _⟩ | ⟨j, v, a, b, c, d, e⟩
      · simp [h] at hfd
      · exact Or.inr ⟨j, v, a, by omega, c, d, e⟩
    · simp only [ite_true]
      have hfn : fd = none := by simpa using hfd
      have hf0 : found = none := by
        by_contra hne
        have := h1 (by simpa [Option.isSome_iff_ne_none] using hne)
        rw [hfn] at this
        exact hne this.symm
      have hnone : ∀ j, i.val ≤ j → j < k.val → G j = none := by
        rcases h2 hf0 with ⟨_, h⟩ | ⟨j, v, a, b, c, d, e⟩
        · exact h
        · rw [hfn] at d; simp at d
      by_cases hk2 : k.val < n
      · simp only [hk2, ite_true]
        have hfk := hf k hk2
        have hk1 : k.val + 1 ≤ Usize.max := by omega
        step with hfk as ⟨b, hb⟩
        step as ⟨k', hk'⟩
        refine ⟨by omega, by omega, ?_, ?_, by omega⟩
        · intro hs; rw [hf0] at hs; simp at hs
        · intro _
          cases hGk : G k.val with
          | none =>
            left
            refine ⟨?_, fun j hj1 hj2 => ?_⟩
            · rw [hGk] at hb; simpa using hb
            · rcases Nat.lt_or_ge j k.val with hl | hl
              · exact hnone j hj1 hl
              · have : j = k.val := by omega
                rw [this, hGk]
          | some v =>
            right
            exact ⟨k.val, v, hik, by omega, hGk, by rw [hb, hGk], hnone⟩
      · simp only [hk2, ite_false, spec_ok]
        have : k.val = n := by omega
        refine ⟨fd, rfl, fun hs => by rw [hf0] at hs; simp at hs, fun _ => ?_⟩
        left
        exact ⟨by simp [hfn], fun j a b => hnone j a (by omega)⟩
  · refine ⟨le_rfl, hi, fun h => rfl, fun h => ?_⟩
    left
    exact ⟨h, fun j a b => absurd (lt_of_le_of_lt a b) (lt_irrefl _)⟩

end Lemma.Link.Meas
