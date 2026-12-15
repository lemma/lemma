module
public import Proofs.Plan.ScopeHyp
public import Proofs.Plan.TypesStatements

/-! Loops that check or look for an index, and the lookups of members and sizes
(`engine/src/core/plan/measures.rs`), for the scope premises (`engine/src/core/plan/scope.rs`). -/

@[expose] public section

open Aeneas Aeneas.Std Result ControlFlow WP

namespace Lemma.Link

open Lemma.Ir Lemma.Proofs

theorem scopeA_deref_val {T : Type} (v : alloc.vec.Vec T) :
    (alloc.vec.Vec.deref v).val = v.val := by simp [alloc.vec.Vec.deref]

theorem scopeA_spec_ex {α : Type} {x : Result α} {P : α → Prop} (h : x ⦃ P ⦄) :
    ∃ v, x = ok v ∧ P v := by
  cases hx : x <;> simp_all

/-- A loop over the indexes below `n` that stops at the first at which `P` fails. -/
theorem scopeA_all_loop {n : Nat}
    (body : Usize → Result (ControlFlow Usize Bool)) {P : Nat → Prop}
    (hbody : ∀ i : Usize, i.val < n → body i ⦃ r => match r with
      | done b => b = false ∧ ¬ P i.val
      | cont j => j.val = i.val + 1 ∧ P i.val ⦄)
    (hend : ∀ i : Usize, i.val = n → body i = ok (done true))
    (i0 : Usize) (hi : i0.val ≤ n) :
    loop body i0 ⦃ r => r = true ↔ ∀ j, i0.val ≤ j → j < n → P j ⦄ := by
  apply loop.spec_decr_nat (measure := fun (i : Usize) => n - i.val)
    (inv := fun i => i0.val ≤ i.val ∧ i.val ≤ n ∧ ∀ j, i0.val ≤ j → j < i.val → P j)
  · intro i ⟨h1, h2, h3⟩
    by_cases hlt : i.val < n
    · have hb := hbody i hlt
      refine spec_mono hb ?_
      intro r hr
      cases r with
      | done b =>
        obtain ⟨rfl, hp⟩ := hr
        simp only [Bool.false_eq_true, false_iff]
        intro hall
        exact hp (hall i.val h1 hlt)
      | cont j =>
        obtain ⟨hj, hp⟩ := hr
        refine ⟨⟨by omega, by omega, ?_⟩, by omega⟩
        intro k hk1 hk2
        rcases Nat.lt_or_ge k i.val with hl | hl
        · exact h3 k hk1 hl
        · have : k = i.val := by omega
          exact this ▸ hp
    · have he : i.val = n := by omega
      rw [hend i he]
      simp only [spec_ok]
      constructor
      · intro _ j hj1 hj2; exact h3 j hj1 (by omega)
      · intro _; trivial
  · exact ⟨le_rfl, hi, fun j h1 h2 => absurd h2 (by omega)⟩

/-- A loop over the indexes below `n` that stops at the first at which `P` holds. -/
theorem scopeA_any_loop {n : Nat}
    (body : Usize → Result (ControlFlow Usize Bool)) {P : Nat → Prop}
    (hbody : ∀ i : Usize, i.val < n → body i ⦃ r => match r with
      | done b => b = true ∧ P i.val
      | cont j => j.val = i.val + 1 ∧ ¬ P i.val ⦄)
    (hend : ∀ i : Usize, i.val = n → body i = ok (done false))
    (i0 : Usize) (hi : i0.val ≤ n) :
    loop body i0 ⦃ r => r = true ↔ ∃ j, i0.val ≤ j ∧ j < n ∧ P j ⦄ := by
  apply loop.spec_decr_nat (measure := fun (i : Usize) => n - i.val)
    (inv := fun i => i0.val ≤ i.val ∧ i.val ≤ n ∧ ∀ j, i0.val ≤ j → j < i.val → ¬ P j)
  · intro i ⟨h1, h2, h3⟩
    by_cases hlt : i.val < n
    · have hb := hbody i hlt
      refine spec_mono hb ?_
      intro r hr
      cases r with
      | done b =>
        obtain ⟨rfl, hp⟩ := hr
        exact ⟨fun _ => ⟨i.val, h1, hlt, hp⟩, fun _ => rfl⟩
      | cont j =>
        obtain ⟨hj, hp⟩ := hr
        refine ⟨⟨by omega, by omega, ?_⟩, by omega⟩
        intro k hk1 hk2
        rcases Nat.lt_or_ge k i.val with hl | hl
        · exact h3 k hk1 hl
        · have : k = i.val := by omega
          exact this ▸ hp
    · have he : i.val = n := by omega
      rw [hend i he]
      simp only [spec_ok]
      constructor
      · intro h; exact absurd h (by simp)
      · rintro ⟨j, hj1, hj2, hj3⟩
        exact absurd hj3 (h3 j hj1 (by omega))
  · exact ⟨le_rfl, hi, fun j h1 h2 => absurd h2 (by omega)⟩

/-- The first index below `n` at which `G` gives a value, if any. -/
def scopeA_First {α : Type} (G : Usize → Option α) (n : Nat) (found : Option α) : Prop :=
  (found = none ∧ ∀ j : Usize, j.val < n → G j = none) ∨
    (∃ (k : Usize) (x : α), k.val < n ∧ G k = some x ∧ found = some x ∧
      ∀ j : Usize, j.val < k.val → G j = none)

/-- A loop that remembers the first index at which `G` gives a value. -/
theorem scopeA_first_loop {α R : Type} {n : Nat}
    (body : Option α → Usize → Result (ControlFlow (Option α × Usize) R)) (G : Usize → Option α)
    (Out : R → Option α → Prop)
    (hbody : ∀ (found : Option α) (i : Usize), i.val ≤ n → body found i ⦃ r => match r with
      | done y => (found.isSome = true ∨ i.val = n) ∧ Out y found
      | cont q => found = none ∧ i.val < n ∧ q.2.val = i.val + 1 ∧ q.1 = G i ⦄) :
    loop (fun (q : Option α × Usize) => body q.1 q.2) (none, 0#usize) ⦃ r =>
      ∃ found, Out r found ∧ scopeA_First G n found ⦄ := by
  apply loop.spec_decr_nat (measure := fun (q : Option α × Usize) => n - q.2.val)
    (inv := fun q => q.2.val ≤ n ∧ scopeA_First G q.2.val q.1)
  · rintro ⟨found, i⟩ ⟨h1, h2⟩
    simp only at h1 h2 ⊢
    refine spec_mono (hbody found i h1) ?_
    intro r hr
    cases r with
    | done y =>
      obtain ⟨hs, hout⟩ := hr
      refine ⟨found, hout, ?_⟩
      rcases hs with hs | hs
      · rcases h2 with ⟨hf, hg⟩ | ⟨k, x, hk, hgk, hfx, hlt⟩
        · simp [hf] at hs
        · exact Or.inr ⟨k, x, by omega, hgk, hfx, hlt⟩
      · rcases h2 with ⟨hf, hg⟩ | ⟨k, x, hk, hgk, hfx, hlt⟩
        · exact Or.inl ⟨hf, fun j hj => hg j (by omega)⟩
        · exact Or.inr ⟨k, x, by omega, hgk, hfx, hlt⟩
    | cont q =>
      obtain ⟨hf, hlt, hj, hq⟩ := hr
      refine ⟨⟨by omega, ?_⟩, by omega⟩
      rcases h2 with ⟨hf', hg⟩ | ⟨k, x, hk, hgk, hfx, hlt'⟩
      · rw [hj]
        cases hG : G i with
        | none =>
          refine Or.inl ⟨by rw [hq, hG], fun j hj' => ?_⟩
          rcases Nat.lt_or_ge j.val i.val with hl | hl
          · exact hg j hl
          · have : j = i := by apply UScalar.eq_of_val_eq; omega
            rw [this, hG]
        | some x =>
          exact Or.inr ⟨i, x, by omega, hG, by rw [hq, hG], fun j hj' => hg j hj'⟩
      · rw [hf] at hfx; simp at hfx
  · exact ⟨by simp, Or.inl ⟨rfl, fun j hj => absurd hj (by simp)⟩⟩

end Lemma.Link
