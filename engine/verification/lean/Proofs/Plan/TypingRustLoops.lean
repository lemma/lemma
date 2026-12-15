module
public import Proofs.Plan.TypingRustMeasures

/-! The loops of `forms.rs` that check a property of every item from a position on:
`ok = ok && f(i)`. -/

@[expose] public section

open Aeneas Aeneas.Std Result ControlFlow WP Lemma.Proofs Lemma.Ir

namespace Lemma.Link

/-- A loop `while ok && i < n { ok = f(i); i += 1 }` is the conjunction of the tests. -/
theorem typ_loop_all {n : Nat} {ok1 : Bool} (nlen : Usize) (hn : nlen.val = n)
    (F : Usize → Result Bool)
    (Q : Nat → Prop) (hF : ok1 = true → ∀ i : Usize, i.val < n → F i ⦃ b => b = true ↔ Q i.val ⦄)
    (body : Bool → Usize → Result (ControlFlow (Bool × Usize) Bool))
    (hbody : ∀ ok1 i, body ok1 i =
      if ok1 then
        (if i < nlen then
          (do
            let b ← F i
            let i2 ← i + 1#usize
            ok (cont (b, i2)))
         else ok (done ok1))
      else ok (done ok1))
    (i : Usize) (hi : i.val ≤ n) :
    loop (fun (q : Bool × Usize) => body q.1 q.2) (ok1, i) ⦃ r =>
      r = true ↔ (ok1 = true ∧ ∀ j, i.val ≤ j → j < n → Q j) ⦄ := by
  apply loop.spec_decr_nat (measure := fun (q : Bool × Usize) => n - q.2.val)
    (inv := fun q => i.val ≤ q.2.val ∧ q.2.val ≤ n ∧
      (q.1 = true ↔ ok1 = true ∧ ∀ j, i.val ≤ j → j < q.2.val → Q j))
  · rintro ⟨fd, k⟩ ⟨hik, hk, hfd⟩
    simp only at hik hk hfd ⊢
    rw [hbody]
    cases fd with
    | false =>
      simp only [Bool.false_eq_true, ↓reduceIte, spec_ok]
      refine iff_of_false (by simp) ?_
      rintro ⟨h1, h2⟩
      exact absurd (hfd.mpr ⟨h1, fun j hj1 hj2 => h2 j hj1 (by omega)⟩) (by simp)
    | true =>
      simp only [↓reduceIte]
      by_cases hlt : k < nlen
      · have hk' : k.val < n := by have : k.val < nlen.val := hlt; omega
        simp only [hlt, ↓reduceIte]
        step with hF (hfd.mp rfl).1 k hk' as ⟨b, hb⟩
        step as ⟨k', hk''⟩
        refine ⟨by omega, by omega, ?_, by omega⟩
        rw [hk'']
        constructor
        · intro hb'
          obtain ⟨h1, h2⟩ := hfd.mp rfl
          refine ⟨h1, fun j hj1 hj2 => ?_⟩
          rcases Nat.lt_or_ge j k.val with hl | hl
          · exact h2 j hj1 hl
          · have : j = k.val := by omega
            subst this; exact hb.mp hb'
        · rintro ⟨h1, h2⟩
          exact hb.mpr (h2 k.val hik (by omega))
      · simp only [hlt, ↓reduceIte, spec_ok]
        have : k.val = n := by have : ¬ k.val < nlen.val := hlt; omega
        rw [this] at hfd
        simpa using hfd
  · refine ⟨le_rfl, hi, ?_⟩
    constructor
    · intro h; exact ⟨h, fun j hj1 hj2 => by simp only at hj2; omega⟩
    · exact fun h => h.1

/-- The equation of a loop body that `typ_loop_all` asks for. -/
macro "typ_body" n:ident : tactic =>
  `(tactic| (intro ok1 i; unfold $n; dsimp only <;> split_ifs <;> first | rfl | (simp only [Std.bind_assoc]; done) | (simp only [Std.bind_assoc]; rfl)))

/-- The same, for a body whose test depends on the flag it was given (which is true when it runs). -/
macro "typ_body2" n:ident : tactic =>
  `(tactic| (intro ok1 i; cases ok1 <;> (unfold $n; dsimp only <;> split_ifs <;> first | rfl | (simp only [Std.bind_assoc]; done) | (simp only [Std.bind_assoc]; rfl) | (exfalso; simp_all; done) | simp)))

end Lemma.Link
