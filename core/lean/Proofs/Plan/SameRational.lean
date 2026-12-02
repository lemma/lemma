module
public import Proofs.Math.ApproximateNaturals
public import Proofs.Math.LinkExact

/-! `same_rational`: well formed numbers are equal when their fields are. -/

@[expose] public section

open Aeneas Aeneas.Std Result ControlFlow WP Lemma.Proofs

namespace Lemma.Link

theorem same_rational_spec {x y : math.rationals.Rational} (hx : Rational.Wf x) (hy : Rational.Wf y) :
    ir.program.same_rational x y ⦃ r => r = true ↔ x = y ⦄ := by
  unfold ir.program.same_rational
  by_cases hs : x.negative = y.negative
  · simp only [hs, ↓reduceIte]
    step with Approximate.same_spec hx.numerator hy.numerator as ⟨b, hb⟩
    by_cases hbt : b = true
    · simp only [hbt, ↓reduceIte]
      step with Approximate.same_spec hx.denominator hy.denominator as ⟨b2, hb2⟩
      have hn := hb.mp hbt
      constructor
      · intro h2
        have hd := hb2.mp h2
        refine (Rational.eq_iff hx hy).mpr ?_
        unfold Rational.value
        rw [hs, hn, hd]
      · intro h
        subst h
        exact hb2.mpr rfl
    · simp only [hbt, Bool.false_eq_true, ↓reduceIte, spec_ok]
      constructor
      · intro h; cases h
      · intro h; subst h; exact absurd (hb.mpr rfl) hbt
  · simp only [hs, ↓reduceIte, spec_ok]
    constructor
    · intro h; cases h
    · intro h; subst h; exact absurd rfl hs

end Lemma.Link
