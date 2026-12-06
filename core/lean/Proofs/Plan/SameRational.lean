module
public import Proofs.Math.ApproximateNaturals
public import Proofs.Math.LinkExact

/-! `same_rational`: well formed numbers are equal when their fields are. -/

@[expose] public section

open Aeneas Aeneas.Std Result ControlFlow WP Lemma.Proofs

namespace Lemma.Link

/-- Well formed numbers are the same when their representations are: in the small form when their
numerators and their denominators are, and in the large form when their signs, numerators and
denominators are. -/
theorem rationals_same_spec {x y : math.rationals.Rational} (hx : Rational.Wf x)
    (hy : Rational.Wf y) : math.rationals.same x y ⦃ r => r = true ↔ x = y ⦄ := by
  unfold math.rationals.same
  cases x with
  | Small a =>
    cases y with
    | Small b =>
      obtain ⟨an, ad⟩ := a
      obtain ⟨bn, bd⟩ := b
      simp only
      split_ifs with h
      · subst h
        simp
      · simp only [spec_ok, Bool.false_eq_true, false_iff]
        intro he
        cases he
        exact h rfl
    | Large b =>
      simp only [spec_ok, Bool.false_eq_true, false_iff]
      intro he
      cases he
  | Large a =>
    cases y with
    | Small b =>
      simp only [spec_ok, Bool.false_eq_true, false_iff]
      intro he
      cases he
    | Large b =>
      simp only
      split_ifs with hs
      · step with Approximate.same_spec hx.1.numerator hy.1.numerator as ⟨c, hc⟩
        split_ifs with hct
        · step with Approximate.same_spec hx.1.denominator hy.1.denominator as ⟨d, hd⟩
          constructor
          · intro h2
            refine (Rational.eq_iff hx hy).mpr ?_
            simp only [Rational.value, Parts.value]
            rw [hs, hc.mp hct, hd.mp h2]
          · intro h
            cases h
            exact hd.mpr rfl
        · simp only [spec_ok, Bool.false_eq_true, false_iff]
          intro h
          cases h
          exact hct (hc.mpr rfl)
      · simp only [spec_ok, Bool.false_eq_true, false_iff]
        intro h
        cases h
        exact hs rfl

theorem same_rational_spec {x y : math.rationals.Rational} (hx : Rational.Wf x) (hy : Rational.Wf y) :
    ir.program.same_rational x y ⦃ r => r = true ↔ x = y ⦄ := by
  unfold ir.program.same_rational
  exact rationals_same_spec hx hy

end Lemma.Link
