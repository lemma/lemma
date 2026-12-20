module
public import Proofs.Plan.TypingRustNeeds
public import Proofs.Plan.MeasuresWide2
public import Proofs.Math.LinkExact
public import Proofs.Plan.OccParts

/-! `literal_of` against `LitRep` (`NeedLiteralOf`). -/

@[expose] public section

open Aeneas Aeneas.Std Result ControlFlow WP Lemma.Proofs Lemma.Ir Lemma.Link

namespace Lemma.Link

theorem literalOf_proof : NeedLiteralOf := by
  intro q hq
  have hwf := hq
  apply Lemma.Proofs.spec_imp_exists
  unfold plan.types.literal_of
  step with is_integer_spec hwf as ⟨b, hb⟩
  by_cases hbt : b = true
  · simp only [hbt, ↓reduceIte]
    obtain ⟨n, hn⟩ := hb.mp hbt
    have hden1 : (Rational.toQ q).den = 1 := by
      show (Rational.value q).den = 1
      rw [hn]; exact Rat.den_intCast n
    have hnum : (Rational.toQ q).num = n := by
      show (Rational.value q).num = n
      rw [hn]; exact Rat.num_intCast n
    step with rationals_small_integer_spec hwf hn as ⟨o, ho⟩
    rcases ho with ⟨x, rfl, hx⟩ | ⟨rfl, hr⟩
    · simp only
      split_ifs with h1 h2
      · simp only [spec_ok]
        refine ⟨Rational.toQ q, rfl, hden1, by rw [hnum, hx], ?_⟩
        scalar_tac
      · simp only [spec_ok]
        refine ⟨Rational.toQ q, rfl, hden1, ?_⟩
        rw [hnum, ← hx]
        scalar_tac
      · simp only [spec_ok]
        refine ⟨Rational.toQ q, rfl, hden1, ?_⟩
        rw [hnum, ← hx]
        scalar_tac
    · simp only [spec_ok]
      refine ⟨Rational.toQ q, rfl, hden1, ?_⟩
      rw [hnum]
      omega
  · simp only [hbt, Bool.false_eq_true, ↓reduceIte]
    refine (spec_ok _).mpr ?_
    refine ⟨Rational.toQ q, rfl, ?_⟩
    intro h1
    apply hbt
    apply hb.mpr
    exact ⟨(Rational.toQ q).num, ((Rat.den_eq_one_iff _).mp h1).symm⟩

end Lemma.Link
