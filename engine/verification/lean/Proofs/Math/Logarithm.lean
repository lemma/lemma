module
public import Proofs.Math.LinkApproximate
public import Proofs.Math.FitsOne

/-! Precision of the logarithm at the boundary between two primitive calls. -/

@[expose] public section

namespace Lemma.Proofs.Logarithm

open Lemma.Ir

private theorem close_to_one {x : ℚ} (lo : 1 < x) (hi : x ≤ 1 + 1 / 10 ^ 30) :
    0 ≤ Real.log x * 10 ^ 28 ∧ Real.log x * 10 ^ 28 ≤ 1 / 100 := by
  have lower : (1 : ℝ) < x := by exact_mod_cast lo
  have upper : (x : ℝ) ≤ 1 + 1 / 10 ^ 30 := by
    simpa using (Rat.cast_le (K := ℝ)).mpr hi
  have bound := Real.log_le_sub_one_of_pos (zero_lt_one.trans lower)
  exact ⟨mul_nonneg (Real.log_nonneg lower.le) (by norm_num), by linarith⟩

private theorem separated {t : ℝ} (lo : 0 ≤ t) (hi : t ≤ 1 / 100) :
    ¬ ∃ m : ℤ, |t - (m + 1 / 2)| < 1 / 10 ^ 100 := by
  rintro ⟨m, hm⟩
  obtain ⟨left,right⟩ := abs_lt.mp hm
  rcases le_or_gt 0 m with pos | neg
  · have : (0 : ℝ) ≤ m := by exact_mod_cast pos
    linarith
  · have : (m : ℝ) ≤ -1 := by exact_mod_cast (show m ≤ -1 by omega)
    linarith

/-- All positive displacements up to 10⁻³⁰ from one yield the same decimal logarithm,
even when the working precision satisfies the full decision guarantee. -/
theorem preview_zero {δ : Precision} (faithful : Faithful δ)
    {x : ℚ} (lo : 1 < x) (hi : x ≤ 1 + 1 / 10 ^ 30) :
    Op.apply δ .log [.num x] = some (.ok (.num 0)) := by
  obtain ⟨lower,upper⟩ := close_to_one lo hi
  have positive := zero_lt_one.trans lo
  have dom : InDomain .log x 0 := positive
  have decided := faithful .log x 0 dom (separated lower upper) (by simp)
  have irr : ¬ ∃ r : ℚ, (r : ℝ) = realOf .log x 0 := irrational_log_rat x positive lo.ne'
  have zero : rounded (realOf .log x 0) = 0 := by
    have roundZero : round (Real.log x * 10 ^ 28) = 0 := by
      rw [round_eq_iff, Set.mem_Ico]
      push_cast
      constructor <;> linarith
    simp [rounded,realOf,roundZero]
  have fits : Fits 0 := ⟨by simp, by simpa using FUnit.fits_one.2⟩
  change some (approximate δ .num .log x 0) = _
  rw [approximate, ite_eq_right (by simp), ite_eq_left dom, dite_eq_right irr, ite_eq_left decided,zero,
    exact, ite_eq_left fits]
  rfl

/-- Even restricted to two representable inputs, no deterministic function of the
rounded result alone can invert the logarithm. -/
theorem no_inverse (recover : Option Res → ℚ) :
    ∃ x : ℚ, Fits x ∧ 0 < x ∧ recover (Op.apply δRust .log [.num x]) ≠ x := by
  let a : ℚ := 1 + 1 / 10 ^ 30
  let b : ℚ := 1 + 1 / 10 ^ 31
  have fit (x : ℚ) (num : x.num.natAbs < 2 ^ 128) (den : x.den < 2 ^ 128) : Fits x := by
    have le : (2 : ℕ) ^ 128 ≤ 2 ^ bits := Nat.pow_le_pow_right (by decide) (by unfold bits; decide)
    exact ⟨num.trans_le le,den.trans_le le⟩
  have different : a ≠ b := by norm_num [a,b]
  by_cases h : recover (some (.ok (.num 0))) = a
  · refine ⟨b,fit b (by norm_num [b]) (by norm_num [b]),by norm_num [b],?_⟩
    rw [preview_zero faithful_δRust (by norm_num [b]) (by norm_num [b]), h]
    exact different
  · refine ⟨a,fit a (by norm_num [a]) (by norm_num [a]),by norm_num [a],?_⟩
    rw [preview_zero faithful_δRust (by norm_num [a]) le_rfl]
    exact h

open Aeneas Aeneas.Std Result

/-- Only a successful logarithm licenses the inverse. The argument, already within
the exact limit, is the unique rational whose real value is the exponential of
that logarithm. This holds independently of the digits in the preview. -/
theorem inverse_of_success {a v : math.rationals.Rational} (ha : Rational.Valid a)
    (success : math.approximate.log a = ok (.Value v)) :
    0 < Rational.toQ a ∧ Fits (Rational.toQ a) ∧
    ∀ x : ℚ, (x : ℝ) = Real.exp (Real.log (Rational.toQ a)) ↔ x = Rational.toQ a := by
  obtain ⟨r, hr, valid, link⟩ := approximate_log_ok ha
  rw [success] at hr
  cases Result.ok_injective hr
  have eq := link .num 0
  rw [Approximation.res_value .num (valid v rfl)] at eq
  have dom : InDomain .log (Rational.toQ a) 0 := by
    by_contra absent
    rw [approximate, ite_eq_right (by simp), ite_eq_right absent] at eq
    contradiction
  have pos : 0 < Rational.toQ a := dom
  refine ⟨pos, ha.fits, fun x => ?_⟩
  rw [Real.exp_log (by exact_mod_cast pos), Rat.cast_inj]

/-- A nonpositive argument never creates a logarithm that could be cancelled. -/
theorem rejected {a : math.rationals.Rational} (ha : Rational.Valid a)
    (bad : Rational.toQ a ≤ 0) : math.approximate.log a = ok .OutsideDomain := by
  obtain ⟨r, hr, valid, link⟩ := approximate_log_ok ha
  have eq := link .num 0
  have absent : ¬ InDomain .log (Rational.toQ a) 0 := not_lt.mpr bad
  rw [approximate, ite_eq_right (by simp), ite_eq_right absent] at eq
  cases r with
  | Value v => rw [Approximation.res_value .num (valid v rfl)] at eq; contradiction
  | OutsideDomain => exact hr
  | _ => simp [Approximation.res] at eq

end Lemma.Proofs.Logarithm
