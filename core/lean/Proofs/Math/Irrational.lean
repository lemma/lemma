module

public import Mathlib.NumberTheory.Transcendental.Lindemann.AnalyticalPart
public import Mathlib.Analysis.Real.Pi.Irrational
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Inverse
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Arctan
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Topology.Algebra.Order.Floor
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.Ring

/-! Which values of the elementary functions at rational arguments are irrational, and which roots
of rational numbers are rational.

The exponential and the cosine follow from the approximation of `exp` at the roots of an integer
polynomial, which Mathlib has (`LindemannWeierstrass.exp_polynomial_approx`). The other functions
follow from these two by their algebraic relations. -/

@[expose] public section

open Polynomial Filter
open scoped Nat

namespace Lemma.Proofs

/-! ### The exponential at two roots of an integer polynomial -/

/-- A power divided by a factorial tends to zero. -/
theorem pow_div_factorial_pred_lt_one (w x : ℝ) :
    ∃ N : ℕ, ∀ p ≥ N, w * (x ^ p / (p - 1)!) < 1 := by
  have h := ((FloorSemiring.tendsto_pow_div_factorial_atTop x).const_mul (w * x)).comp
    (tendsto_sub_atTop_nat 1)
  rw [mul_zero] at h
  obtain ⟨N, hN⟩ := eventually_atTop.mp (h.eventually_lt_const zero_lt_one)
  refine ⟨N + 1, fun p hp => ?_⟩
  have hp1 : p = p - 1 + 1 := by omega
  have := hN p (by omega)
  calc w * (x ^ p / (p - 1)!) = w * x * (x ^ (p - 1) / (p - 1)!) := by
        conv_lhs => rw [hp1, pow_succ]
        simp only [Nat.add_sub_cancel]
        ring
    _ < 1 := this

/-- The sum of the exponentials of two roots of an integer polynomial is no rational number other
than zero, when the values of integer polynomials at the two roots add up to rational numbers with
a common kind of denominator. -/
theorem exp_add_exp_ne_rat (f : ℤ[X]) (hf : f.eval 0 ≠ 0) {r s : ℂ}
    (hr : r ∈ f.aroots ℂ) (hs : s ∈ f.aroots ℂ) {B : ℕ} (hB : 0 < B)
    (hsum : ∀ (g : ℤ[X]) (k : ℕ), g.natDegree ≤ k →
      ∃ z : ℤ, (B : ℂ) ^ k * (aeval r g + aeval s g) = z)
    (t : ℚ) (ht : t ≠ 0) : Complex.exp r + Complex.exp s ≠ t := by
  intro h
  obtain ⟨c, hc⟩ := LindemannWeierstrass.exp_polynomial_approx f hf
  set D := f.natDegree
  obtain ⟨N, hN⟩ := pow_div_factorial_pred_lt_one (2 * t.den) (B ^ D * c)
  obtain ⟨p, hpN, hp⟩ :=
    Nat.exists_infinite_primes (N + (f.eval 0).natAbs + t.num.natAbs + B + 1)
  obtain ⟨n, hn, g, hg, happ⟩ := hc p (by omega) hp
  obtain ⟨z, hz⟩ := hsum g (p * D) (hg.trans (Nat.sub_le _ _))
  have hden : (t.den : ℂ) * t = t.num := by exact_mod_cast Rat.den_mul_eq_num t
  set m : ℤ := n * t.num * B ^ (p * D) - p * (t.den * z) with hm
  have hmC : (m : ℂ) = t.den * B ^ (p * D) *
      ((n • Complex.exp r - p • aeval r g) + (n • Complex.exp s - p • aeval s g)) := by
    simp only [zsmul_eq_mul, nsmul_eq_mul]
    rw [hm]
    push_cast
    rw [← hz, ← hden, ← h]
    ring
  have hlt : ‖(m : ℂ)‖ < 1 := by
    refine lt_of_le_of_lt ?_ (hN p (by omega))
    rw [hmC, norm_mul, norm_mul, norm_pow, Complex.norm_natCast, Complex.norm_natCast]
    calc (t.den : ℝ) * B ^ (p * D) * ‖_‖
        ≤ t.den * B ^ (p * D) * (c ^ p / (p - 1)! + c ^ p / (p - 1)!) := by
          gcongr
          exact (norm_add_le _ _).trans (add_le_add (happ hr) (happ hs))
      _ = 2 * t.den * ((B ^ D * c) ^ p / (p - 1)!) := by
          rw [mul_pow, ← pow_mul, mul_comm D p]
          ring
  have hm0 : m = 0 := by
    rw [Complex.norm_intCast] at hlt
    have : |m| < 1 := by exact_mod_cast hlt
    exact Int.abs_lt_one_iff.mp this
  have hdvd : (p : ℤ) ∣ n * t.num * B ^ (p * D) :=
    ⟨t.den * z, by rw [hm] at hm0; linarith⟩
  have hpI : Prime (p : ℤ) := Nat.prime_iff_prime_int.mp hp
  rcases hpI.dvd_or_dvd hdvd with h1 | h1
  · rcases hpI.dvd_or_dvd h1 with h2 | h2
    · exact hn h2
    · have := Nat.le_of_dvd (Int.natAbs_pos.mpr (Rat.num_ne_zero.mpr ht)) (Int.natCast_dvd.mp h2)
      omega
  · have := Nat.le_of_dvd hB (Int.natCast_dvd_natCast.mp (hpI.dvd_of_dvd_pow h1))
    omega

/-! ### The exponential and the logarithm -/

/-- A value of an integer polynomial at a fraction, times a power of the denominator, is an
integer. -/
theorem pow_mul_aeval_int (q : ℚ) (g : ℤ[X]) (k : ℕ) (hg : g.natDegree ≤ k) :
    ∃ z : ℤ, (q.den : ℂ) ^ k * aeval (q : ℂ) g = z := by
  refine ⟨∑ i ∈ Finset.range (k + 1), g.coeff i * q.num ^ i * q.den ^ (k - i), ?_⟩
  rw [aeval_eq_sum_range' (Nat.lt_succ_of_le hg), Finset.mul_sum]
  push_cast
  refine Finset.sum_congr rfl fun i hi => ?_
  have hi : i ≤ k := by simpa [Nat.lt_succ_iff] using hi
  have hden : (q.num : ℂ) = q.den * q := by exact_mod_cast (Rat.den_mul_eq_num q).symm
  rw [hden, zsmul_eq_mul, mul_pow]
  calc (q.den : ℂ) ^ k * (g.coeff i * (q : ℂ) ^ i)
      = (q.den : ℂ) ^ i * q.den ^ (k - i) * (g.coeff i * (q : ℂ) ^ i) := by
        rw [← pow_add, Nat.add_sub_cancel' hi]
    _ = _ := by ring

/-- The exponential of a rational number other than zero is irrational. -/
theorem irrational_exp_rat (q : ℚ) (hq : q ≠ 0) : Irrational (Real.exp q) := by
  rintro ⟨t, ht⟩
  have ht0 : t ≠ 0 := by
    rintro rfl
    exact (Real.exp_pos q).ne (by simpa using ht)
  have hroot : (q : ℂ) ∈ (C (q.den : ℤ) * X - C q.num).aroots ℂ := by
    rw [mem_aroots]
    constructor
    · intro h
      exact hq (by simpa using congrArg (eval 0) h)
    · have hden : (q.den : ℂ) * q = q.num := by exact_mod_cast Rat.den_mul_eq_num q
      simp [hden]
  refine exp_add_exp_ne_rat (C (q.den : ℤ) * X - C q.num) (by simpa using hq) hroot hroot
    q.pos (fun g k hg => ?_) (2 * t) (by simpa using ht0) ?_
  · obtain ⟨z, hz⟩ := pow_mul_aeval_int q g k hg
    exact ⟨z + z, by rw [mul_add, hz]; push_cast; rfl⟩
  · have : Complex.exp q = t := by simpa using (congrArg Complex.ofReal ht).symm
    rw [this]
    push_cast
    ring

/-- The logarithm of a positive rational number other than one is irrational. -/
theorem irrational_log_rat (q : ℚ) (hq : 0 < q) (hq1 : q ≠ 1) : Irrational (Real.log q) := by
  rintro ⟨t, ht⟩
  have hq' : (0 : ℝ) < q := by exact_mod_cast hq
  refine irrational_exp_rat t ?_ ⟨q, by rw [ht, Real.exp_log hq']⟩
  rintro rfl
  have : Real.exp 0 = q := by rw [← Real.exp_log hq', ← ht]; simp
  exact hq1 (by exact_mod_cast this.symm.trans Real.exp_zero)

/-! ### The trigonometric functions -/

/-- The values of an integer polynomial at `i q` and at `- i q` add up to a rational number with a
power of the denominator of `q`. -/
theorem pow_mul_aeval_add_aeval_int (q : ℚ) (g : ℤ[X]) (k : ℕ) (hg : g.natDegree ≤ k) :
    ∃ z : ℤ, (q.den : ℂ) ^ k *
      (aeval ((q : ℂ) * Complex.I) g + aeval (-((q : ℂ) * Complex.I)) g) = z := by
  refine ⟨∑ i ∈ Finset.range (k + 1), g.coeff i * q.num ^ i * q.den ^ (k - i) *
    (if Even i then 2 * (-1) ^ (i / 2) else 0), ?_⟩
  rw [aeval_eq_sum_range' (Nat.lt_succ_of_le hg), aeval_eq_sum_range' (Nat.lt_succ_of_le hg),
    ← Finset.sum_add_distrib, Finset.mul_sum, Int.cast_sum]
  refine Finset.sum_congr rfl fun i hi => ?_
  have hi : i ≤ k := by simpa [Nat.lt_succ_iff] using hi
  have hden : (q.num : ℂ) = q.den * q := by exact_mod_cast (Rat.den_mul_eq_num q).symm
  have hk : (q.den : ℂ) ^ k = q.den ^ i * q.den ^ (k - i) := by
    rw [← pow_add, Nat.add_sub_cancel' hi]
  rcases Nat.even_or_odd i with he | ho
  · obtain ⟨j, rfl⟩ := he
    have hI : Complex.I ^ (j + j) = (-1) ^ j := by rw [← two_mul, pow_mul, Complex.I_sq]
    have hj : (j + j) / 2 = j := by omega
    simp only [zsmul_eq_mul, Even.neg_pow ⟨j, rfl⟩, mul_pow, hI, hj, Even.add_self, ite_true]
    push_cast
    rw [hk, hden]
    ring
  · simp [zsmul_eq_mul, ho.neg_pow, Nat.not_even_iff_odd.mpr ho]

/-- The cosine of a rational number is not zero, since pi is irrational. -/
theorem cos_rat_ne_zero (q : ℚ) : Real.cos q ≠ 0 := by
  intro h
  obtain ⟨k, hk⟩ := Real.cos_eq_zero_iff.mp h
  have hk0 : (2 * (k : ℝ) + 1) ≠ 0 := by
    have : 2 * k + 1 ≠ 0 := by omega
    exact_mod_cast this
  refine irrational_pi ⟨2 * q / (2 * k + 1), ?_⟩
  push_cast
  rw [hk]
  field_simp

/-- The cosine of a rational number other than zero is irrational. -/
theorem irrational_cos_rat (q : ℚ) (hq : q ≠ 0) : Irrational (Real.cos q) := by
  rintro ⟨t, ht⟩
  have ht0 : t ≠ 0 := by
    rintro rfl
    exact cos_rat_ne_zero q (by simpa using ht.symm)
  set f : ℤ[X] := C ((q.den : ℤ) ^ 2) * X ^ 2 + C (q.num ^ 2) with hf
  have hf0 : f ≠ 0 := by
    intro h
    exact hq (by simpa [hf] using congrArg (eval 0) h)
  have hden : (q.num : ℂ) = q.den * q := by exact_mod_cast (Rat.den_mul_eq_num q).symm
  have hr : (q : ℂ) * Complex.I ∈ f.aroots ℂ := by
    refine mem_aroots.mpr ⟨hf0, ?_⟩
    simp [hf, mul_pow, hden]
  have hs : -((q : ℂ) * Complex.I) ∈ f.aroots ℂ := by
    refine mem_aroots.mpr ⟨hf0, ?_⟩
    simp [hf, mul_pow, hden]
  refine exp_add_exp_ne_rat f (by simpa [hf] using hq) hr hs q.pos
    (pow_mul_aeval_add_aeval_int q) (2 * t) (by simpa using ht0) ?_
  have hcos : Complex.cos q = t := by simpa using (congrArg Complex.ofReal ht).symm
  push_cast
  rw [← hcos, Complex.two_cos, neg_mul]

/-- The sine of a rational number other than zero is irrational. -/
theorem irrational_sin_rat (q : ℚ) (hq : q ≠ 0) : Irrational (Real.sin q) := by
  rintro ⟨t, ht⟩
  refine irrational_cos_rat (2 * q) (by simpa using hq) ⟨1 - 2 * t ^ 2, ?_⟩
  push_cast
  rw [ht, Real.cos_two_mul, Real.cos_sq']
  ring

/-- The tangent of a rational number other than zero is irrational. -/
theorem irrational_tan_rat (q : ℚ) (hq : q ≠ 0) : Irrational (Real.tan q) := by
  rintro ⟨t, ht⟩
  refine irrational_cos_rat (2 * q) (by simpa using hq) ⟨2 / (1 + t ^ 2) - 1, ?_⟩
  push_cast
  rw [ht, Real.cos_two_mul, ← Real.inv_one_add_tan_sq (cos_rat_ne_zero q)]
  ring

/-- The arcsine of a rational number between -1 and 1, other than zero, is irrational. -/
theorem irrational_arcsin_rat (q : ℚ) (hl : -1 ≤ q) (hu : q ≤ 1) (hq : q ≠ 0) :
    Irrational (Real.arcsin q) := by
  rintro ⟨t, ht⟩
  have hs : Real.sin t = q := by
    rw [ht, Real.sin_arcsin (by exact_mod_cast hl) (by exact_mod_cast hu)]
  refine irrational_sin_rat t ?_ ⟨q, hs.symm⟩
  rintro rfl
  exact hq (by simpa using hs.symm)

/-- The arccosine of a rational number between -1 and 1, other than one, is irrational. -/
theorem irrational_arccos_rat (q : ℚ) (hl : -1 ≤ q) (hu : q ≤ 1) (hq : q ≠ 1) :
    Irrational (Real.arccos q) := by
  rintro ⟨t, ht⟩
  have hs : Real.cos t = q := by
    rw [ht, Real.cos_arccos (by exact_mod_cast hl) (by exact_mod_cast hu)]
  refine irrational_cos_rat t ?_ ⟨q, hs.symm⟩
  rintro rfl
  exact hq (by rw [Rat.cast_zero, Real.cos_zero] at hs; exact_mod_cast hs.symm)

/-- The arctangent of a rational number other than zero is irrational. -/
theorem irrational_arctan_rat (q : ℚ) (hq : q ≠ 0) : Irrational (Real.arctan q) := by
  rintro ⟨t, ht⟩
  have hs : Real.tan t = q := by rw [ht, Real.tan_arctan]
  refine irrational_tan_rat t ?_ ⟨q, hs.symm⟩
  rintro rfl
  exact hq (by simpa using hs.symm)

/-! ### Roots -/

/-- The exact value of a rational power whose root is exact. -/
theorem rat_rpow_eq (q y : ℚ) (a b : ℕ) (hn : q.num = a ^ y.den) (hd : q.den = b ^ y.den) :
    (q : ℝ) ^ (y : ℝ) = (((a / b : ℚ) ^ y.num : ℚ) : ℝ) := by
  have hab : (0 : ℝ) ≤ (a : ℝ) / b := by positivity
  have hq : (q : ℝ) = ((a : ℝ) / b) ^ y.den := by
    rw [Rat.cast_def, hn, hd]
    push_cast
    rw [div_pow]
  have hden : (y.den : ℝ) * y = y.num := by exact_mod_cast Rat.den_mul_eq_num y
  rw [hq, ← Real.rpow_natCast_mul hab, hden, Real.rpow_intCast]
  push_cast
  rfl

/-- When a power with a reduced fraction as exponent is rational, the base is an exact power. -/
theorem exists_pow_of_rpow_rat (q y t : ℚ) (hq : 0 < q) (h : (t : ℝ) = (q : ℝ) ^ (y : ℝ)) :
    ∃ s : ℚ, 0 < s ∧ q = s ^ y.den := by
  have hq' : (0 : ℝ) < q := by exact_mod_cast hq
  have ht : 0 < t := by
    have := Real.rpow_pos_of_pos hq' (y : ℝ)
    rw [← h] at this
    exact_mod_cast this
  have hden : (y : ℝ) * y.den = y.num := by exact_mod_cast Rat.mul_den_eq_num y
  have hpow : t ^ y.den = q ^ y.num := by
    have : (t : ℝ) ^ y.den = (q : ℝ) ^ y.num := by
      rw [h, ← Real.rpow_mul_natCast hq'.le, hden, Real.rpow_intCast]
    exact_mod_cast this
  have hbez : y.num * Int.gcdA y.num y.den + y.den * Int.gcdB y.num y.den = 1 := by
    have hone : Int.gcd y.num y.den = 1 := y.reduced
    rw [← Int.gcd_eq_gcd_ab, hone]
    rfl
  refine ⟨t ^ Int.gcdA y.num y.den * q ^ Int.gcdB y.num y.den, by positivity, ?_⟩
  rw [mul_pow, ← zpow_natCast, ← zpow_natCast, ← zpow_mul, ← zpow_mul, mul_comm (Int.gcdA _ _),
    mul_comm (Int.gcdB _ _), zpow_mul, zpow_natCast, hpow, ← zpow_mul, ← zpow_add₀ hq.ne', hbez,
    zpow_one]

/-- A power of a positive rational number, with a reduced fraction as exponent, is rational exactly
when the numerator and the denominator of the base are powers to the denominator of the
exponent. -/
theorem rat_rpow_iff (q y : ℚ) (hq : 0 < q) :
    (∃ t : ℚ, (t : ℝ) = (q : ℝ) ^ (y : ℝ)) ↔
      ∃ a b : ℕ, q.num = a ^ y.den ∧ q.den = b ^ y.den := by
  constructor
  · rintro ⟨t, ht⟩
    obtain ⟨s, hs, rfl⟩ := exists_pow_of_rpow_rat q y t hq ht
    refine ⟨s.num.toNat, s.den, ?_, Rat.den_pow _ _⟩
    rw [Rat.num_pow, Int.toNat_of_nonneg (Rat.num_nonneg.mpr hs.le)]
  · rintro ⟨a, b, hn, hd⟩
    exact ⟨_, (rat_rpow_eq q y a b hn hd).symm⟩

/-- A power of a positive rational number, with a reduced fraction as exponent, is irrational
exactly when the numerator or the denominator of the base is no exact power. -/
theorem irrational_rpow_rat_iff (q y : ℚ) (hq : 0 < q) :
    Irrational ((q : ℝ) ^ (y : ℝ)) ↔
      ¬ ∃ a b : ℕ, q.num = a ^ y.den ∧ q.den = b ^ y.den :=
  not_congr (rat_rpow_iff q y hq)

end Lemma.Proofs
