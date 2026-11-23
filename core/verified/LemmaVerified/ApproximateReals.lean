module

public import Mathlib.Analysis.SpecialFunctions.Complex.Arctan
public import Mathlib.Analysis.SpecialFunctions.Log.Deriv
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Inverse
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Arctan
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Analysis.Complex.ExponentialBounds
public import Mathlib.Analysis.Real.Pi.Bounds
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.Ring

/-! The real analysis under the approximate functions of `CORE.md` 8.3: what partial sums of
series leave, and how far values move with their arguments. -/

public section

open Finset
open scoped Nat

namespace Lemma.Proofs.Approximate

/-! ### The exponential series -/

/-- The terms of the exponential series. -/
@[expose] noncomputable def expTerm (x : ℝ) (n : ℕ) : ℝ := x ^ n / n !

theorem expTerm_zero (x : ℝ) : expTerm x 0 = 1 := by simp [expTerm]

theorem expTerm_succ (x : ℝ) (n : ℕ) : expTerm x (n + 1) = expTerm x n * x / (n + 1 : ℕ) := by
  unfold expTerm
  have h : ((n + 1 : ℕ) : ℝ) ≠ 0 := by positivity
  have h' : ((n ! : ℕ) : ℝ) ≠ 0 := by positivity
  rw [Nat.factorial_succ, pow_succ]
  push_cast at h ⊢
  field_simp

theorem expTerm_nonneg {x : ℝ} (hx : 0 ≤ x) (n : ℕ) : 0 ≤ expTerm x n := by
  unfold expTerm
  positivity

/-- The sum of the terms of the exponential series whose places leave a rest when divided
by 4. -/
@[expose] noncomputable def expSum (x : ℝ) (r j : ℕ) : ℝ := ∑ m ∈ range j, expTerm x (4 * m + r)

theorem expSum_zero (x : ℝ) (r : ℕ) : expSum x r 0 = 0 := by simp [expSum]

theorem expSum_succ (x : ℝ) (r j : ℕ) :
    expSum x r (j + 1) = expSum x r j + expTerm x (4 * j + r) := by
  simp [expSum, sum_range_succ]

theorem expSum_complex (x : ℝ) (j : ℕ) :
    ∑ m ∈ range (4 * j), ((x : ℂ) * Complex.I) ^ m / (m ! : ℂ) =
      ((expSum x 0 j - expSum x 2 j : ℝ) : ℂ) +
        ((expSum x 1 j - expSum x 3 j : ℝ) : ℂ) * Complex.I := by
  induction j with
  | zero => simp [expSum_zero]
  | succ j ih =>
    have hI : Complex.I ^ (4 * j) = 1 := by rw [pow_mul, Complex.I_pow_four, one_pow]
    rw [show 4 * (j + 1) = 4 * j + 1 + 1 + 1 + 1 by ring, sum_range_succ, sum_range_succ,
      sum_range_succ, sum_range_succ, ih]
    simp only [expSum_succ, expTerm, mul_pow, pow_succ Complex.I, hI, add_zero]
    push_cast
    linear_combination (x ^ (4 * j + 2) / (4 * j + 2)! + x ^ (4 * j + 3) / (4 * j + 3)! *
      Complex.I : ℂ) * Complex.I_mul_I

theorem expSum_real (x : ℝ) (j : ℕ) :
    ∑ m ∈ range (4 * j), x ^ m / (m ! : ℝ) =
      expSum x 0 j + expSum x 1 j + (expSum x 2 j + expSum x 3 j) := by
  induction j with
  | zero => simp [expSum_zero]
  | succ j ih =>
    rw [show 4 * (j + 1) = 4 * j + 1 + 1 + 1 + 1 by ring, sum_range_succ, sum_range_succ,
      sum_range_succ, sum_range_succ, ih]
    simp only [expSum_succ, expTerm, add_zero]
    ring

theorem exp_tail {x : ℝ} (h0 : 0 ≤ x) (h2 : x ≤ 2) {j : ℕ} (hj : 0 < j) :
    |Real.exp x - (expSum x 0 j + expSum x 1 j + (expSum x 2 j + expSum x 3 j))| ≤
      2 * expTerm x (4 * j) := by
  have hb : ‖(x : ℂ)‖ / ((4 * j).succ : ℕ) ≤ 1 / 2 := by
    rw [Complex.norm_real, Real.norm_of_nonneg h0, div_le_iff₀ (by positivity)]
    have : (1 : ℝ) ≤ j := by exact_mod_cast hj
    push_cast
    linarith
  have h := Complex.exp_bound' hb
  rw [Complex.norm_real, Real.norm_of_nonneg h0] at h
  have he : Complex.exp x - ∑ m ∈ range (4 * j), (x : ℂ) ^ m / (m ! : ℂ) =
      ((Real.exp x - (expSum x 0 j + expSum x 1 j + (expSum x 2 j + expSum x 3 j)) : ℝ) : ℂ) := by
    rw [← expSum_real]
    push_cast
    rfl
  rw [he, Complex.norm_real, Real.norm_eq_abs] at h
  refine h.trans (le_of_eq ?_)
  unfold expTerm
  ring

theorem exp_I_tail {x : ℝ} (h0 : 0 ≤ x) (h2 : x ≤ 2) {j : ℕ} (hj : 0 < j) :
    ‖(((Real.cos x - (expSum x 0 j - expSum x 2 j) : ℝ) : ℂ) +
      ((Real.sin x - (expSum x 1 j - expSum x 3 j) : ℝ) : ℂ) * Complex.I)‖ ≤
      2 * expTerm x (4 * j) := by
  have hn : ‖(x : ℂ) * Complex.I‖ = x := by
    rw [norm_mul, Complex.norm_I, mul_one, Complex.norm_real, Real.norm_of_nonneg h0]
  have hb : ‖(x : ℂ) * Complex.I‖ / ((4 * j).succ : ℕ) ≤ 1 / 2 := by
    rw [hn, div_le_iff₀ (by positivity)]
    have : (1 : ℝ) ≤ j := by exact_mod_cast hj
    push_cast
    linarith
  have h := Complex.exp_bound' hb
  rw [hn] at h
  rw [expSum_complex, Complex.exp_mul_I, ← Complex.ofReal_cos, ← Complex.ofReal_sin] at h
  have h' : ‖(((Real.cos x - (expSum x 0 j - expSum x 2 j) : ℝ) : ℂ) +
      ((Real.sin x - (expSum x 1 j - expSum x 3 j) : ℝ) : ℂ) * Complex.I)‖ ≤
      x ^ (4 * j) / (4 * j)! * 2 := by
    refine le_of_eq_of_le ?_ h
    congr 1
    push_cast
    ring
  refine h'.trans (le_of_eq ?_)
  unfold expTerm
  ring

theorem cos_tail {x : ℝ} (h0 : 0 ≤ x) (h2 : x ≤ 2) {j : ℕ} (hj : 0 < j) :
    |Real.cos x - (expSum x 0 j - expSum x 2 j)| ≤ 2 * expTerm x (4 * j) := by
  refine le_trans ?_ (exp_I_tail h0 h2 hj)
  refine le_trans (le_of_eq ?_) (Complex.abs_re_le_norm _)
  simp [-Complex.ofReal_cos, -Complex.ofReal_sin]

theorem sin_tail {x : ℝ} (h0 : 0 ≤ x) (h2 : x ≤ 2) {j : ℕ} (hj : 0 < j) :
    |Real.sin x - (expSum x 1 j - expSum x 3 j)| ≤ 2 * expTerm x (4 * j) := by
  refine le_trans ?_ (exp_I_tail h0 h2 hj)
  refine le_trans (le_of_eq ?_) (Complex.abs_im_le_norm _)
  simp [-Complex.ofReal_cos, -Complex.ofReal_sin]

/-- Every term is bounded, so that it is below a unit after few of them. -/
theorem four_pow_le_factorial (n : ℕ) : 4 ^ n ≤ 16 * n ! := by
  induction n with
  | zero => simp
  | succ n ih =>
    by_cases h : n < 4
    · interval_cases n <;> decide
    · rw [pow_succ, Nat.factorial_succ]
      nlinarith [Nat.factorial_pos n]

theorem expTerm_le {x : ℝ} (h0 : 0 ≤ x) (h2 : x ≤ 2) (n : ℕ) : expTerm x n * 2 ^ n ≤ 16 := by
  unfold expTerm
  have h : ((4 ^ n : ℕ) : ℝ) ≤ ((16 * n ! : ℕ) : ℝ) := by exact_mod_cast four_pow_le_factorial n
  push_cast at h
  have hp : x ^ n ≤ 2 ^ n := pow_le_pow_left₀ h0 h2 n
  have hf : (0 : ℝ) < (n ! : ℝ) := by positivity
  rw [div_mul_eq_mul_div, div_le_iff₀ hf]
  calc x ^ n * 2 ^ n ≤ 2 ^ n * 2 ^ n := by gcongr
    _ = 4 ^ n := by rw [← mul_pow]; norm_num
    _ ≤ _ := h

/-! ### The series of odd powers -/

/-- The sum of every other odd power over its exponent. -/
@[expose] noncomputable def oddSum (z : ℝ) (r j : ℕ) : ℝ :=
  ∑ m ∈ range j, z ^ (4 * m + r) / (4 * m + r : ℕ)

theorem oddSum_zero (z : ℝ) (r : ℕ) : oddSum z r 0 = 0 := by simp [oddSum]

theorem oddSum_succ (z : ℝ) (r j : ℕ) :
    oddSum z r (j + 1) = oddSum z r j + z ^ (4 * j + r) / (4 * j + r : ℕ) := by
  simp [oddSum, sum_range_succ]

theorem oddSum_arctan (z : ℝ) (j : ℕ) :
    ∑ n ∈ range (2 * j), (-1) ^ n * z ^ (2 * n + 1) / ((2 * n + 1 : ℕ) : ℝ) =
      oddSum z 1 j - oddSum z 3 j := by
  induction j with
  | zero => simp [oddSum_zero]
  | succ j ih =>
    have h1 : (-1 : ℝ) ^ (2 * j) = 1 := by rw [pow_mul, neg_one_sq, one_pow]
    rw [show 2 * (j + 1) = 2 * j + 1 + 1 by ring, sum_range_succ, sum_range_succ, ih,
      oddSum_succ, oddSum_succ, show 2 * (2 * j) + 1 = 4 * j + 1 by ring,
      show 2 * (2 * j + 1) + 1 = 4 * j + 3 by ring, pow_succ (-1 : ℝ), h1]
    ring

theorem oddSum_log (z : ℝ) (j : ℕ) :
    ∑ n ∈ range (2 * j), z ^ (2 * n + 1) / ((2 * n + 1 : ℕ) : ℝ) =
      oddSum z 1 j + oddSum z 3 j := by
  induction j with
  | zero => simp [oddSum_zero]
  | succ j ih =>
    rw [show 2 * (j + 1) = 2 * j + 1 + 1 by ring, sum_range_succ, sum_range_succ, ih,
      oddSum_succ, oddSum_succ, show 2 * (2 * j) + 1 = 4 * j + 1 by ring,
      show 2 * (2 * j + 1) + 1 = 4 * j + 3 by ring]
    ring

theorem odd_tail_bound {f : ℕ → ℝ} {a z : ℝ} (h0 : 0 ≤ z) (h1 : z ≤ 1 / 2) (hf : HasSum f a)
    (hb : ∀ n, |f n| ≤ z ^ (2 * n + 1)) (j : ℕ) :
    |a - ∑ n ∈ range (2 * j), f n| ≤ 2 * z ^ (4 * j + 1) := by
  have hz : z ^ 2 ≤ 1 / 4 := by nlinarith
  have h := norm_sub_le_of_geometric_bound_of_hasSum (r := z ^ 2) (C := z) (by linarith)
    (f := f) (fun n => by
      rw [Real.norm_eq_abs]
      refine (hb n).trans (le_of_eq ?_)
      rw [pow_succ, pow_mul]
      ring) hf (2 * j)
  rw [Real.norm_eq_abs, abs_sub_comm] at h
  refine h.trans ?_
  rw [div_le_iff₀ (by linarith)]
  have he : z * (z ^ 2) ^ (2 * j) = z ^ (4 * j + 1) := by
    rw [← pow_mul, pow_succ, show 2 * (2 * j) = 4 * j by ring]
    ring
  rw [he]
  have : 0 ≤ z ^ (4 * j + 1) := by positivity
  nlinarith

theorem arctan_tail {z : ℝ} (h0 : 0 ≤ z) (h1 : z ≤ 1 / 2) (j : ℕ) :
    |Real.arctan z - (oddSum z 1 j - oddSum z 3 j)| ≤ 2 * z ^ (4 * j + 1) := by
  rw [← oddSum_arctan]
  refine odd_tail_bound h0 h1 (Real.hasSum_arctan ?_) ?_ j
  · rw [Real.norm_of_nonneg h0]; linarith
  · intro n
    rw [abs_div, abs_mul, abs_pow, abs_neg, abs_one, one_pow, one_mul,
      abs_of_nonneg (pow_nonneg h0 _), Nat.abs_cast]
    refine div_le_self (pow_nonneg h0 _) ?_
    push_cast
    linarith [n.cast_nonneg (α := ℝ)]

/-- The inverse hyperbolic tangent. -/
@[expose] noncomputable def areaTan (z : ℝ) : ℝ := (Real.log (1 + z) - Real.log (1 - z)) / 2

theorem areaTan_tail {z : ℝ} (h0 : 0 ≤ z) (h1 : z ≤ 1 / 2) (j : ℕ) :
    |areaTan z - (oddSum z 1 j + oddSum z 3 j)| ≤ 2 * z ^ (4 * j + 1) := by
  rw [← oddSum_log]
  refine odd_tail_bound h0 h1 ?_ ?_ j
  · have h := (Real.hasSum_log_sub_log_of_abs_lt_one (x := z)
      (by rw [abs_of_nonneg h0]; linarith)).div_const 2
    refine h.congr_fun fun n => ?_
    push_cast
    ring
  · intro n
    rw [abs_div, abs_of_nonneg (pow_nonneg h0 _), Nat.abs_cast]
    refine div_le_self (pow_nonneg h0 _) ?_
    push_cast
    linarith [n.cast_nonneg (α := ℝ)]

/-! ### How far values move -/

theorem abs_arctan_sub_le (x y : ℝ) : |Real.arctan x - Real.arctan y| ≤ |x - y| := by
  have h : LipschitzWith 1 Real.arctan := by
    refine lipschitzWith_of_nnNorm_deriv_le Real.differentiable_arctan fun t => ?_
    rw [Real.deriv_arctan, ← NNReal.coe_le_coe, coe_nnNorm, Real.norm_of_nonneg (by positivity),
      NNReal.coe_one, div_le_one (by positivity)]
    nlinarith [sq_nonneg t]
  simpa [Real.dist_eq] using h.dist_le_mul x y

theorem areaTan_sub_le {x y : ℝ} (h0 : 0 ≤ y) (hxy : y ≤ x) (h1 : x ≤ 1 / 2) :
    0 ≤ areaTan x - areaTan y ∧ areaTan x - areaTan y ≤ 2 * (x - y) := by
  unfold areaTan
  have h2 : Real.log (1 + x) - Real.log (1 + y) ≤ x - y := by
    rw [← Real.log_div (by linarith) (by linarith)]
    refine (Real.log_le_sub_one_of_pos (by apply div_pos <;> linarith)).trans ?_
    rw [div_sub_one (by linarith), div_le_iff₀ (by linarith)]
    nlinarith
  have h3 : Real.log (1 - y) - Real.log (1 - x) ≤ 2 * (x - y) := by
    rw [← Real.log_div (by linarith) (by linarith)]
    refine (Real.log_le_sub_one_of_pos (by apply div_pos <;> linarith)).trans ?_
    rw [div_sub_one (by linarith), div_le_iff₀ (by linarith)]
    nlinarith
  have h4 : Real.log (1 + y) ≤ Real.log (1 + x) := Real.log_le_log (by linarith) (by linarith)
  have h5 : Real.log (1 - x) ≤ Real.log (1 - y) := Real.log_le_log (by linarith) (by linarith)
  constructor <;> linarith

theorem areaTan_of_quotient {n d : ℝ} (hd : 0 < d) (h : d ≤ n) :
    2 * areaTan ((n - d) / (n + d)) = Real.log (n / d) := by
  have hs : 0 < n + d := by linarith
  unfold areaTan
  have hn : 0 < n := by linarith
  have h1 : 1 + (n - d) / (n + d) = 2 * n / (n + d) := by field_simp; ring
  have h2 : 1 - (n - d) / (n + d) = 2 * d / (n + d) := by field_simp; ring
  rw [h1, h2, ← Real.log_div (by positivity) (by positivity)]
  rw [mul_div_cancel₀ _ (two_ne_zero)]
  congr 1
  field_simp

theorem areaTan_third : 2 * areaTan (1 / 3) = Real.log 2 := by
  have := areaTan_of_quotient (n := 2) (d := 1) one_pos (by norm_num)
  norm_num at this ⊢
  exact this

/-! ### Formulas -/

theorem half_pi_eq :
    Real.pi / 2 = 8 * Real.arctan (1 / 5) - 2 * Real.arctan (1 / 239) := by
  have h := Real.four_mul_arctan_inv_5_sub_arctan_inv_239
  rw [one_div, one_div]
  linarith

theorem arctan_upper {x : ℝ} (h0 : 0 ≤ x) :
    Real.arctan x = Real.arctan (1 / 2) + Real.arctan ((2 * x - 1) / (2 + x)) := by
  have hp : 0 < 2 + x := by linarith
  have hlt : 1 / 2 * ((2 * x - 1) / (2 + x)) < 1 := by
    rw [mul_div_assoc', div_lt_one hp]
    linarith
  rw [Real.arctan_add hlt]
  congr 1
  have h5 : 1 - 1 / 2 * ((2 * x - 1) / (2 + x)) ≠ 0 := by linarith
  rw [eq_div_iff h5]
  field_simp
  ring

theorem arccos_eq {x : ℝ} (h0 : 0 ≤ x) (h1 : x ≤ 1) :
    Real.arccos x = 2 * Real.arctan (Real.sqrt ((1 - x) / (1 + x))) := by
  set s := Real.sqrt ((1 - x) / (1 + x)) with hs
  have hs0 : 0 ≤ s := Real.sqrt_nonneg _
  have hsq : s ^ 2 = (1 - x) / (1 + x) := Real.sq_sqrt (by apply div_nonneg <;> linarith)
  have hcos : Real.cos (2 * Real.arctan s) = x := by
    rw [Real.cos_two_mul, Real.cos_sq_arctan, hsq]
    field_simp
    ring
  rw [← hcos, Real.arccos_cos]
  · have := Real.arctan_nonneg.mpr hs0
    linarith
  · have := Real.arctan_lt_pi_div_two s
    linarith

/-! ### Bounds of exponentials and logarithms -/

/-- The exponential is at most a power of two with 3/2 of the exponent. -/
theorem exp_le_two_pow {t : ℝ} {k : ℕ} (h : 3 * t ≤ 2 * k) : Real.exp t ≤ 2 ^ k := by
  have h2 : Real.exp 1 ^ 2 ≤ 2 ^ 3 := by
    have := Real.exp_one_lt_d9
    have h0 := Real.exp_pos 1
    nlinarith
  have hp : Real.exp t ^ 3 ≤ ((2 : ℝ) ^ k) ^ 3 := by
    calc Real.exp t ^ 3 = Real.exp (3 * t) := by rw [← Real.exp_nat_mul]; norm_num
      _ ≤ Real.exp (2 * k) := Real.exp_le_exp.mpr h
      _ = (Real.exp 1 ^ 2) ^ k := by
          rw [← pow_mul, ← Real.exp_nat_mul]; push_cast; ring_nf
      _ ≤ (2 ^ 3) ^ k := by gcongr
      _ = _ := by rw [← pow_mul, ← pow_mul, mul_comm]
  exact le_of_pow_le_pow_left₀ (by norm_num) (by positivity) hp

/-- The logarithm of a power of two times a number from 1 to 2, between bounds. -/
theorem log_bounds {m : ℕ} {t : ℝ} (h1 : 1 ≤ t) (h2 : t ≤ 2) :
    Real.log 2 * (m + (t - 1)) ≤ Real.log (2 ^ m * t) ∧
      Real.log (2 ^ m * t) ≤ m + (t - 1) := by
  have hl2 := Real.log_two_lt_d9
  have hl2' := Real.log_two_gt_d9
  rw [Real.log_mul (by positivity) (by linarith), Real.log_pow]
  constructor
  · have hc := strictConcaveOn_log_Ioi.concaveOn.2 (Set.mem_Ioi.mpr (one_pos (α := ℝ)))
      (Set.mem_Ioi.mpr two_pos) (show 0 ≤ 2 - t by linarith) (show 0 ≤ t - 1 by linarith)
      (by ring)
    simp only [smul_eq_mul, Real.log_one, mul_zero, zero_add, mul_one] at hc
    rw [show 2 - t + (t - 1) * 2 = t by ring] at hc
    linarith
  · have h := Real.log_le_sub_one_of_pos (by linarith : 0 < t)
    have hm : (0 : ℝ) ≤ m := m.cast_nonneg
    nlinarith

theorem two_pow_le_exp {t : ℝ} {k : ℕ} (h : Real.log 2 * k ≤ t) : 2 ^ k ≤ Real.exp t := by
  calc (2 : ℝ) ^ k = Real.exp (Real.log 2 * k) := by
        rw [Real.exp_mul, Real.exp_log two_pos, Real.rpow_natCast]
    _ ≤ _ := Real.exp_le_exp.mpr h

theorem exp_sub_one_le {t : ℝ} (h0 : 0 ≤ t) (h1 : t ≤ 1) : Real.exp t - 1 ≤ 2 * t := by
  have h := Real.abs_exp_sub_one_le (x := t) (by rwa [abs_of_nonneg h0])
  rw [abs_of_nonneg h0] at h
  exact (le_abs_self _).trans h

end Lemma.Proofs.Approximate
