module
public import Proofs.Math.Quadratic
public import Specification.Ir.RadicalArithmetic

@[expose] public section

namespace Lemma.Ir.Quadratic

variable {d : ℚ}

theorem norm_value (hd : 0 ≤ d) (x : Quadratic d) :
    (x.norm : ℝ) = x.value * x.conjugate.value := by
  rw [← mul_value hd]
  have zero : (x.mul x.conjugate).coefficient = 0 := by
    simp [mul, conjugate, mul_comm]
  simp [norm, value, zero]

theorem value_ne_irrational {y : Quadratic d} (hk : y.coefficient ≠ 0)
    (h : Irrational (Real.sqrt d)) : y.value ≠ 0 := by
  intro he
  apply h.ne_rat (-y.constant / y.coefficient)
  rw [Rat.cast_div, Rat.cast_neg, eq_div_iff (by exact_mod_cast hk), mul_comm]
  exact eq_neg_of_add_eq_zero_right he

theorem cancels.result {x y : Quadratic d} (h : x.cancels y) :
    x.divisionResult y = rational (x.coefficient / y.coefficient) := by
  simp [divisionResult, h]

theorem cancel_nonzero_scale (n : ℚ) (hn : Fits n) (y : Quadratic d)
    (hk : y.coefficient ≠ 0) (hy : y.value ≠ 0) :
    ((rational n).mul y).cancels y ∧
    ((rational n).mul y).divisionResult y = rational n := by
  have eq : ((rational n).mul y).coefficient / y.coefficient = n := by
    simp [mul, rational, hk]
  have hc : ((rational n).mul y).cancels y := by
    unfold cancels
    rw [eq]
    exact ⟨hk, hn, by simp [mul, rational], hy⟩
  exact ⟨hc, hc.result.trans (congrArg rational eq)⟩

/-- The factor cancels even when the conjugate products would exceed the bit limit. -/
theorem cancel_scaled_unit (n : ℚ) (hn : Fits n) (y : Quadratic d)
    (hd : 0 < d) (hk : y.coefficient ≠ 0)
    (hb : y.constant = 0 ∨ Irrational (Real.sqrt d)) :
    ((rational n).mul y).cancels y ∧
    ((rational n).mul y).divisionResult y = rational n := by
  apply cancel_nonzero_scale n hn y hk
  rcases hb with h | h
  · have hs : Real.sqrt (d : ℝ) ≠ 0 := (Real.sqrt_pos.mpr (by exact_mod_cast hd)).ne'
    simp [value,h,hk,hs]
  · exact value_ne_irrational hk h

theorem quotient_value (hd : 0 ≤ d) (x y : Quadratic d) (h : y.norm ≠ 0) :
    (x.quotient y).value = x.value / y.value := by
  have hn : (y.norm : ℝ) ≠ 0 := by exact_mod_cast h
  have eq : (x.quotient y).value = (x.mul y.conjugate).value / y.norm := by
    simp only [quotient, value, Rat.cast_div]
    ring
  rw [eq, mul_value hd, norm_value hd]
  rw [norm_value hd] at hn
  exact mul_div_mul_right _ _ (right_ne_zero_of_mul hn)

theorem divisionFits.correct {x y : Quadratic d} (hd : 0 ≤ d) (h : x.divisionFits y) :
    y.value ≠ 0 ∧ (x.divisionResult y).value = x.value / y.value := by
  by_cases hc : x.cancels y
  · rw [hc.result]
    refine ⟨hc.2.2.2,(eq_div_iff hc.2.2.2).mpr ?_⟩
    let q := x.coefficient / y.coefficient
    have ha : x.constant = q * y.constant := hc.2.2.1.symm
    have hb : x.coefficient = q * y.coefficient := (div_mul_cancel₀ _ hc.1).symm
    change (rational (d := d) q).value * y.value = x.value
    simp only [value,rational,ha,hb,Rat.cast_mul,Rat.cast_zero]
    ring
  · have hn := (h.resolve_left hc).2.1
    have nz : (y.norm : ℝ) ≠ 0 := by exact_mod_cast hn
    rw [norm_value hd] at nz
    rw [divisionResult, ite_eq_right hc]
    exact ⟨left_ne_zero_of_mul nz,quotient_value hd x y hn⟩

theorem scale_positive (hd : 0 ≤ d) (x : Quadratic d) :
    ¬ x.le (rational 0) ↔ 0 < x.value := by
  simp [le_iff hd]

theorem scale_iteration (a f : ℝ) (n : ℕ) :
    (if n % 2 = 0 then a else a * f) * (f * f) ^ (n / 2) = a * f ^ n := by
  have e : (if n % 2 = 0 then a else a * f) = a * f ^ (n % 2) := by
    split
    · rename_i h; simp [h]
    · simp [show n % 2 = 1 by omega]
  rw [e, mul_assoc, ← pow_two, ← pow_mul, ← pow_add, Nat.mod_add_div]

/-- Truncating signed division decreases the magnitude even at the minimum exponent. -/
theorem signed_scale_iteration (a f : ℝ) (n : ℤ) (hn : n ≠ 0) :
    (n.tdiv 2).natAbs < n.natAbs ∧
    (if n.tmod 2 = 0 then a else a * f) *
      (if n.tdiv 2 = 0 then f else f * f) ^ (n.tdiv 2).natAbs = a * f ^ n.natAbs := by
  have he : (n.tdiv 2).natAbs = n.natAbs / 2 := Int.natAbs_tdiv ..
  have hm : n.tmod 2 = 0 ↔ n.natAbs % 2 = 0 := by
    rw [← Int.natAbs_eq_zero, Int.natAbs_tmod]; rfl
  refine ⟨by omega, ?_⟩
  rw [← scale_iteration a f n.natAbs, ← he]
  simp only [hm]
  by_cases h : n.tdiv 2 = 0 <;> simp [h]

theorem scale_start (f : ℝ) (n : ℤ) :
    (if n < 0 then 1 / f else f) ^ n.natAbs = f ^ n := by
  cases n <;> simp [zpow_negSucc]

theorem scale_round_trip (hd : 0 ≤ d) (x rate : Quadratic d) (h : rate.norm ≠ 0) :
    ((x.mul rate).quotient rate).value = x.value := by
  have hn : (rate.norm : ℝ) ≠ 0 := by exact_mod_cast h
  rw [norm_value hd] at hn
  rw [quotient_value hd _ _ h, mul_value hd, mul_div_cancel_right₀ _ (left_ne_zero_of_mul hn)]

end Lemma.Ir.Quadratic
