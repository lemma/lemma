module
public import Specification.Ir.Quadratic
public import Proofs.Math.FitsOne
public import Mathlib.NumberTheory.Real.Irrational

@[expose] public section

namespace Lemma.Ir.Quadratic

variable {d : ℚ}

@[simp] theorem rational_value (a : ℚ) : (rational (d := d) a).value = a := by
  simp [value, rational]

@[simp] theorem root_value : (root d).value = Real.sqrt d := by
  simp [value, root]

theorem add_value (x y : Quadratic d) : (x.add y).value = x.value + y.value := by
  simp only [value, add, Rat.cast_add]
  ring

theorem sub_value (x y : Quadratic d) : (x.sub y).value = x.value - y.value := by
  simp only [value, sub, Rat.cast_sub]
  ring

theorem mul_value (hd : 0 ≤ d) (x y : Quadratic d) :
    (x.mul y).value = x.value * y.value := by
  simp only [value, mul, Rat.cast_add, Rat.cast_mul]
  linear_combination - (x.coefficient : ℝ) * y.coefficient *
    Real.sq_sqrt (show (0 : ℝ) ≤ d by exact_mod_cast hd)

theorem rebase_value {e k : ℚ} {x : Quadratic e} {y : Quadratic d}
    (h : x.rebase d k = some y) : y.value = x.value := by
  unfold rebase at h
  split at h
  · rename_i eq
    cases h
    simp only [value, Rat.cast_mul, Rat.cast_abs]
    rw [show (e : ℝ) = (k : ℝ) ^ 2 * d by exact_mod_cast eq,
      Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq_eq_abs, mul_assoc]
  · contradiction

theorem root_product (d k : ℚ) :
    ((root (k ^ 2 * d)).rebase d k).map (fun x => x.mul (root d)) =
      some (rational (|k| * d)) := by
  simp [root, rational, rebase, mul]

theorem conjugate_roots {a b : ℚ} (ha : 0 ≤ a) (hb : 0 ≤ b) :
    ((root a).value + (root b).value) * ((root a).value - (root b).value) =
      ((a - b : ℚ) : ℝ) := by
  rw [← sq_sub_sq, root_value, root_value, Real.sq_sqrt (by exact_mod_cast ha),
    Real.sq_sqrt (by exact_mod_cast hb), Rat.cast_sub]

private theorem sign_iff (a b : ℝ) :
    (if 0 ≤ b then 0 ≤ a ∨ a ^ 2 ≤ b ^ 2 else 0 ≤ a ∧ b ^ 2 ≤ a ^ 2) ↔
      0 ≤ a + b := by
  split
  · rename_i hb
    by_cases ha : 0 ≤ a
    · simp [ha, add_nonneg ha hb]
    rw [or_iff_right ha, ← neg_sq a, sq_le_sq₀ (by linarith) hb]
    constructor <;> intro h <;> linarith
  · rename_i hb
    by_cases ha : 0 ≤ a
    · rw [and_iff_right ha, ← neg_sq b, sq_le_sq₀ (by linarith) ha]
      constructor <;> intro h <;> linarith
    simp [ha, show ¬ 0 ≤ a + b by linarith]

theorem nonnegative_iff (hd : 0 ≤ d) (x : Quadratic d) :
    x.nonnegative ↔ 0 ≤ x.value := by
  have real : (0 : ℝ) ≤ d := by exact_mod_cast hd
  by_cases zero : d = 0
  · subst d
    simp [nonnegative, value, sq_nonneg, sq_nonpos_iff]
    intro _ h
    exact le_of_eq h.symm
  have pos := Real.sqrt_pos.2 (lt_of_le_of_ne real (by exact_mod_cast Ne.symm zero))
  unfold value nonnegative
  rw [← sign_iff, mul_pow, Real.sq_sqrt real]
  simp only [mul_nonneg_iff_of_pos_right pos]
  norm_cast

theorem le_iff (hd : 0 ≤ d) (x y : Quadratic d) : x.le y ↔ x.value ≤ y.value := by
  rw [le, nonnegative_iff hd, sub_value, sub_nonneg]

private theorem le_positive_square {a b : ℝ} (hb : 0 ≤ b) :
    (a ≤ 0 ∨ a * a ≤ b ^ 2) ↔ a ≤ b := by
  by_cases ha : a ≤ 0
  · simp [ha, ha.trans hb]
  rw [or_iff_right ha, ← sq, sq_le_sq₀ (le_of_not_ge ha) hb]

private theorem le_negative_square {a b : ℝ} (hb : b ≤ 0) :
    (a ≤ 0 ∧ b ^ 2 ≤ a * a) ↔ a ≤ b := by
  by_cases ha : a ≤ 0
  · rw [and_iff_right ha, ← sq, ← neg_sq a, ← neg_sq b,
      sq_le_sq₀ (neg_nonneg.mpr hb) (neg_nonneg.mpr ha), neg_le_neg_iff]
  simp [ha, show ¬ a ≤ b from fun h => ha (h.trans hb)]

theorem leAcross_iff {e : ℚ} (hd : 0 ≤ d) (he : 0 ≤ e)
    (x : Quadratic d) (y : Quadratic e) : x.leAcross y ↔ x.value ≤ y.value := by
  have square : ((y.coefficient ^ 2 * e : ℚ) : ℝ) =
      ((y.coefficient : ℝ) * Real.sqrt e) ^ 2 := by
    rw [mul_pow, Real.sq_sqrt (by exact_mod_cast he)]
    push_cast
    rfl
  simp only [leAcross, le_iff hd, mul_value hd, sub_value, rational_value,
    Rat.cast_zero, square]
  rw [show y.value = (y.constant : ℝ) + y.coefficient * Real.sqrt e from rfl,
    add_comm, ← sub_le_iff_le_add]
  split
  · rename_i h
    exact le_positive_square (mul_nonneg (by exact_mod_cast h) (Real.sqrt_nonneg _))
  · rename_i h
    exact le_negative_square
      (mul_nonpos_of_nonpos_of_nonneg (by exact_mod_cast le_of_not_ge h) (Real.sqrt_nonneg _))

theorem sameValue_iff {e : ℚ} (hd : 0 ≤ d) (he : 0 ≤ e)
    (x : Quadratic d) (y : Quadratic e) : x.sameValue y ↔ x.value = y.value := by
  rw [sameValue, leAcross_iff hd he, leAcross_iff he hd, le_antisymm_iff]

private theorem residual_sq (hd : 0 ≤ d) (x : Quadratic d) :
    (x.value - x.constant) ^ 2 = ((x.coefficient ^ 2 * d : ℚ) : ℝ) := by
  rw [value, add_sub_cancel_left, mul_pow, Real.sq_sqrt (by exact_mod_cast hd)]
  push_cast
  rfl

private theorem residual_negative (x : Quadratic d) (irr : Irrational x.value) :
    x.coefficient < 0 ↔ x.value - x.constant < 0 := by
  have ne := sub_ne_zero.mpr (irr.ne_rat x.constant)
  rw [value, add_sub_cancel_left] at ne ⊢
  have pos := lt_of_le_of_ne (Real.sqrt_nonneg (d : ℝ))
    (Ne.symm (right_ne_zero_of_mul ne))
  rw [← not_le, ← not_le (a := (0 : ℝ)), mul_nonneg_iff_of_pos_right pos]
  norm_cast

/-- Two distinct rational offsets for the same irrational would recover
that value as a rational by subtracting the two squared residuals. -/
theorem irrationalKey_iff {e : ℚ} (hd : 0 ≤ d) (he : 0 ≤ e)
    (x : Quadratic d) (y : Quadratic e) (ix : Irrational x.value) (iy : Irrational y.value) :
    x.irrationalKey = y.irrationalKey ↔ x.value = y.value := by
  have sx := residual_sq hd x
  have sy := residual_sq he y
  simp only [irrationalKey, Prod.mk.injEq, decide_eq_decide, residual_negative x ix,
    residual_negative y iy]
  constructor
  · rintro ⟨offset,signs,magnitudes⟩
    rw [offset, magnitudes, ← sy] at sx
    rw [offset] at signs
    rcases sq_eq_sq_iff_eq_or_eq_neg.mp sx with h | h
    · linarith
    rcases lt_or_ge (x.value - y.constant) 0 with lt | ge
    · have := signs.mp lt
      linarith
    have := mt signs.mpr (not_lt.mpr ge)
    linarith
  · intro eq
    rw [← eq] at sy ⊢
    have offsets : x.constant = y.constant := by
      by_contra neq
      apply ix.ne_rat ((x.coefficient ^ 2 * d - y.coefficient ^ 2 * e -
        x.constant ^ 2 + y.constant ^ 2) / (2 * (y.constant - x.constant)))
      push_cast at sx sy ⊢
      have diff : (y.constant : ℝ) - x.constant ≠ 0 :=
        sub_ne_zero.mpr (by exact_mod_cast Ne.symm neq)
      rw [eq_div_iff (mul_ne_zero (by norm_num) diff)]
      linear_combination sx - sy
    rw [offsets] at sx ⊢
    exact ⟨rfl, Iff.rfl, Rat.cast_injective (sx.symm.trans sy)⟩

theorem certifies_iff (hd : 0 ≤ d) (x : Quadratic d) (n : ℤ) :
    x.certifies n ↔ round (x.value * 10 ^ 28) = n := by
  rw [certifies, le_iff hd, le_iff hd, not_le, rational_value, rational_value,
    round_eq_iff, Set.mem_Ico]
  push_cast
  rw [div_le_iff₀ (by norm_num), lt_div_iff₀ (by norm_num)]

theorem preview (hd : 0 ≤ d) {x : Quadratic d} {n : ℤ} (h : x.certifies n) :
    rounded x.value = (n : ℚ) / 10 ^ 28 := by
  rw [rounded, (certifies_iff hd x n).mp h]

theorem reconstruct (d offset : ℚ) :
    (((root d).add (rational offset)).sub (rational offset)).mul (root d) = rational d := by
  simp [root, rational, add, sub, mul]

theorem checked_ok {x : Quadratic d} (h : x.within) : x.checked = .ok x := by
  simp [checked, h, not_lt.mpr h.1]

theorem reconstruction_negative {d : ℚ} (hd : d < 0) (offset : ℚ) :
    reconstruction d offset = .error .outsideDomain := by
  simp [reconstruction, checked, hd]
  rfl

theorem reconstruction_exact {d offset : ℚ} (hd : 0 ≤ d) (size : Fits d) (off : Fits offset) :
    reconstruction d offset = .ok (rational d) := by
  have zero : Fits 0 := ⟨by simp, by simpa using FUnit.fits_one.2⟩
  have one := FUnit.fits_one
  have first : (root d).within := ⟨hd,size,zero,one⟩
  have shifted : ((root d).add (rational offset)).within := by
    simpa [root, add, rational, within] using
      (show 0 ≤ d ∧ Fits d ∧ Fits offset ∧ Fits 1 from ⟨hd,size,off,one⟩)
  have diff : ((root d).add (rational offset)).sub (rational offset) = root d := by
    simp [root, add, sub, rational]
  have result : (rational (d := d) d).within := ⟨hd,size,size,zero⟩
  have product := reconstruct d offset
  rw [diff] at product
  unfold reconstruction
  rw [checked_ok first]
  simp only [Except.bind, Bind.bind, checked_ok first, checked_ok shifted, diff, product,
    checked_ok result]

theorem preview_root_two :
    (root 2).certifies 14142135623730950488016887242 := by
  norm_num [certifies, le, nonnegative, rational, sub, root]

theorem preview_shifted_two :
    ((root 2).add (rational 2)).certifies 34142135623730950488016887242 := by
  norm_num [certifies, le, nonnegative, rational, add, sub, root]

/-- The displayed decimal rounds down. Using it as the value changes a strict threshold. -/
theorem root_two_above_preview :
    ¬ (root 2).le (rational (14142135623730950488016887242 / 10 ^ 28)) := by
  norm_num [le, nonnegative, rational, sub, root]

end Lemma.Ir.Quadratic
