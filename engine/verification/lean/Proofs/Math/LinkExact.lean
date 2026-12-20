module
public import Proofs.Math.Rationals
public import Specification.Ir.Primitives

/-! The link of the exact arithmetic of `engine/src/core/math/rationals.rs` to the exact numbers of
`Specification.Ir.Primitives`.

A representation is `Rational.Valid` when it is a number in lowest terms, with a denominator that
is not zero, zero not negative, limbs without a zero at their end, and a numerator and a
denominator of at most 32768 bits. `Rational.toQ` is the rational number it stands for. For valid
operands every function returns (it does not panic and it ends), and what it returns is the exact
result when that `Fits`, and `TooLarge` when it does not. `Rational.Wf` is the same without the
limit, for the functions that decide it. -/

@[expose] public section

open Aeneas Aeneas.Std Result ControlFlow WP

namespace Lemma.Proofs

/-- `Fits` of the specification is the limit of `InLimit`. -/
theorem inLimit_iff_fits (q : ℚ) : InLimit q ↔ Ir.Fits q := by
  have h : (32768 : ℕ) = Ir.bits := rfl
  unfold InLimit Ir.Fits
  rw [h]
  exact and_congr Nat.size_le Nat.size_le

theorem Rational.Valid.wf {a : math.rationals.Rational} (h : Rational.Valid a) : Rational.Wf a :=
  Operand.wf h

theorem Rational.Valid.fits {a : math.rationals.Rational} (h : Rational.Valid a) :
    Ir.Fits (Rational.toQ a) :=
  (inLimit_iff_fits _).mp (Operand.fits h)

theorem Rational.valid_iff {a : math.rationals.Rational} :
    Rational.Valid a ↔ Rational.Wf a ∧ Ir.Fits (Rational.toQ a) :=
  ⟨fun h => ⟨h.wf, h.fits⟩, fun h => ⟨h.1, (inLimit_iff_fits _).mpr h.2⟩⟩

/-- A valid representation of a number is the only one. -/
theorem Rational.Valid.unique {a b : math.rationals.Rational} (ha : Rational.Valid a)
    (hb : Rational.Valid b) (h : Rational.toQ a = Rational.toQ b) : a = b :=
  (Rational.eq_iff ha.wf hb.wf).mpr h

/-- The result of a function of exact arithmetic: the number, a valid representation of it, when
it fits, and otherwise that it is too large. -/
def Exact.Is (q : ℚ) : math.rationals.Exact → Prop
  | .Value r => Rational.Valid r ∧ Rational.toQ r = q ∧ Ir.Fits q
  | .TooLarge => ¬ Ir.Fits q

theorem exactly_is {q : ℚ} {e : math.rationals.Exact} (h : Exactly q e) : Exact.Is q e := by
  cases e with
  | Value r =>
    obtain ⟨h1, h2, h3⟩ := h
    exact ⟨⟨h1, by rw [h2]; exact h3⟩, h2, (inLimit_iff_fits _).mp h3⟩
  | TooLarge => exact fun hf => h ((inLimit_iff_fits _).mpr hf)

/-- A step greater than zero. -/
theorem stepped_eq (k : ℚ → Ir.Sc) (d : Ir.Dimension) (r : ℚ → Int) {q s : ℚ} (hs : 0 < s) :
    Ir.stepped k d r q s = Ir.exact k d (r (q / s) * s) := by
  unfold Ir.stepped
  rw [ite_eq_left hs]

/-- A divisor that is not zero. -/
theorem divided_eq (k : ℚ → Ir.Sc) (d : Ir.Dimension) {q c : ℚ} (hc : c ≠ 0) :
    Ir.divided k d q c = Ir.exact k d q := by
  unfold Ir.divided
  rw [ite_eq_right hc]

/-! ### What the functions return -/

theorem rationals_add_ok {a b : math.rationals.Rational} (ha : Rational.Valid a)
    (hb : Rational.Valid b) :
    ∃ e, math.rationals.add a b = ok e ∧ Exact.Is (Rational.toQ a + Rational.toQ b) e := by
  obtain ⟨e, he, h⟩ := spec_imp_exists (add_spec ha hb)
  exact ⟨e, he, exactly_is h⟩

theorem rationals_subtract_ok {a b : math.rationals.Rational} (ha : Rational.Valid a)
    (hb : Rational.Valid b) :
    ∃ e, math.rationals.subtract a b = ok e ∧ Exact.Is (Rational.toQ a - Rational.toQ b) e := by
  obtain ⟨e, he, h⟩ := spec_imp_exists (subtract_spec ha hb)
  exact ⟨e, he, exactly_is h⟩

theorem rationals_multiply_ok {a b : math.rationals.Rational} (ha : Rational.Valid a)
    (hb : Rational.Valid b) :
    ∃ e, math.rationals.multiply a b = ok e ∧ Exact.Is (Rational.toQ a * Rational.toQ b) e := by
  obtain ⟨e, he, h⟩ := spec_imp_exists (multiply_spec ha hb)
  exact ⟨e, he, exactly_is h⟩

theorem rationals_divide_ok {a b : math.rationals.Rational} (ha : Rational.Valid a)
    (hb : Rational.Valid b) (hz : Rational.toQ b ≠ 0) :
    ∃ e, math.rationals.divide a b = ok e ∧ Exact.Is (Rational.toQ a / Rational.toQ b) e := by
  obtain ⟨e, he, h⟩ := spec_imp_exists (divide_spec ha hb hz)
  exact ⟨e, he, exactly_is h⟩

theorem rationals_modulo_ok {a b : math.rationals.Rational} (ha : Rational.Valid a)
    (hb : Rational.Valid b) (hz : Rational.toQ b ≠ 0) :
    ∃ e, math.rationals.modulo a b = ok e ∧
      Exact.Is (Rational.toQ a - Rational.toQ b * ⌊Rational.toQ a / Rational.toQ b⌋) e := by
  obtain ⟨e, he, h⟩ := spec_imp_exists (modulo_spec ha hb hz)
  exact ⟨e, he, exactly_is h⟩

theorem rationals_round_ok {a s : math.rationals.Rational} (ha : Rational.Valid a)
    (hs : Rational.Valid s) (h0 : 0 < Rational.toQ s) :
    ∃ e, math.rationals.round a s = ok e ∧
      Exact.Is (Ir.nearest (Rational.toQ a / Rational.toQ s) * Rational.toQ s) e := by
  obtain ⟨e, he, h⟩ := spec_imp_exists (round_spec ha hs h0)
  exact ⟨e, he, exactly_is h⟩

theorem rationals_floor_ok {a s : math.rationals.Rational} (ha : Rational.Valid a)
    (hs : Rational.Valid s) (h0 : 0 < Rational.toQ s) :
    ∃ e, math.rationals.floor a s = ok e ∧
      Exact.Is (Int.floor (Rational.toQ a / Rational.toQ s) * Rational.toQ s) e := by
  obtain ⟨e, he, h⟩ := spec_imp_exists (floor_spec ha hs h0)
  exact ⟨e, he, exactly_is h⟩

theorem rationals_ceiling_ok {a s : math.rationals.Rational} (ha : Rational.Valid a)
    (hs : Rational.Valid s) (h0 : 0 < Rational.toQ s) :
    ∃ e, math.rationals.ceiling a s = ok e ∧
      Exact.Is (Int.ceil (Rational.toQ a / Rational.toQ s) * Rational.toQ s) e := by
  obtain ⟨e, he, h⟩ := spec_imp_exists (ceiling_spec ha hs h0)
  exact ⟨e, he, exactly_is h⟩

/-- The power with an exponent that is a whole number, `k`; not zero to a negative one. -/
theorem rationals_power_ok {a e : math.rationals.Rational} (ha : Rational.Valid a)
    (he : Rational.Valid e) {k : ℤ} (hk : Rational.toQ e = k)
    (hz : Rational.toQ a ≠ 0 ∨ 0 ≤ k) :
    ∃ x, math.rationals.power a e = ok x ∧ Exact.Is (Rational.toQ a ^ k) x := by
  obtain ⟨x, hx, h⟩ := spec_imp_exists (power_spec ha he hk hz)
  exact ⟨x, hx, exactly_is h⟩

theorem rationals_compare_ok {a b : math.rationals.Rational} (ha : Rational.Valid a)
    (hb : Rational.Valid b) :
    ∃ o, math.rationals.compare a b = ok o ∧ OrderOf (Rational.toQ a) (Rational.toQ b) o :=
  spec_imp_exists (compare_spec ha hb)

theorem rationals_fits_ok {a : math.rationals.Rational} (ha : Rational.Wf a) :
    ∃ b, math.rationals.fits a = ok b ∧ (b = true ↔ Ir.Fits (Rational.toQ a)) := by
  obtain ⟨b, hb, h⟩ := spec_imp_exists (fits_spec ha)
  exact ⟨b, hb, h.trans (inLimit_iff_fits _)⟩

theorem rationals_absolute_ok {a : math.rationals.Rational} (ha : Rational.Valid a) :
    ∃ r, math.rationals.absolute a = ok r ∧ Rational.Valid r ∧
      Rational.toQ r = |Rational.toQ a| := by
  obtain ⟨r, hr, h1, h2⟩ := spec_imp_exists (absolute_spec ha.wf)
  refine ⟨r, hr, ?_, h2⟩
  have := Operand.fits ha
  exact ⟨h1, by rw [h2]; exact (fits_abs).mpr this⟩

theorem rationals_is_zero_ok {a : math.rationals.Rational} (ha : Rational.Wf a) :
    ∃ b, math.rationals.is_zero a = ok b ∧ (b = true ↔ Rational.toQ a = 0) :=
  spec_imp_exists (is_zero_rational_spec ha)

theorem rationals_is_negative_ok {a : math.rationals.Rational} (ha : Rational.Wf a) :
    ∃ b, math.rationals.is_negative a = ok b ∧ (b = true ↔ Rational.toQ a < 0) :=
  spec_imp_exists (is_negative_spec ha)

theorem rationals_is_integer_ok {a : math.rationals.Rational} (ha : Rational.Wf a) :
    ∃ b, math.rationals.is_integer a = ok b ∧ (b = true ↔ ∃ n : ℤ, Rational.toQ a = n) :=
  spec_imp_exists (is_integer_spec ha)

theorem rationals_zero_ok :
    ∃ r, math.rationals.zero = ok r ∧ Rational.Valid r ∧ Rational.toQ r = 0 :=
  spec_imp_exists zero_rational_spec

theorem rationals_one_ok :
    ∃ r, math.rationals.one = ok r ∧ Rational.Valid r ∧ Rational.toQ r = 1 :=
  spec_imp_exists one_rational_spec

theorem rationals_from_i64_ok (x : I64) :
    ∃ r, math.rationals.from_i64 x = ok r ∧ Rational.Valid r ∧ Rational.toQ r = x.val :=
  spec_imp_exists (from_i64_spec x)

end Lemma.Proofs
