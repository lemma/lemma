module
public import Proofs.Math.NaturalsMachine

/-! Natural numbers below `2^256` in two halves of 128 bits (`engine/src/core/math/wide.rs`): the
number, and what the functions without loops give. -/

@[expose] public section

open Aeneas Aeneas.Std Result ControlFlow WP

namespace Lemma.Proofs

/-- The number that two halves stand for. -/
def Wide.value (a : math.wide.Wide) : ℕ := a.high.val * 2 ^ 128 + a.low.val

theorem u128_lt (x : U128) : x.val < 2 ^ 128 := by scalar_tac

theorem Wide.value_lt (a : math.wide.Wide) : Wide.value a < 2 ^ 256 := by
  have := u128_lt a.high
  have := u128_lt a.low
  unfold Wide.value
  omega

@[step]
theorem is_less_order_spec (o : math.orders.Order) :
    math.orders.is_less o ⦃ b => b = true ↔ o = .Less ⦄ := by
  cases o <;> simp [math.orders.is_less]

@[step]
theorem is_greater_order_spec (o : math.orders.Order) :
    math.orders.is_greater o ⦃ b => b = true ↔ o = .Greater ⦄ := by
  cases o <;> simp [math.orders.is_greater]

@[step]
theorem wide_from_u128_spec (x : U128) :
    math.wide.from_u128 x ⦃ r => Wide.value r = x.val ⦄ := by
  unfold math.wide.from_u128
  simp [Wide.value]

@[step]
theorem wide_is_zero_spec (a : math.wide.Wide) :
    math.wide.is_zero a ⦃ r => r = true ↔ Wide.value a = 0 ⦄ := by
  unfold math.wide.is_zero Wide.value
  split_ifs with h
  · have : a.high.val = 0 := by scalar_tac
    simp only [spec_ok, decide_eq_true_eq, this, zero_mul, zero_add]
    constructor
    · intro h; rw [h]; rfl
    · intro h; scalar_tac
  · have : a.high.val ≠ 0 := fun h0 => h (by scalar_tac)
    simp only [spec_ok, Bool.false_eq_true, false_iff]
    intro h0
    have : 0 < a.high.val * 2 ^ 128 := Nat.mul_pos (by omega) (by positivity)
    omega

@[step]
theorem wide_is_one_spec (a : math.wide.Wide) :
    math.wide.is_one a ⦃ r => r = true ↔ Wide.value a = 1 ⦄ := by
  unfold math.wide.is_one Wide.value
  split_ifs with h
  · have : a.high.val = 0 := by scalar_tac
    simp only [spec_ok, decide_eq_true_eq, this, zero_mul, zero_add]
    constructor
    · intro h; rw [h]; rfl
    · intro h; scalar_tac
  · have : a.high.val ≠ 0 := fun h0 => h (by scalar_tac)
    simp only [spec_ok, Bool.false_eq_true, false_iff]
    intro h0
    have : 2 ^ 128 ≤ a.high.val * 2 ^ 128 := Nat.le_mul_of_pos_left _ (by omega)
    omega

@[step]
theorem wide_below_top_spec (a : math.wide.Wide) :
    math.wide.below_top a ⦃ r => r = true ↔ Wide.value a < 2 ^ 127 ⦄ := by
  unfold math.wide.below_top Wide.value
  split_ifs with h
  · have : a.high.val = 0 := by scalar_tac
    simp only [spec_ok, decide_eq_true_eq, this, zero_mul, zero_add, math.wide.TOP]
    constructor <;> intro h <;> scalar_tac
  · have : a.high.val ≠ 0 := fun h0 => h (by scalar_tac)
    simp only [spec_ok, Bool.false_eq_true, false_iff, not_lt]
    have : 2 ^ 128 ≤ a.high.val * 2 ^ 128 := Nat.le_mul_of_pos_left _ (by omega)
    omega

@[step]
theorem wide_is_even_spec (a : math.wide.Wide) :
    math.wide.is_even a ⦃ r => r = true ↔ Wide.value a % 2 = 0 ⦄ := by
  unfold math.wide.is_even Wide.value
  step as ⟨i, hi⟩
  simp only [bne_iff_ne, ne_eq]
  constructor
  · intro h
    have : i.val ≠ 1 := fun h1 => h (by scalar_tac)
    omega
  · intro h h1
    have : i.val = 1 := by rw [h1]; rfl
    omega

@[step]
theorem compare_halves_spec (a b : U128) :
    math.wide.compare_halves a b ⦃ o => OrderOf a.val b.val o ⦄ := by
  unfold math.wide.compare_halves
  split_ifs with h1 h2 <;> simp only [spec_ok, OrderOf] <;> scalar_tac

@[step]
theorem wide_compare_spec (a b : math.wide.Wide) :
    math.wide.compare a b ⦃ o => OrderOf (Wide.value a) (Wide.value b) o ⦄ := by
  unfold math.wide.compare
  have := u128_lt a.low
  have := u128_lt b.low
  step as ⟨o, ho⟩
  cases o with
  | Less =>
    simp only [OrderOf, spec_ok] at ho ⊢
    unfold Wide.value
    omega
  | Equal =>
    simp only [OrderOf] at ho
    step as ⟨p, hp⟩
    cases p <;> simp only [OrderOf] at hp ⊢ <;> unfold Wide.value <;> omega
  | Greater =>
    simp only [OrderOf, spec_ok] at ho ⊢
    unfold Wide.value
    omega

@[step]
theorem wide_add_spec (a b : math.wide.Wide) (h : Wide.value a + Wide.value b < 2 ^ 256) :
    math.wide.add a b ⦃ r => Wide.value r = Wide.value a + Wide.value b ⦄ := by
  unfold math.wide.add
  simp only [math.wide.ALL]
  unfold Wide.value at h ⊢
  have := u128_lt a.low
  have := u128_lt b.low
  step*

@[step]
theorem wide_subtract_spec (a b : math.wide.Wide) (h : Wide.value b ≤ Wide.value a) :
    math.wide.subtract a b ⦃ r => Wide.value r = Wide.value a - Wide.value b ⦄ := by
  unfold math.wide.subtract
  simp only [math.wide.ALL]
  unfold Wide.value at h ⊢
  have := u128_lt a.low
  have := u128_lt b.low
  step*

@[step]
theorem wide_half_spec (a : math.wide.Wide) :
    math.wide.half a ⦃ r => Wide.value r = Wide.value a / 2 ⦄ := by
  unfold math.wide.half
  simp only [math.wide.TOP]
  unfold Wide.value
  have := u128_lt a.low
  have := u128_lt a.high
  step*

@[step]
theorem wide_doubled_spec (a : math.wide.Wide) (bit : U128) (h : Wide.value a < 2 ^ 255)
    (hb : bit.val ≤ 1) :
    math.wide.doubled a bit ⦃ r => Wide.value r = 2 * Wide.value a + bit.val ⦄ := by
  unfold math.wide.doubled
  simp only [math.wide.TOP]
  unfold Wide.value at h ⊢
  have := u128_lt a.low
  have := u128_lt a.high
  step*

@[step]
theorem wide_top_bit_spec (a : math.wide.Wide) :
    math.wide.top_bit a ⦃ r => r.val = Wide.value a / 2 ^ 255 ⦄ := by
  unfold math.wide.top_bit
  simp only [math.wide.TOP]
  unfold Wide.value
  have := u128_lt a.low
  step*

@[step]
theorem wide_without_top_spec (a : math.wide.Wide) :
    math.wide.without_top a ⦃ r => Wide.value r = Wide.value a % 2 ^ 255 ⦄ := by
  unfold math.wide.without_top
  simp only [math.wide.TOP]
  unfold Wide.value
  have := u128_lt a.low
  step*

/-- The product of two numbers below `2^128` from the products of their halves of 64 bits. -/
theorem product_halves (al ah bl bh : ℕ) :
    (ah * bh + al * bh / 2 ^ 64 + ah * bl / 2 ^ 64 +
        (al * bl / 2 ^ 64 + al * bh % 2 ^ 64 + ah * bl % 2 ^ 64) / 2 ^ 64) * 2 ^ 128 +
      (al * bl % 2 ^ 64 + (al * bl / 2 ^ 64 + al * bh % 2 ^ 64 + ah * bl % 2 ^ 64) % 2 ^ 64 *
        2 ^ 64) = (ah * 2 ^ 64 + al) * (bh * 2 ^ 64 + bl) := by
  have e3 := Nat.div_add_mod (al * bl) (2 ^ 64)
  have e4 := Nat.div_add_mod (al * bh) (2 ^ 64)
  have e5 := Nat.div_add_mod (ah * bl) (2 ^ 64)
  have e6 := Nat.div_add_mod (al * bl / 2 ^ 64 + al * bh % 2 ^ 64 + ah * bl % 2 ^ 64) (2 ^ 64)
  generalize al * bl / 2 ^ 64 = q3 at *
  generalize al * bh / 2 ^ 64 = q4 at *
  generalize ah * bl / 2 ^ 64 = q5 at *
  generalize al * bl % 2 ^ 64 = r3 at *
  generalize al * bh % 2 ^ 64 = r4 at *
  generalize ah * bl % 2 ^ 64 = r5 at *
  generalize (q3 + r4 + r5) / 2 ^ 64 = q6 at *
  generalize (q3 + r4 + r5) % 2 ^ 64 = r6 at *
  zify at e3 e4 e5 e6 ⊢
  linear_combination e3 + 2 ^ 64 * e4 + 2 ^ 64 * e5 + 2 ^ 64 * e6

@[step]
theorem wide_product_spec (a b : U128) :
    math.wide.product a b ⦃ r => Wide.value r = a.val * b.val ⦄ := by
  unfold math.wide.product
  simp only [math.wide.HALF]
  have ha := u128_lt a
  have hb := u128_lt b
  have hab : a.val * b.val < 2 ^ 256 := by
    have := Nat.mul_lt_mul'' ha hb
    omega
  step as ⟨a_low, h1⟩
  step as ⟨a_high, h2⟩
  step as ⟨b_low, h3⟩
  step as ⟨b_high, h4⟩
  have hal : a_low.val < 2 ^ 64 := by rw [h1]; omega
  have hah : a_high.val < 2 ^ 64 := by rw [h2]; omega
  have hbl : b_low.val < 2 ^ 64 := by rw [h3]; omega
  have hbh : b_high.val < 2 ^ 64 := by rw [h4]; omega
  have p1 : a_low.val * b_low.val < 2 ^ 128 := by
    have := Nat.mul_lt_mul'' hal hbl; omega
  have p2 : a_low.val * b_high.val < 2 ^ 128 := by
    have := Nat.mul_lt_mul'' hal hbh; omega
  have p3 : a_high.val * b_low.val < 2 ^ 128 := by
    have := Nat.mul_lt_mul'' hah hbl; omega
  have p4 : a_high.val * b_high.val < 2 ^ 128 := by
    have := Nat.mul_lt_mul'' hah hbh; omega
  have hid := product_halves a_low.val a_high.val b_low.val b_high.val
  have ha' : a_high.val * 2 ^ 64 + a_low.val = a.val := by
    rw [h1, h2, show (2 : ℕ) ^ 64 = 18446744073709551616 by norm_num]
    exact Nat.div_add_mod' _ _
  have hb' : b_high.val * 2 ^ 64 + b_low.val = b.val := by
    rw [h3, h4, show (2 : ℕ) ^ 64 = 18446744073709551616 by norm_num]
    exact Nat.div_add_mod' _ _
  rw [ha', hb'] at hid
  step*
  simp only [Wide.value] at *
  scalar_tac

end Lemma.Proofs
