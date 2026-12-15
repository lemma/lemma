module
public import Proofs.Math.Wide

/-! The division of numbers below `2^256` (`engine/src/core/math/wide.rs`: `divide_bits`, `divide`), one
bit of the dividend at a time, the highest first. -/

@[expose] public section

open Aeneas Aeneas.Std Result ControlFlow WP

namespace Lemma.Proofs

/-- The bits of a number that the loop has shifted in after `i` steps. -/
def shiftedIn (A i : ℕ) : ℕ := A / 2 ^ (256 - i)

/-- One more bit of the dividend: twice the number so far, and the bit. -/
theorem shiftedIn_succ (A i : ℕ) (hi : i < 256) :
    shiftedIn A (i + 1) = 2 * shiftedIn A i + shiftedIn A (i + 1) % 2 := by
  unfold shiftedIn
  have he : 256 - i = (256 - (i + 1)) + 1 := by omega
  rw [he, Nat.pow_succ, ← Nat.div_div_eq_div_mul]
  have := Nat.div_add_mod (A / 2 ^ (256 - (i + 1))) 2
  omega

theorem shiftedIn_lt (A i : ℕ) (hA : A < 2 ^ 256) (hi : i ≤ 256) : shiftedIn A i < 2 ^ i := by
  unfold shiftedIn
  rw [Nat.div_lt_iff_lt_mul (by positivity), ← Nat.pow_add, Nat.add_sub_cancel' hi]
  exact hA

/-- The highest bit of what is left of the dividend is the next bit. -/
theorem top_of_shifted (A i : ℕ) (hi : i < 256) :
    (A * 2 ^ i % 2 ^ 256) / 2 ^ 255 = shiftedIn A (i + 1) % 2 := by
  unfold shiftedIn
  have h1 : (2 : ℕ) ^ 256 = 2 ^ 255 * 2 := by norm_num
  rw [h1, Nat.mod_mul_right_div_self]
  have h2 : (2 : ℕ) ^ 255 = 2 ^ (256 - (i + 1)) * 2 ^ i := by
    rw [← Nat.pow_add]; congr 1; omega
  rw [h2, Nat.mul_div_mul_right _ _ (by positivity)]

/-- What is left of the dividend, shifted by one more bit. -/
theorem shifted_succ (A i : ℕ) :
    2 * (A * 2 ^ i % 2 ^ 256 % 2 ^ 255) = A * 2 ^ (i + 1) % 2 ^ 256 := by
  rw [Nat.mod_mod_of_dvd _ (by norm_num : 2 ^ 255 ∣ 2 ^ 256)]
  have h : (2 : ℕ) ^ 256 = 2 * 2 ^ 255 := by norm_num
  rw [h, ← Nat.mul_mod_mul_left, Nat.pow_succ]
  ring_nf

/-- One step of long division in base two. -/
theorem divide_bit (P B t : ℕ) (hB : 0 < B) :
    (2 * (P % B) + t < B → (2 * P + t) / B = 2 * (P / B) ∧ (2 * P + t) % B = 2 * (P % B) + t) ∧
      (B ≤ 2 * (P % B) + t → t ≤ 1 →
        (2 * P + t) / B = 2 * (P / B) + 1 ∧ (2 * P + t) % B = 2 * (P % B) + t - B) := by
  have hd := Nat.div_add_mod P B
  have hm := Nat.mod_lt P hB
  constructor
  · intro h
    refine (Nat.div_mod_unique hB).mpr ⟨?_, h⟩
    rw [Nat.mul_left_comm]
    omega
  · intro h ht
    refine (Nat.div_mod_unique hB).mpr ⟨?_, by omega⟩
    rw [Nat.mul_add, Nat.mul_left_comm]
    omega

theorem divide_bits_spec (a b : math.wide.Wide) (hb0 : 0 < Wide.value b)
    (hb : Wide.value b < 2 ^ 255) :
    math.wide.divide_bits a b ⦃ d => Wide.value d.quotient = Wide.value a / Wide.value b ∧
      Wide.value d.remainder = Wide.value a % Wide.value b ⦄ := by
  unfold math.wide.divide_bits
  have hA := Wide.value_lt a
  step as ⟨z, hz⟩
  have hloop : math.wide.divide_bits_loop b a z z 0#u32 ⦃ q r =>
      Wide.value q = Wide.value a / Wide.value b ∧ Wide.value r = Wide.value a % Wide.value b ⦄ := by
    unfold math.wide.divide_bits_loop
    apply loop.spec_decr_nat
      (measure := fun (p : math.wide.Wide × math.wide.Wide × math.wide.Wide × U32) =>
        256 - p.2.2.2.val)
      (inv := fun p => p.2.2.2.val ≤ 256 ∧
        Wide.value p.1 = Wide.value a * 2 ^ p.2.2.2.val % 2 ^ 256 ∧
        Wide.value p.2.1 = shiftedIn (Wide.value a) p.2.2.2.val / Wide.value b ∧
        Wide.value p.2.2.1 = shiftedIn (Wide.value a) p.2.2.2.val % Wide.value b)
    · rintro ⟨work, quotient, rest, i⟩ ⟨hi, hw, hq, hr⟩
      simp only at hi hw hq hr ⊢
      unfold math.wide.divide_bits_loop.body
      split_ifs with hlt
      · have hi' : i.val < 256 := by scalar_tac
        have hrest : Wide.value rest < Wide.value b := by rw [hr]; exact Nat.mod_lt _ hb0
        have htop := top_of_shifted (Wide.value a) i.val hi'
        have hstep := shiftedIn_succ (Wide.value a) i.val hi'
        have hP := shiftedIn_lt (Wide.value a) i.val hA (by omega)
        have hbit : shiftedIn (Wide.value a) (i.val + 1) % 2 ≤ 1 := by omega
        step as ⟨t, ht⟩
        rw [hw, htop] at ht
        have hrest255 : Wide.value rest < 2 ^ 255 := lt_trans hrest hb
        have htb : t.val ≤ 1 := by rw [ht]; exact hbit
        step with wide_doubled_spec rest t hrest255 htb as ⟨rest1, hrest1⟩
        step as ⟨w, hwv⟩
        have hw255 : Wide.value w < 2 ^ 255 := by rw [hwv]; exact Nat.mod_lt _ (by positivity)
        step with wide_doubled_spec w 0#u128 hw255 (by simp) as ⟨work1, hwork1⟩
        step as ⟨o, ho⟩
        step as ⟨c, hc⟩
        have hqle : Wide.value quotient < 2 ^ 255 := by
          rw [hq]
          have : 2 ^ i.val ≤ 2 ^ 255 := Nat.pow_le_pow_right (by norm_num) (by omega)
          have := Nat.div_le_self (shiftedIn (Wide.value a) i.val) (Wide.value b)
          omega
        have hdb := divide_bit (shiftedIn (Wide.value a) i.val) (Wide.value b)
          (shiftedIn (Wide.value a) (i.val + 1) % 2) hb0
        rw [← hstep, ← hq, ← hr] at hdb
        split_ifs with hcl
        · have hlo : Wide.value rest1 < Wide.value b := by
            have := hc.mp hcl; rw [this] at ho; exact ho
          step as ⟨q2, hq2⟩
          step as ⟨i2, hi2⟩
          rw [hrest1, ht] at hlo
          obtain ⟨hd1, hd2⟩ := hdb.1 hlo
          refine ⟨by omega, ?_, ?_, ?_, by omega⟩
          · rw [hwork1, hwv, hw, hi2, ← shifted_succ]; simp
          · rw [hq2, hi2, hd1]; simp
          · rw [hrest1, hi2, hd2, ht]
        · have hge : Wide.value b ≤ Wide.value rest1 := by
            cases o with
            | Less => exact absurd (hc.mpr rfl) hcl
            | Equal => simp only [OrderOf] at ho; omega
            | Greater => simp only [OrderOf] at ho; omega
          step as ⟨r3, hr3⟩
          step as ⟨q2, hq2⟩
          step as ⟨i2, hi2⟩
          rw [hrest1, ht] at hge
          obtain ⟨hd1, hd2⟩ := hdb.2 hge hbit
          refine ⟨by omega, ?_, ?_, ?_, by omega⟩
          · rw [hwork1, hwv, hw, hi2, ← shifted_succ]; simp
          · rw [hq2, hi2, hd1]
          · rw [hr3, hrest1, hi2, hd2, ht]
      · have hi' : i.val = 256 := by scalar_tac
        simp only [spec_ok, uncurry']
        rw [hq, hr, hi']
        simp [shiftedIn]
    · have hA' : Wide.value a < 115792089237316195423570985008687907853269984665640564039457584007913129639936 := by simpa using hA
      simp only
      refine ⟨by simp, ?_, ?_, ?_⟩
      · simp [Nat.mod_eq_of_lt hA']
      · rw [hz]; simp [shiftedIn, Nat.div_eq_of_lt hA']
      · rw [hz]; simp [shiftedIn, Nat.div_eq_of_lt hA']
  step with hloop as ⟨q, r, hq, hr⟩
  exact ⟨hq, hr⟩

@[step]
theorem wide_divide_spec (a b : math.wide.Wide) (hb0 : 0 < Wide.value b)
    (hb : Wide.value b < 2 ^ 255) :
    math.wide.divide a b ⦃ d => Wide.value d.quotient = Wide.value a / Wide.value b ∧
      Wide.value d.remainder = Wide.value a % Wide.value b ⦄ := by
  unfold math.wide.divide
  split_ifs with h1 h2
  · have ha : Wide.value a = a.low.val := by unfold Wide.value; scalar_tac
    have hb' : Wide.value b = b.low.val := by unfold Wide.value; scalar_tac
    rw [hb'] at hb0 hb
    rw [ha, hb']
    have hne : b.low ≠ 0#u128 := by intro h0; rw [h0] at hb0; simp at hb0
    step as ⟨x, hx⟩
    step as ⟨w, hw⟩
    step as ⟨y, hy⟩
    step as ⟨w1, hw1⟩
    exact ⟨by rw [hw, hx], by rw [hw1, hy]⟩
  · exact divide_bits_spec a b hb0 hb
  · exact divide_bits_spec a b hb0 hb

end Lemma.Proofs
