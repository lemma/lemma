module
public import Proofs.Math.WideDivide

/-! The greatest common divisor of numbers below `2^256` (`engine/src/core/math/wide.rs`: `odd_part`,
`times_two_to`, `gcd_odd`, `gcd`), a binary gcd. -/

@[expose] public section

open Aeneas Aeneas.Std Result ControlFlow WP

namespace Lemma.Proofs

/-- An odd number has no factor two in common with any power of two. -/
theorem gcd_odd_cancel (x y k : ℕ) (hx : x % 2 = 1) : Nat.gcd x (y * 2 ^ k) = Nat.gcd x y :=
  Nat.Coprime.gcd_mul_right_cancel_right y
    (Nat.Coprime.pow_left k (Nat.coprime_two_left.mpr (Nat.odd_iff.mpr hx)))

theorem odd_part_spec (a : math.wide.Wide) (ha : 0 < Wide.value a) :
    math.wide.odd_part a ⦃ r => Wide.value r % 2 = 1 ∧ ∃ k, Wide.value a = Wide.value r * 2 ^ k ⦄ := by
  unfold math.wide.odd_part math.wide.odd_part_loop
  apply loop.spec_decr_nat (measure := fun x => Wide.value x)
    (inv := fun x => 0 < Wide.value x ∧ ∃ k, Wide.value a = Wide.value x * 2 ^ k)
  · rintro x ⟨hx, k, hk⟩
    unfold math.wide.odd_part_loop.body
    step as ⟨e, he⟩
    split_ifs with h
    · have h0 := he.mp h
      step as ⟨x1, hx1⟩
      have hm : Wide.value x = 2 * (Wide.value x / 2) := by omega
      refine ⟨by omega, ⟨k + 1, ?_⟩, by omega⟩
      rw [hk, hx1, pow_succ]
      conv_lhs => rw [hm]
      ring
    · have h1 : Wide.value x % 2 ≠ 0 := fun h0 => h (he.mpr h0)
      simp only [spec_ok]
      exact ⟨by omega, k, hk⟩
  · exact ⟨ha, 0, by simp⟩

theorem times_two_to_spec (a : math.wide.Wide) (count : U32)
    (h : Wide.value a * 2 ^ count.val < 2 ^ 256) :
    math.wide.times_two_to a count ⦃ r => Wide.value r = Wide.value a * 2 ^ count.val ⦄ := by
  unfold math.wide.times_two_to math.wide.times_two_to_loop
  apply loop.spec_decr_nat (measure := fun (p : math.wide.Wide × U32) => p.2.val)
    (inv := fun p => Wide.value p.1 * 2 ^ p.2.val = Wide.value a * 2 ^ count.val)
  · rintro ⟨x, i⟩ hx
    simp only at hx ⊢
    unfold math.wide.times_two_to_loop.body
    split_ifs with hi
    · have hi0 : 0 < i.val := by scalar_tac
      have hp : 2 ^ i.val = 2 ^ (i.val - 1) * 2 := by
        rw [← pow_succ]; congr 1; omega
      have hx255 : Wide.value x < 2 ^ 255 := by
        have h2 : Wide.value x * 2 ≤ Wide.value x * 2 ^ i.val := by
          rw [hp]; exact Nat.mul_le_mul_left _ (Nat.le_mul_of_pos_left _ (by positivity))
        have h256 : (2 : ℕ) ^ 256 = 2 ^ 255 * 2 := by norm_num
        omega
      step with wide_doubled_spec x 0#u128 hx255 (by simp) as ⟨x1, hx1⟩
      step as ⟨i1, hi1⟩
      refine ⟨?_, by omega⟩
      rw [hx1, hi1, ← hx, hp]
      ring
    · have hi0 : i.val = 0 := by scalar_tac
      rw [hi0] at hx
      simpa using hx
  · simp

theorem gcd_odd_spec (a b : math.wide.Wide) (ha : Wide.value a % 2 = 1) :
    math.wide.gcd_odd a b ⦃ r => Wide.value r = Nat.gcd (Wide.value a) (Wide.value b) ⦄ := by
  unfold math.wide.gcd_odd math.wide.gcd_odd_loop
  apply loop.spec_decr_nat
    (measure := fun (p : math.wide.Wide × math.wide.Wide) => Wide.value p.1 + Wide.value p.2)
    (inv := fun p => Wide.value p.1 % 2 = 1 ∧
      Nat.gcd (Wide.value p.1) (Wide.value p.2) = Nat.gcd (Wide.value a) (Wide.value b))
  · rintro ⟨x, y⟩ ⟨hx, hg⟩
    simp only at hx hg ⊢
    unfold math.wide.gcd_odd_loop.body
    step as ⟨z, hz⟩
    split_ifs with h
    · have hy : Wide.value y = 0 := hz.mp h
      simp only [spec_ok]
      rw [← hg, hy, Nat.gcd_zero_right]
    · have hy : 0 < Wide.value y := by
        have : Wide.value y ≠ 0 := fun h0 => h (hz.mpr h0)
        omega
      step with odd_part_spec y hy as ⟨odd, hodd, k, hk⟩
      have hle : Wide.value odd ≤ Wide.value y := by
        rw [hk]; exact Nat.le_mul_of_pos_right _ (by positivity)
      have hgo : Nat.gcd (Wide.value x) (Wide.value odd) = Nat.gcd (Wide.value a) (Wide.value b) := by
        rw [← hg, hk, gcd_odd_cancel _ _ _ hx]
      step as ⟨o, ho⟩
      step as ⟨c, hc⟩
      split_ifs with hcg
      · have hgt : Wide.value odd < Wide.value x := by
          have := hc.mp hcg; rw [this] at ho; exact ho
        step as ⟨y1, hy1⟩
        refine ⟨hodd, ?_, by omega⟩
        rw [hy1, Nat.gcd_sub_self_right (by omega), Nat.gcd_comm, hgo]
      · have hle' : Wide.value x ≤ Wide.value odd := by
          cases o with
          | Less => simp only [OrderOf] at ho; omega
          | Equal => simp only [OrderOf] at ho; omega
          | Greater => exact absurd (hc.mpr rfl) hcg
        step as ⟨y1, hy1⟩
        refine ⟨hx, ?_, by omega⟩
        rw [hy1, Nat.gcd_sub_self_right hle', hgo]
  · exact ⟨ha, rfl⟩

theorem gcd_loop_spec (a b : math.wide.Wide) (ha : 0 < Wide.value a) :
    math.wide.gcd_loop a b 0#u32 ⦃ x y t =>
      0 < Wide.value x ∧ ¬ (Wide.value x % 2 = 0 ∧ Wide.value y % 2 = 0) ∧
        Wide.value x * 2 ^ t.val = Wide.value a ∧ Wide.value y * 2 ^ t.val = Wide.value b ⦄ := by
  unfold math.wide.gcd_loop
  have hA := Wide.value_lt a
  apply loop.spec_decr_nat
    (measure := fun (p : math.wide.Wide × math.wide.Wide × U32) => Wide.value p.1)
    (inv := fun p => 0 < Wide.value p.1 ∧
      Wide.value p.1 * 2 ^ p.2.2.val = Wide.value a ∧ Wide.value p.2.1 * 2 ^ p.2.2.val = Wide.value b)
  · rintro ⟨x, y, t⟩ ⟨hx, hxa, hyb⟩
    simp only at hx hxa hyb ⊢
    unfold math.wide.gcd_loop.body
    step as ⟨e, he⟩
    split_ifs with h
    · step as ⟨f, hf⟩
      split_ifs with h'
      · have hex := he.mp h
        have hey := hf.mp h'
        have ht : t.val < 256 := by
          have h1 : 2 ^ t.val ≤ Wide.value a := by
            rw [← hxa]; exact Nat.le_mul_of_pos_left _ hx
          by_contra hc
          have h2 : 2 ^ 256 ≤ 2 ^ t.val := Nat.pow_le_pow_right (by norm_num) (by omega)
          omega
        step as ⟨x1, hx1⟩
        step as ⟨y1, hy1⟩
        step as ⟨t1, ht1⟩
        have hmx : Wide.value x = 2 * (Wide.value x / 2) := by omega
        have hmy : Wide.value y = 2 * (Wide.value y / 2) := by omega
        refine ⟨by omega, ?_, ?_, by omega⟩
        · rw [hx1, ht1, ← hxa, pow_succ]
          conv_rhs => rw [hmx]
          ring
        · rw [hy1, ht1, ← hyb, pow_succ]
          conv_rhs => rw [hmy]
          ring
      · have hy : Wide.value y % 2 ≠ 0 := fun h0 => h' (hf.mpr h0)
        simp only [spec_ok]
        exact ⟨hx, by omega, hxa, hyb⟩
    · have hx2 : Wide.value x % 2 ≠ 0 := fun h0 => h (he.mpr h0)
      simp only [spec_ok]
      exact ⟨hx, by omega, hxa, hyb⟩
  · simp only
    refine ⟨ha, ?_, ?_⟩ <;> simp

@[step]
theorem wide_gcd_spec (a b : math.wide.Wide) :
    math.wide.gcd a b ⦃ g => Wide.value g = Nat.gcd (Wide.value a) (Wide.value b) ⦄ := by
  unfold math.wide.gcd
  step as ⟨za, hza⟩
  split_ifs with h1
  · simp only [spec_ok]
    rw [hza.mp h1, Nat.gcd_zero_left]
  · step as ⟨zb, hzb⟩
    split_ifs with h2
    · simp only [spec_ok]
      rw [hzb.mp h2, Nat.gcd_zero_right]
    · have ha : 0 < Wide.value a := by
        have : Wide.value a ≠ 0 := fun h0 => h1 (hza.mpr h0)
        omega
      step with gcd_loop_spec a b ha as ⟨x, y, t, hx, hodd, hxa, hyb⟩
      step with odd_part_spec x hx as ⟨w, hw, k, hk⟩
      step with gcd_odd_spec w y hw as ⟨w1, hw1⟩
      have hwy : Nat.gcd (Wide.value w) (Wide.value y) = Nat.gcd (Wide.value x) (Wide.value y) := by
        rcases Nat.eq_zero_or_pos k with hk0 | hk0
        · rw [hk, hk0, pow_zero, mul_one]
        · have hy : Wide.value y % 2 = 1 := by
            have hxe : Wide.value x % 2 = 0 := by
              rw [hk]
              obtain ⟨j, rfl⟩ : ∃ j, k = j + 1 := ⟨k - 1, by omega⟩
              rw [pow_succ, ← mul_assoc, Nat.mul_mod_left]
            omega
          rw [hk, Nat.gcd_comm (Wide.value w * 2 ^ k), gcd_odd_cancel _ _ _ hy, Nat.gcd_comm]
      have hbound : Wide.value w1 * 2 ^ t.val < 2 ^ 256 := by
        have h1 : Wide.value w1 ≤ Wide.value x := by
          have hwpos : 0 < Wide.value w := by omega
          have hwx : Wide.value w ≤ Wide.value x := by
            rw [hk]; exact Nat.le_mul_of_pos_right _ (by positivity)
          rw [hw1]
          exact le_trans (Nat.gcd_le_left _ hwpos) hwx
        have h2 := Nat.mul_le_mul_right (2 ^ t.val) h1
        have := Wide.value_lt a
        omega
      step with times_two_to_spec w1 t hbound as ⟨r, hr⟩
      rw [hr, hw1, hwy, ← hxa, ← hyb, Nat.gcd_mul_right]

end Lemma.Proofs
