module
public import Proofs.Math.RationalsArith
public import Mathlib.Data.Rat.Lemmas

@[expose] public section

open Aeneas Aeneas.Std Result WP

namespace Lemma.Proofs

variable {k l : ℕ} {a b : ℚ}

theorem WithinLimbs.mul (ha : WithinLimbs k a) (hb : WithinLimbs l b) :
    WithinLimbs (k + l) (a * b) := by
  unfold WithinLimbs
  rw [pow_add, Rat.mul_num, Rat.mul_den]
  constructor
  · apply lt_of_le_of_lt (Int.natAbs_ediv_le_natAbs ..)
    rw [Int.natAbs_mul]
    exact Nat.mul_lt_mul_of_lt_of_lt ha.1 hb.1
  · exact lt_of_le_of_lt (Nat.div_le_self ..) (Nat.mul_lt_mul_of_lt_of_lt ha.2 hb.2)

theorem WithinLimbs.add (ha : WithinLimbs k a) (hb : WithinLimbs l b) :
    WithinLimbs (k + l + 1) (a + b) := by
  have hd := Nat.le_of_dvd (Nat.mul_pos a.den_pos b.den_pos) (Rat.add_den_dvd a b)
  have hn : (a+b).num.natAbs ≤ a.num.natAbs * b.den + a.den * b.num.natAbs := by
    have H := congrArg Int.natAbs (Rat.add_num_den' a b)
    simp only [Int.natAbs_mul, Int.natAbs_natCast, mul_assoc] at H
    apply Nat.le_of_mul_le_mul_right _ (a+b).den_pos
    refine le_trans (Nat.mul_le_mul_left _ hd) ?_
    rw [H]
    apply Nat.mul_le_mul_right
    simpa only [Int.natAbs_mul, Int.natAbs_natCast, mul_comm b.num.natAbs] using
      Int.natAbs_add_le (a.num * ↑b.den) (b.num * ↑a.den)
  unfold WithinLimbs
  rw [pow_succ, pow_add]
  have major : base^k * base^l + base^k * base^l ≤ base^k * base^l * base := by
    rw [← mul_two]
    exact Nat.mul_le_mul_left _ (by decide)
  refine ⟨lt_of_le_of_lt hn (lt_of_lt_of_le (Nat.add_lt_add
    (Nat.mul_lt_mul_of_lt_of_lt ha.1 hb.2) (Nat.mul_lt_mul_of_lt_of_lt ha.2 hb.1)) major), ?_⟩
  exact lt_of_le_of_lt hd (lt_of_lt_of_le (Nat.mul_lt_mul_of_lt_of_lt ha.2 hb.2)
    (le_trans (Nat.le_add_right ..) major))

theorem WithinLimbs.sub (ha : WithinLimbs k a) (hb : WithinLimbs l b) :
    WithinLimbs (k + l + 1) (a - b) := by
  rw [sub_eq_add_neg]
  exact ha.add (by simpa [WithinLimbs] using hb : WithinLimbs l (-b))

theorem WorkNumber.add {x y : math.rationals.Rational} (hx : WorkNumber k x)
    (hy : WorkNumber l y) (room : k + l ≤ 50000000) :
    ∃ r, math.radical_order.base.add x y = ok r ∧ WorkNumber (k + l + 1) r ∧
      Rational.value r = Rational.value x + Rational.value y := by
  obtain ⟨r,hr,wf,eq⟩ := spec_imp_exists (work_order_add_spec hx hy room)
  exact ⟨r,hr,⟨wf,by rw [eq]; exact hx.size.add hy.size⟩,eq⟩

theorem WorkNumber.sub {x y : math.rationals.Rational} (hx : WorkNumber k x)
    (hy : WorkNumber l y) (room : k + l ≤ 50000000) :
    ∃ r, math.radical_order.base.sub x y = ok r ∧ WorkNumber (k + l + 1) r ∧
      Rational.value r = Rational.value x - Rational.value y := by
  obtain ⟨r,hr,wf,eq⟩ := spec_imp_exists (work_order_sub_spec hx hy room)
  exact ⟨r,hr,⟨wf,by rw [eq]; exact hx.size.sub hy.size⟩,eq⟩

theorem WorkNumber.mul {x y : math.rationals.Rational} (hx : WorkNumber k x)
    (hy : WorkNumber l y) (room : k + l ≤ 50000000) :
    ∃ r, math.radical_order.base.mul x y = ok r ∧ WorkNumber (k + l) r ∧
      Rational.value r = Rational.value x * Rational.value y := by
  obtain ⟨r,hr,wf,eq⟩ := spec_imp_exists (work_order_mul_spec hx hy room)
  exact ⟨r,hr,⟨wf,by rw [eq]; exact hx.size.mul hy.size⟩,eq⟩

end Lemma.Proofs
