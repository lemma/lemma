module
public import Proofs.Math.Quadratic

@[expose] public section

namespace Lemma.Ir.Quadratic

/-- The two candidates used by the integer algorithm bracket the floor.
The negative term uses the lower end of its reflected interval. -/
theorem floor_candidates (a b : ℝ) (i j : ℤ)
    (hi : i = ⌊a⌋) (hj : j = ⌊|b|⌋) :
    let low := if b < 0 then i - j - 1 else i + j
    (if ((low + 1 : ℤ) : ℝ) ≤ a + b then low + 1 else low) = ⌊a + b⌋ := by
  have ha := Int.floor_eq_iff.mp hi.symm
  have hb := Int.floor_eq_iff.mp hj.symm
  intro low
  have bounds : (low : ℝ) ≤ a + b ∧ a + b < (low : ℝ) + 2 := by
    unfold low
    split
    next h =>
      rw [abs_of_neg h] at hb
      push_cast
      constructor <;> linarith
    next h =>
      rw [abs_of_nonneg (not_lt.mp h)] at hb
      push_cast
      constructor <;> linarith
  symm
  apply Int.floor_eq_iff.mpr
  split <;> push_cast at * <;> constructor <;> linarith

/-- For an irrational input the integer and half-integer boundaries are strict. -/
theorem rounding_choices {x : ℝ} (hx : Irrational x) :
    ⌊x⌋ + 1 = ⌈x⌉ ∧
    (if (⌊x⌋ : ℝ) + 1 / 2 ≤ x then ⌊x⌋ + 1 else ⌊x⌋) =
      (if 0 ≤ x then ⌊x + 1 / 2⌋ else ⌈x - 1 / 2⌉) := by
  have lo := lt_of_le_of_ne (Int.floor_le x) (hx.ne_int _).symm
  have hi := Int.lt_floor_add_one x
  have mid : x ≠ (⌊x⌋ : ℝ) + 1 / 2 := by
    simpa using hx.ne_rat ((⌊x⌋ : ℚ) + 1 / 2)
  constructor
  · symm
    apply Int.ceil_eq_iff.mpr
    push_cast
    constructor <;> linarith
  · rcases mid.lt_or_gt with hmid | hmid <;> split_ifs <;> symm <;> first
      | (apply Int.floor_eq_iff.mpr; push_cast; constructor <;> linarith)
      | (apply Int.ceil_eq_iff.mpr; push_cast; constructor <;> linarith)

/-- Integer division before the natural square root preserves the floor of
the magnitude, including when the fraction is an exact square. -/
theorem term_floor (n m : ℕ) (hm : 0 < m) (b : ℝ) (hb : b * b = (n : ℝ) / m) :
    (Nat.sqrt (n / m) : ℤ) = ⌊|b|⌋ := by
  let k := n / m
  have pos : (0 : ℝ) < m := by exact_mod_cast hm
  have lo : (k : ℝ) ≤ b * b := by
    rw [hb, le_div_iff₀ pos]
    exact_mod_cast Nat.div_mul_le_self n m
  have hi : b * b < (k : ℝ) + 1 := by
    rw [hb, div_lt_iff₀ pos, mul_comm]
    exact_mod_cast Nat.lt_mul_div_succ n hm
  have a : (Nat.sqrt k : ℝ) * Nat.sqrt k ≤ (k : ℝ) := by
    exact_mod_cast Nat.sqrt_le k
  have z : (k : ℝ) + 1 ≤ ((Nat.sqrt k : ℝ) + 1) * (Nat.sqrt k + 1 : ℝ) := by
    exact_mod_cast Nat.lt_succ_sqrt k
  symm
  apply Int.floor_eq_iff.mpr
  push_cast
  change (Nat.sqrt k : ℝ) ≤ |b| ∧ |b| < (Nat.sqrt k : ℝ) + 1
  constructor
  · by_contra! h
    have bad := mul_self_lt_mul_self (abs_nonneg b) h
    rw [abs_mul_abs_self] at bad
    linarith
  · by_contra! h
    have bad := mul_self_le_mul_self (by positivity) h
    rw [abs_mul_abs_self] at bad
    linarith

end Lemma.Ir.Quadratic
