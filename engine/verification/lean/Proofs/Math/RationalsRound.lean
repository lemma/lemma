module
public import Proofs.Math.RationalsArith

/-! Rational numbers (`engine/src/core/math/rationals.rs`): rounding to a multiple of a step (`round`,
`floor`, `ceiling`) and the floor (`floor_integer`), of numbers in the small form on machine numbers
below `2^256`, and otherwise on parts. -/

@[expose] public section

open Aeneas Aeneas.Std Result ControlFlow WP

namespace Lemma.Proofs

/-! ### Rounding -/

/-- A number rounded to an integer, an exact half away from zero (`nearest`). -/
def roundAway (q : ℚ) : ℤ := if 0 ≤ q then ⌊q + 1 / 2⌋ else ⌈q - 1 / 2⌉

theorem roundAway_nonneg {q : ℚ} (h : 0 ≤ q) : roundAway q = ⌊q + 1 / 2⌋ := ite_eq_left h

theorem roundAway_neg {q : ℚ} (h : ¬ 0 ≤ q) : roundAway q = ⌈q - 1 / 2⌉ := ite_eq_right h

/-- A number rounded to an integer. -/
def roundBy : math.rationals.Rounding → ℚ → ℤ
  | .Down, q => ⌊q⌋
  | .Up, q => ⌈q⌉
  | .Nearest, q => roundAway q

/-- Whether a quotient of natural numbers with a sign is rounded away from zero. -/
def Away (r : math.rationals.Rounding) (s : Bool) (rest b : ℕ) : Prop :=
  match r with
  | .Down => s = true ∧ rest ≠ 0
  | .Up => s = false ∧ rest ≠ 0
  | .Nearest => b ≤ 2 * rest

/-- Rounding a quotient of natural numbers by its remainder. -/
theorem round_quotient (r : math.rationals.Rounding) (s : Bool) {a b k : ℕ} (hb : 0 < b)
    (hk : (Away r s (a % b) b ∧ k = a / b + 1) ∨ (¬ Away r s (a % b) b ∧ k = a / b)) :
    signed s k = roundBy r (signed s ((a : ℚ) / b)) := by
  have hbq : (0 : ℚ) < b := by exact_mod_cast hb
  have hm := Nat.mod_lt a hb
  have he : (a : ℚ) / b = (a / b : ℕ) + ((a % b : ℕ) : ℚ) / b := by
    have h : ((b * (a / b) + a % b : ℕ) : ℚ) = a := by rw [Nat.div_add_mod]
    push_cast at h
    rw [← h]
    field_simp
  generalize a / b = q at *
  generalize a % b = m at *
  have hf0 : 0 ≤ (m : ℚ) / b := by positivity
  have hf1 : (m : ℚ) / b < 1 := by rw [div_lt_one hbq]; exact_mod_cast hm
  have hfz : (m : ℚ) / b = 0 ↔ m = 0 := by
    rw [div_eq_zero_iff]
    simp [hb.ne']
  have hfh : 1 / 2 ≤ (m : ℚ) / b ↔ b ≤ 2 * m := by
    rw [le_div_iff₀ hbq]
    constructor
    · intro h
      have : (b : ℚ) ≤ 2 * m := by linarith
      exact_mod_cast this
    · intro h
      have : (b : ℚ) ≤ 2 * m := by exact_mod_cast h
      linarith
  rw [he]
  generalize (m : ℚ) / b = f at *
  have hq0 : (0 : ℚ) ≤ q := by positivity
  have key : ∃ z : ℤ, signed s (k : ℚ) = z ∧ roundBy r (signed s (q + f)) = z := by
    refine ⟨if s then -(k : ℤ) else k, by cases s <;> simp, ?_⟩
    cases r with
    | Down =>
      cases s with
      | false =>
        simp only [Away, Bool.false_eq_true, false_and, false_or, not_false_eq_true, true_and] at hk
        simp only [roundBy, signed_false, Bool.false_eq_true, ite_false, hk]
        rw [Int.floor_eq_iff]
        push_cast
        constructor <;> linarith
      | true =>
        simp only [Away, true_and] at hk
        simp only [roundBy, signed_true, ite_true]
        rw [Int.floor_eq_iff]
        rcases hk with ⟨hm0, rfl⟩ | ⟨hm0, rfl⟩
        · have : f ≠ 0 := fun h => hm0 (hfz.mp h)
          have : 0 < f := lt_of_le_of_ne hf0 this.symm
          push_cast
          constructor <;> linarith
        · have : f = 0 := hfz.mpr (not_not.mp hm0)
          push_cast
          constructor <;> linarith
    | Up =>
      cases s with
      | true =>
        simp only [Away, Bool.true_eq_false, false_and, false_or, not_false_eq_true, true_and] at hk
        simp only [roundBy, signed_true, ite_true, hk]
        rw [Int.ceil_eq_iff]
        push_cast
        constructor <;> linarith
      | false =>
        simp only [Away, true_and] at hk
        simp only [roundBy, signed_false, Bool.false_eq_true, ite_false]
        rw [Int.ceil_eq_iff]
        rcases hk with ⟨hm0, rfl⟩ | ⟨hm0, rfl⟩
        · have : f ≠ 0 := fun h => hm0 (hfz.mp h)
          have : 0 < f := lt_of_le_of_ne hf0 this.symm
          push_cast
          constructor <;> linarith
        · have : f = 0 := hfz.mpr (not_not.mp hm0)
          push_cast
          constructor <;> linarith
    | Nearest =>
      simp only [Away, ← hfh] at hk
      simp only [roundBy]
      cases s with
      | false =>
        have h0 : (0 : ℚ) ≤ q + f := by linarith
        rw [signed_false, roundAway_nonneg h0]
        simp only [Bool.false_eq_true, ite_false]
        rw [Int.floor_eq_iff]
        rcases hk with ⟨hh, rfl⟩ | ⟨hh, rfl⟩ <;> push_cast at hh ⊢ <;>
          constructor <;> linarith
      | true =>
        simp only [signed_true, ite_true]
        by_cases h0 : 0 ≤ -((q : ℚ) + f)
        · have hq : (q : ℚ) = 0 := by linarith
          have hf : f = 0 := by linarith
          have hqn : q = 0 := by exact_mod_cast hq
          rcases hk with ⟨hh, rfl⟩ | ⟨hh, rfl⟩
          · linarith
          · rw [roundAway_nonneg h0, hq, hf, hqn]
            norm_num
        · rw [roundAway_neg h0, Int.ceil_eq_iff]
          rcases hk with ⟨hh, rfl⟩ | ⟨hh, rfl⟩ <;> push_cast at hh ⊢ <;>
            constructor <;> linarith
  obtain ⟨z, h1, h2⟩ := key
  rw [h1, h2]

theorem at_least_half_spec {r b : math.naturals.Natural} {k : ℕ} (hr : LimbsWithin k r) (hb : Natural.Wf b)
    (hk : k ≤ 65000) : math.rationals.at_least_half r b ⦃ c => c = true ↔
      Natural.value b ≤ 2 * Natural.value r ⦄ := by
  unfold math.rationals.at_least_half
  have := usize_large
  have := hr.length
  step as ⟨d, hd, hdv⟩
  step with compare_natural_spec hd hb as ⟨o, ho⟩
  rw [hdv] at ho
  cases o with
  | Less => simp only [OrderOf] at ho; simp; omega
  | Equal => simp only [OrderOf] at ho; simp; omega
  | Greater => simp only [OrderOf] at ho; simp; omega

theorem goes_away_spec (m : math.rationals.Rounding) (s : Bool) {r b : math.naturals.Natural} {k : ℕ}
    (hr : LimbsWithin k r) (hb : Natural.Wf b) (hk : k ≤ 65000) :
    math.rationals.goes_away m s r b ⦃ c => c = true ↔
      Away m s (Natural.value r) (Natural.value b) ⦄ := by
  unfold math.rationals.goes_away
  cases m with
  | Down =>
    simp only
    cases s with
    | true =>
      simp only [ite_true]
      step with is_zero_spec hr.wf as ⟨z, hz⟩
      simp [Away, ← hz]
    | false => simp [Away]
  | Up =>
    simp only
    cases s with
    | true => simp [Away]
    | false =>
      simp only [Bool.false_eq_true, ite_false]
      step with is_zero_spec hr.wf as ⟨z, hz⟩
      simp [Away, ← hz]
  | Nearest => exact at_least_half_spec hr hb hk

theorem rounded_spec (m : math.rationals.Rounding) (s : Bool) {a b : math.naturals.Natural} {k : ℕ}
    (ha : LimbsWithin k a) (hb : Natural.Wf b) (h0 : 0 < Natural.value b) (hk : k ≤ 64000) :
    math.rationals.rounded m s a b ⦃ r => LimbsWithin (k + 1) r ∧
      signed s (Natural.value r) =
        roundBy m (signed s ((Natural.value a : ℚ) / Natural.value b)) ∧
      Natural.value r ≤ Natural.value a ⦄ := by
  unfold math.rationals.rounded math.rationals.away
  have hu := usize_large
  step with divide_sized ha hb h0 (by omega) as ⟨d, hq, hr, hqv, hrv⟩
  step with goes_away_spec m s hr hb (by omega) as ⟨c, hc⟩
  rw [hrv] at hc
  have hdiv : Natural.value a / Natural.value b ≤ Natural.value a := Nat.div_le_self _ _
  split_ifs with h
  · step as ⟨o, ho, hov⟩
    have ho1 : LimbsWithin k o ∨ k = 0 := by
      rcases Nat.eq_zero_or_pos k with hk0 | hk0
      · exact .inr hk0
      · left
        refine LimbsWithin.of_lt ho ?_
        rw [hov]
        exact Nat.one_lt_pow (by omega) (by decide)
    have hne : Natural.value a % Natural.value b ≠ 0 := by
      intro hz
      have := hc.mp h
      rw [hz] at this
      cases m <;> simp [Away] at this
      omega
    have hle : Natural.value a / Natural.value b + 1 ≤ Natural.value a := by
      have h2 : 2 ≤ Natural.value b := by
        by_contra hn
        rw [show Natural.value b = 1 by omega, Nat.mod_one] at hne
        exact hne rfl
      have h3 : Natural.value a / Natural.value b ≤ Natural.value a / 2 :=
        Nat.div_le_div_left h2 (by omega)
      have h4 : Natural.value a ≠ 0 := by
        intro hz
        rw [hz, Nat.zero_mod] at hne
        exact hne rfl
      have h5 : Natural.value a = 1 → Natural.value a / Natural.value b = 0 := by
        intro h1
        rw [h1]
        exact Nat.div_eq_of_lt (by omega)
      omega
    have ho1 : LimbsWithin k o := by
      rcases ho1 with ho1 | hk0
      · exact ho1
      · have := ha.lt
        rw [hk0] at this
        simp at this
        omega
    step with add_sized hq ho1 (by omega) as ⟨r, hrs, hrv'⟩
    rw [hqv, hov] at hrv'
    refine ⟨hrs, round_quotient m s h0 (.inl ⟨hc.mp h, hrv'⟩), by omega⟩
  · simp only [spec_ok]
    refine ⟨⟨hq.wf, by have := hq.length; omega⟩,
      round_quotient m s h0 (.inr ⟨fun hx => h (hc.mpr hx), hqv⟩), by omega⟩

/-! ### Rounding of numbers below `2^256` -/

theorem goes_away_wide_spec (m : math.rationals.Rounding) (s : Bool) (r b : math.wide.Wide)
    (hr : Wide.value r < Wide.value b) (hb : Wide.value b < 2 ^ 255) :
    math.rationals.goes_away_wide m s r b ⦃ c => c = true ↔
      Away m s (Wide.value r) (Wide.value b) ⦄ := by
  unfold math.rationals.goes_away_wide
  cases m with
  | Down =>
    simp only
    cases s with
    | true =>
      simp only [ite_true]
      step as ⟨z, hz⟩
      simp [Away, ← hz]
    | false => simp [Away]
  | Up =>
    simp only
    cases s with
    | true => simp [Away]
    | false =>
      simp only [Bool.false_eq_true, ite_false]
      step as ⟨z, hz⟩
      simp [Away, ← hz]
  | Nearest =>
    simp only
    step with wide_doubled_spec r 0#u128 (by omega) (by simp) as ⟨w, hw⟩
    have hw' : Wide.value w = 2 * Wide.value r := by rw [hw]; simp
    step as ⟨o, ho⟩
    step as ⟨c, hc⟩
    rw [hw'] at ho
    simp only [Away]
    cases o with
    | Less =>
      simp only [OrderOf] at ho
      simp only [hc.mpr rfl, not_true_eq_false, decide_false, Bool.false_eq_true, false_iff]
      omega
    | Equal =>
      simp only [OrderOf] at ho
      have : c = false := by cases c <;> simp_all
      simp only [this, Bool.false_eq_true, not_false_eq_true, decide_true, true_iff]
      omega
    | Greater =>
      simp only [OrderOf] at ho
      have : c = false := by cases c <;> simp_all
      simp only [this, Bool.false_eq_true, not_false_eq_true, decide_true, true_iff]
      omega

theorem rounded_wide_spec (m : math.rationals.Rounding) (s : Bool) (a b : math.wide.Wide)
    (ha : Wide.value a < 2 ^ 254) (h0 : 0 < Wide.value b) (hb : Wide.value b < 2 ^ 255) :
    math.rationals.rounded_wide m s a b ⦃ q => signed s (Wide.value q : ℚ) =
      roundBy m (signed s ((Wide.value a : ℚ) / Wide.value b)) ⦄ := by
  unfold math.rationals.rounded_wide
  step with wide_divide_spec a b h0 hb as ⟨d, hq, hr⟩
  have hlt : Wide.value d.remainder < Wide.value b := by rw [hr]; exact Nat.mod_lt _ h0
  step with goes_away_wide_spec m s d.remainder b hlt hb as ⟨c, hc⟩
  rw [hr] at hc
  have hql : Wide.value d.quotient ≤ Wide.value a := by rw [hq]; exact Nat.div_le_self _ _
  split_ifs with h
  · step as ⟨one, hone⟩
    have hone' : Wide.value one = 1 := by rw [hone]
    step with wide_add_spec d.quotient one (by omega) as ⟨r, hrv⟩
    rw [hq, hone'] at hrv
    exact round_quotient m s h0 (.inl ⟨hc.mp h, hrv⟩)
  · simp only [spec_ok]
    exact round_quotient m s h0 (.inr ⟨fun hx => h (hc.mpr hx), hq⟩)

/-- A number in the small form rounded to a multiple of a step in the small form, when the result
is small enough for machine numbers below `2^256`. -/
theorem round_small_spec (m : math.rationals.Rounding) {x y : math.rationals.Small}
    (hx : Small.Wf x) (hy : Small.Wf y) (h0 : 0 < Small.value y) :
    math.rationals.round_small m x y ⦃ o => ∀ r, o = some r → Rational.Wf r ∧
      Rational.value r = roundBy m (Small.value x / Small.value y) * Small.value y ⦄ := by
  unfold math.rationals.round_small
  have hys : Small.sign y = false := by
    by_contra hc
    have hs : Small.sign y = true := by simpa using hc
    have hv := hy.value
    rw [hs, signed_true] at hv
    have : (0 : ℚ) ≤ (Small.num y : ℚ) / Small.den y := by positivity
    linarith
  have hyn : 0 < Small.num y := by
    by_contra hc
    have hz : Small.num y = 0 := by omega
    rw [hy.value, hz] at h0
    simp at h0
  have hyp : 0 ≤ y.numerator.val := by
    unfold Small.sign at hys; simp only [decide_eq_false_iff_not] at hys; omega
  step with cross_spec hx hy as ⟨w, hw⟩
  step with cross_spec hy hx as ⟨w1, hw1⟩
  have hwb : Wide.value w < 2 ^ 254 := by rw [hw]; exact lt_254 hx.num_lt hy.den_lt
  have hw1b : Wide.value w1 < 2 ^ 254 := by rw [hw1]; exact lt_254 hy.num_lt hx.den_lt
  have hw1p : 0 < Wide.value w1 := by rw [hw1]; exact Nat.mul_pos hyn hx.den_pos
  step with rounded_wide_spec m _ w w1 hwb hw1p (by omega) as ⟨q, hq⟩
  have hd := hcast_u128 y.denominator (by have := hy.pos; omega)
  simp only [lift, bind_ok]
  step as ⟨below, hbelow⟩
  have hbv : Wide.value below = Small.den y := by rw [hbelow]; unfold Small.den; omega
  step as ⟨g, hg⟩
  have hdy := hy.den_pos
  have hg0 : 0 < Wide.value g := by
    rw [hg]; exact Nat.gcd_pos_of_pos_right _ (by rw [hbv]; exact hdy)
  have hgd : Wide.value g ∣ Small.den y := by rw [hg, ← hbv]; exact Nat.gcd_dvd_right _ _
  have hgq : Wide.value g ∣ Wide.value q := by rw [hg]; exact Nat.gcd_dvd_left _ _
  have hgl : Wide.value g < 2 ^ 255 := by
    have := Nat.le_of_dvd hdy hgd
    have := hy.den_lt
    omega
  step with wide_divide_spec q g hg0 hgl as ⟨d, hdq, _⟩
  split_ifs with hh
  · have hc : d.quotient.low.val = Wide.value d.quotient := by unfold Wide.value; rw [hh]; simp
    have hn := hcast_u128 y.numerator hyp
    have hnv : (IScalar.hcast .U128 y.numerator).val = Small.num y := by unfold Small.num; omega
    step as ⟨w2, hw2⟩
    step with wide_divide_spec below g hg0 hgl as ⟨d1, hd1q, _⟩
    have hd1p : 0 < Wide.value d1.quotient := by
      rw [hd1q, hbv]; exact Nat.div_pos (Nat.le_of_dvd hdy hgd) hg0
    have hd1l : Wide.value d1.quotient < 2 ^ 255 := by
      rw [hd1q, hbv]
      have := Nat.div_le_self (Small.den y) (Wide.value g)
      have := hy.den_lt
      omega
    step with ratio_wide_spec _ w2 d1.quotient hd1p hd1l as ⟨r, hr, hrv⟩
    simp only [Option.some.injEq]
    rintro r' rfl
    refine ⟨hr, ?_⟩
    have hq' : signed (Small.sign x) (Wide.value q : ℚ) =
        roundBy m (signed (Small.sign x) ((Wide.value w : ℚ) / Wide.value w1)) := by
      unfold Small.sign; rw [← i128_negative]; exact hq
    have hrv' : Rational.value r = signed (Small.sign x)
        ((Wide.value w2 : ℚ) / Wide.value d1.quotient) := by
      unfold Small.sign; rw [← i128_negative]; exact hrv
    have hxy : Small.value x / Small.value y =
        signed (Small.sign x) ((Wide.value w : ℚ) / Wide.value w1) := by
      rw [hx.value, hy.value, hys, signed_div_div, Bool.bne_false, hw, hw1,
        Nat.mul_comm (Small.den x)]
    have hg' : (Wide.value g : ℚ) ≠ 0 := by exact_mod_cast hg0.ne'
    have hdy' : (Small.den y : ℚ) ≠ 0 := by exact_mod_cast hdy.ne'
    have e1 : ((Wide.value q / Wide.value g : ℕ) : ℚ) = (Wide.value q : ℚ) / Wide.value g :=
      Nat.cast_div hgq hg'
    have e2 : ((Small.den y / Wide.value g : ℕ) : ℚ) = (Small.den y : ℚ) / Wide.value g :=
      Nat.cast_div hgd hg'
    rw [hrv', hxy, ← hq', hw2, hd1q, hbv, hc, hdq, hnv, hy.value, hys, signed_false,
      Nat.cast_mul, e1, e2]
    cases Small.sign x <;> simp only [signed_true, signed_false] <;> field_simp
  · simp

theorem round_parts_spec (m : math.rationals.Rounding) {a s : math.rationals.Parts}
    (ha : Parts.Operand a) (hs : Parts.Operand s) (h0 : 0 < Parts.value s) :
    math.rationals.round_parts m a s ⦃ e => Exactly
      (roundBy m (Parts.value a / Parts.value s) * Parts.value s) e ⦄ := by
  unfold math.rationals.round_parts
  have hsn : 0 < Natural.value s.numerator :=
    Nat.pos_of_ne_zero fun h => h0.ne' (hs.wf.zero_iff.mpr h)
  have hneg : s.negative = false := by
    by_contra hn
    have := hs.wf.neg_of (by simpa using hn)
    linarith
  step with multiply_sized ha.numerator hs.denominator (by omega) as ⟨n, hn, hnv⟩
  step with multiply_sized ha.denominator hs.numerator (by omega) as ⟨d, hd, hdv⟩
  have hd0 : 0 < Natural.value d := by rw [hdv]; exact Nat.mul_pos ha.wf.pos hsn
  step with rounded_spec m a.negative hn hd.wf hd0 (by omega) as ⟨q, hq, hqv, _⟩
  step with multiply_sized hq hs.numerator (by omega) as ⟨p, hp, hpv⟩
  step as ⟨c, hc⟩
  subst hc
  have hsd : LimbsWithin (1024 + 1024 + 1 + 1024) s.denominator :=
    ⟨hs.wf.denominator, by have := hs.denominator.length; omega⟩
  step with ratio_spec a.negative hp hsd hs.wf.pos (by omega) as ⟨r, hr, hrv⟩
  apply within_exactly hr
  have hsv : Parts.value s = (Natural.value s.numerator : ℚ) / Natural.value s.denominator := by
    rw [Parts.value, hneg, signed_false]
  have hav : Parts.value a / Parts.value s =
      signed a.negative ((Natural.value n : ℚ) / Natural.value d) := by
    rw [hsv, Parts.value, ← signed_div, div_div_div_eq, hnv, hdv]
    push_cast
    rfl
  rw [hrv, hpv, hav, ← hqv, hsv]
  push_cast
  cases a.negative <;> simp only [signed_true, signed_false] <;> ring

theorem round_to_spec (m : math.rationals.Rounding) {a s : math.rationals.Rational} (ha : Operand a)
    (hs : Operand s) (h0 : 0 < Rational.value s) :
    math.rationals.round_to m a s ⦃ e => Exactly
      (roundBy m (Rational.value a / Rational.value s) * Rational.value s) e ⦄ := by
  have general : (do
      let p ← math.rationals.parts a
      let p1 ← math.rationals.parts s
      math.rationals.round_parts m p p1) ⦃ e => Exactly
        (roundBy m (Rational.value a / Rational.value s) * Rational.value s) e ⦄ := by
    step with parts_operand ha as ⟨p, hp, hpo, hpv⟩
    step with parts_operand hs as ⟨q, hq, hqo, hqv⟩
    rw [← hpv, ← hqv]
    rw [← hqv] at h0
    exact round_parts_spec m hp hq h0
  unfold math.rationals.round_to
  cases a with
  | Small x =>
    cases s with
    | Small y =>
      simp only
      step with round_small_spec m (show Small.Wf x from ha.wf) (show Small.Wf y from hs.wf) h0
        as ⟨o, ho⟩
      cases o with
      | none => exact general
      | some r =>
        obtain ⟨hr, hrv⟩ := ho r rfl
        exact within_exactly hr hrv
    | Large y => exact general
  | Large x => exact general

/-- `round` gives the exact multiple of the step, an exact half away from zero, or that it is
beyond the limit. -/
@[step]
theorem round_spec {a s : math.rationals.Rational} (ha : Operand a) (hs : Operand s)
    (h0 : 0 < Rational.value s) : math.rationals.round a s ⦃ e => Exactly
      (roundAway (Rational.value a / Rational.value s) * Rational.value s) e ⦄ :=
  round_to_spec .Nearest ha hs h0

/-- `floor` gives the exact multiple of the step, or that it is beyond the limit. -/
@[step]
theorem floor_spec {a s : math.rationals.Rational} (ha : Operand a) (hs : Operand s)
    (h0 : 0 < Rational.value s) : math.rationals.floor a s ⦃ e => Exactly
      (⌊Rational.value a / Rational.value s⌋ * Rational.value s) e ⦄ :=
  round_to_spec .Down ha hs h0

/-- `ceiling` gives the exact multiple of the step, or that it is beyond the limit. -/
@[step]
theorem ceiling_spec {a s : math.rationals.Rational} (ha : Operand a) (hs : Operand s)
    (h0 : 0 < Rational.value s) : math.rationals.ceiling a s ⦃ e => Exactly
      (⌈Rational.value a / Rational.value s⌉ * Rational.value s) e ⦄ :=
  round_to_spec .Up ha hs h0

/-- `floor_integer` gives the exact floor, which is within the limit. -/
@[step]
theorem floor_integer_spec {a : math.rationals.Rational} (ha : Operand a) :
    math.rationals.floor_integer a ⦃ r => Operand r ∧ Rational.value r = ⌊Rational.value a⌋ ⦄ := by
  unfold math.rationals.floor_integer
  cases a with
  | Small x =>
    have hx : Small.Wf x := ha.wf
    simp only
    step with magnitude_of_spec x.numerator hx.numerator as ⟨m, hm⟩
    have hd := hcast_u128 x.denominator (by have := hx.pos; omega)
    simp only [lift, bind_ok]
    have hdv : (IScalar.hcast .U128 x.denominator).val = Small.den x := by
      unfold Small.den; omega
    have hd0 := hx.den_pos
    have hml : m.val < 2 ^ 127 := by rw [hm]; exact hx.num_lt
    have hdl := hx.den_lt
    rw [← hdv] at hd0 hdl
    have hval : Rational.value (.Small x) = signed (Small.sign x)
        ((m.val : ℚ) / (IScalar.hcast .U128 x.denominator).val) := by
      rw [Rational.value, hx.value, hm, hdv]; rfl
    step as ⟨rest, hrest⟩
    split_ifs with hneg hpos
    · have hs : Small.sign x = true := by
        unfold Small.sign; simp only [decide_eq_true_eq]; scalar_tac
      have hr0 : rest.val ≠ 0 := by scalar_tac
      have h2 : 2 ≤ (IScalar.hcast .U128 x.denominator).val := by
        by_contra hc
        have h1 : (IScalar.hcast .U128 x.denominator).val = 1 := by omega
        rw [hrest, h1, Nat.mod_one] at hr0
        exact hr0 rfl
      have hdiv : m.val / (IScalar.hcast .U128 x.denominator).val ≤ m.val / 2 :=
        Nat.div_le_div_left h2 (by omega)
      step as ⟨i, hi⟩
      step as ⟨i1, hi1⟩
      have hb : i1.val < smallBound := by rw [hi1, hi, smallBound_eq]; omega
      step with small_of_operand true i1 1#u128 hb (by simp [smallBound_eq]) (by simp)
        (by simp) as ⟨r, hr, hrv⟩
      refine ⟨hr, ?_⟩
      have hk := round_quotient .Down true (a := m.val)
        (k := m.val / (IScalar.hcast .U128 x.denominator).val + 1) hd0
        (.inl ⟨⟨rfl, by rw [← hrest]; exact hr0⟩, rfl⟩)
      rw [hrv, hval, hs]
      simp only [Nat.cast_one, div_one]
      rw [hi1, hi]
      exact hk
    · have hs : Small.sign x = true := by
        unfold Small.sign; simp only [decide_eq_true_eq]; scalar_tac
      have hr0 : rest.val = 0 := by scalar_tac
      step as ⟨i, hi⟩
      have hb : i.val < smallBound := by
        rw [hi, smallBound_eq]
        exact lt_of_le_of_lt (Nat.div_le_self _ _) hml
      step with small_of_operand _ i 1#u128 hb (by simp [smallBound_eq]) (by simp)
        (by simp) as ⟨r, hr, hrv⟩
      refine ⟨hr, ?_⟩
      have hk := round_quotient .Down (Small.sign x) (a := m.val)
        (k := m.val / (IScalar.hcast .U128 x.denominator).val) hd0
        (.inr ⟨by simp only [Away]; rw [← hrest]; omega, rfl⟩)
      rw [hrv, hval, i128_negative, hi]
      simp only [Nat.cast_one, div_one]
      exact hk
    · have hs : Small.sign x = false := by
        unfold Small.sign; simp only [decide_eq_false_iff_not]; scalar_tac
      step as ⟨i, hi⟩
      have hb : i.val < smallBound := by
        rw [hi, smallBound_eq]
        exact lt_of_le_of_lt (Nat.div_le_self _ _) hml
      step with small_of_operand _ i 1#u128 hb (by simp [smallBound_eq]) (by simp)
        (by simp) as ⟨r, hr, hrv⟩
      refine ⟨hr, ?_⟩
      have hk := round_quotient .Down (Small.sign x) (a := m.val)
        (k := m.val / (IScalar.hcast .U128 x.denominator).val) hd0
        (.inr ⟨by simp [Away, hs], rfl⟩)
      rw [hrv, hval, i128_negative, hi]
      simp only [Nat.cast_one, div_one]
      exact hk
  | Large x =>
    have hp : Parts.Operand x := ⟨ha.wf.1, ha.fits⟩
    simp only
    step with rounded_spec .Down x.negative hp.numerator hp.wf.denominator hp.wf.pos (by omega)
      as ⟨q, hq, hqv, hle⟩
    have h1 := (hp.wf.fits_iff.mp hp.fits).1
    step with whole_operand x.negative hq.wf (by omega) as ⟨r, hr, hrv⟩
    exact ⟨hr, by rw [hrv, hqv]; rfl⟩

end Lemma.Proofs
