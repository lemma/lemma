module
public import Proofs.Math.Notions
public import Proofs.Math.ApproximateAngles
public import Proofs.Math.Irrational

/-! What the approximate functions (`approximate`) promise, and how an enclosure decides it. -/

@[expose] public section

open Aeneas Aeneas.Std Result ControlFlow WP

namespace Lemma.Proofs.Approximate

open Lemma.Proofs.Notions

/-! ### The promise -/

/-- The result of an approximate function with a real value, within its domain (`approximate`):
the value itself when it is rational, the nearest multiple of `10^-28` when it is not, that this
number is beyond the limit, or that a value that is not rational is not decided. -/
def Approximates (f : ℝ) : math.approximate.Approximation → Prop
  | .Value r => Operand r ∧
      ((Rational.value r : ℝ) = f ∨ Irrational f ∧ Rational.value r = Rounded f)
  | .TooLarge => (∃ q : ℚ, (q : ℝ) = f ∧ ¬ InLimit q) ∨ Irrational f ∧ ¬ InLimit (Rounded f)
  | .NotDecided => Irrational f ∧ NearHalf f
  | .OutsideDomain => False
  | .DivisionByZero => False

/-- A result that is one rational number, or that it is beyond the limit. -/
def IsExactly (q : ℚ) : math.approximate.Approximation → Prop
  | .Value r => Operand r ∧ Rational.value r = q
  | .TooLarge => ¬ InLimit q
  | _ => False

theorem IsExactly.rational {q : ℚ} {f : ℝ} {r : math.approximate.Approximation} (h : IsExactly q r)
    (hf : (q : ℝ) = f) : Approximates f r := by
  cases r with
  | Value a => exact ⟨h.1, .inl (by rw [h.2]; exact hf)⟩
  | TooLarge => exact .inl ⟨q, hf, h⟩
  | OutsideDomain => exact h
  | DivisionByZero => exact h
  | NotDecided => exact absurd h id

theorem IsExactly.irrational {q : ℚ} {f : ℝ} {r : math.approximate.Approximation} (h : IsExactly q r)
    (hi : Irrational f) (hf : q = Rounded f) : Approximates f r := by
  cases r with
  | Value a => exact ⟨h.1, .inr ⟨hi, by rw [h.2]; exact hf⟩⟩
  | TooLarge => exact .inr ⟨hi, by rw [← hf]; exact h⟩
  | OutsideDomain => exact h
  | DivisionByZero => exact h
  | NotDecided => exact absurd h id

theorem exactly_spec {q : ℚ} {e : math.rationals.Exact} (h : Exactly q e) :
    math.approximate.exactly e ⦃ r => IsExactly q r ⦄ := by
  unfold math.approximate.exactly
  cases e with
  | Value a =>
    simp only [spec_ok]
    exact h.operand
  | TooLarge =>
    simp only [spec_ok]
    exact h

theorem nothing_spec : math.approximate.nothing ⦃ r => IsExactly 0 r ⦄ := by
  unfold math.approximate.nothing
  step as ⟨z, hz, hzv⟩
  exact ⟨hz, hzv⟩

theorem unity_spec : math.approximate.unity ⦃ r => IsExactly 1 r ⦄ := by
  unfold math.approximate.unity
  step as ⟨z, hz, hzv⟩
  exact ⟨hz, hzv⟩

/-! ### Multiples of `10^-28` -/

theorem parts_spec_monitored (watch : Monitor) : Watch.approximate.parts watch ⦃ r => LimbsWithin 4 r ∧
    Natural.value r = 10 ^ 28 ⦄ := by
  unfold Watch.approximate.parts
  step as ⟨n, hn, hnv⟩
  have hl : LimbsWithin 2 n := LimbsWithin.of_lt hn (by rw [hnv, base_eq]; decide)
  step with Watch.multiply_spec watch hl hl (by omega) as ⟨r, hr, hrv⟩
  exact ⟨hr, by rw [hrv, hnv]; rfl⟩

theorem parts_spec : math.approximate.parts ⦃ r => LimbsWithin 4 r ∧
    Natural.value r = 10 ^ 28 ⦄ :=
  @parts_spec_monitored plain

theorem multiple_spec_monitored (watch : Monitor) (s : Bool) {n : math.naturals.Natural} {k : ℕ} (hn : LimbsWithin k n)
    (hk4 : 4 ≤ k) (hk : k ≤ 60000) :
    Watch.approximate.multiple watch s n ⦃ r =>
      IsExactly (signed s ((Natural.value n : ℚ) / 10 ^ 28)) r ⦄ := by
  unfold Watch.approximate.multiple
  step with parts_spec_monitored watch as ⟨d, hd, hdv⟩
  step with Watch.ratio_spec watch s hn (hd.mono hk4) (by rw [hdv]; positivity) (by omega) as ⟨r, hr, hrv⟩
  rw [hdv] at hrv
  push_cast at hrv
  step with within_exactly hr hrv as ⟨e, he⟩
  exact exactly_spec he

theorem multiple_spec (s : Bool) {n : math.naturals.Natural} {k : ℕ} (hn : LimbsWithin k n)
    (hk4 : 4 ≤ k) (hk : k ≤ 60000) :
    math.approximate.multiple s n ⦃ r =>
      IsExactly (signed s ((Natural.value n : ℚ) / 10 ^ 28)) r ⦄ :=
  @multiple_spec_monitored plain s n k hn hk4 hk

/-! ### Rounding -/

theorem round_eq_of {y : ℝ} {n : ℤ} (h1 : (n : ℝ) ≤ y + 1 / 2) (h2 : y + 1 / 2 < n + 1) :
    round y = n := by
  rw [round_eq, Int.floor_eq_iff]
  exact ⟨h1, h2⟩

theorem irrational_mul_parts {g : ℝ} (h : Irrational g) : Irrational (g * 10 ^ 28) := by
  have := h.mul_natCast (m := 10 ^ 28) (by positivity)
  rwa [Nat.cast_pow, Nat.cast_ofNat] at this

/-- The nearest integer to the opposite of an irrational number. -/
theorem round_neg_of {y : ℝ} (hy : Irrational y) : round (-y) = -round y := by
  have h1 := Int.floor_le (y + 1 / 2)
  have h2 := Int.lt_floor_add_one (y + 1 / 2)
  rw [round_eq y]
  set n := ⌊y + 1 / 2⌋ with hn
  have hne : (n : ℝ) ≠ y + 1 / 2 := by
    intro h
    refine hy ⟨(n : ℚ) - 1 / 2, ?_⟩
    push_cast
    linarith
  have hlt : (n : ℝ) < y + 1 / 2 := lt_of_le_of_ne h1 hne
  refine round_eq_of ?_ ?_ <;> push_cast <;> linarith

theorem rounded_signed {g : ℝ} (hg : Irrational g) (s : Bool) {n : ℕ}
    (h : round (g * 10 ^ 28) = n) :
    signed s ((n : ℚ) / 10 ^ 28) = Rounded (if s then -g else g) := by
  unfold Rounded
  cases s with
  | false =>
    simp only [Bool.false_eq_true, ite_false, signed_false, h]
    push_cast
    rfl
  | true =>
    simp only [ite_true, signed_true, neg_mul]
    rw [round_neg_of (irrational_mul_parts hg), h]
    push_cast
    ring

theorem nearest_spec_monitored (watch : Monitor) {m : math.naturals.Natural} {k : ℕ} (hm : LimbsWithin k m) (hk : k ≤ 50000) :
    Watch.approximate.nearest watch m ⦃ r => LimbsWithin (k + 20) r ∧
      (Natural.value r : ℝ) ≤ (Natural.value m : ℝ) / (base : ℝ) ^ 15 * 10 ^ 28 + 1 / 2 ∧
      (Natural.value m : ℝ) / (base : ℝ) ^ 15 * 10 ^ 28 + 1 / 2 < Natural.value r + 1 ⦄ := by
  unfold Watch.approximate.nearest
  step with Watch.double_spec watch hm (by omega) as ⟨d, hd, hdv⟩
  step with parts_spec_monitored watch as ⟨p, hp, hpv⟩
  step with Watch.multiply_spec watch hd hp (by omega) as ⟨t, ht, htv⟩
  step as ⟨u, hu, huv⟩
  have hul : LimbsWithin 16 u := LimbsWithin.unit hu huv
  step with Watch.add_spec watch (ht.mono (by omega : k + 1 + 4 ≤ k + 16))
    (hul.mono (by omega : 16 ≤ k + 16)) (by omega) as ⟨a, ha, hav⟩
  step with Watch.double_spec watch hul (by omega) as ⟨w, hw, hwv⟩
  have hw0 : 0 < Natural.value w := by
    rw [hwv, huv]
    exact Nat.mul_pos two_pos (pow_base_pos _)
  step with Watch.divide_spec watch ha hw.wf hw0 (by omega) as ⟨e, he, _, hev, _⟩
  have hpos := base_pow_pos 15
  have hwr : (Natural.value w : ℝ) = 2 * (base : ℝ) ^ 15 := by rw [hwv, huv]; push_cast; rfl
  have har : (Natural.value a : ℝ) = 2 * Natural.value m * 10 ^ 28 + (base : ℝ) ^ 15 := by
    rw [hav, htv, hdv, hpv, huv]; push_cast; ring
  have hq : (Natural.value a : ℝ) / Natural.value w =
      (Natural.value m : ℝ) / (base : ℝ) ^ 15 * 10 ^ 28 + 1 / 2 := by
    rw [hwr, har]
    generalize (base : ℝ) ^ 15 = S at hpos
    have hne := hpos.ne'
    rw [add_div, mul_assoc, mul_div_mul_left _ _ two_ne_zero, mul_div_right_comm,
      div_mul_cancel_right₀ hne, one_div]
  have hw0r : (0 : ℝ) < Natural.value w := by exact_mod_cast hw0
  refine ⟨he.mono (by omega), ?_, ?_⟩
  · rw [← hq, hev]
    exact Nat.cast_div_le
  · rw [← hq, div_lt_iff₀ hw0r, hev]
    have h := Nat.lt_mul_div_succ (Natural.value a) hw0
    have h' : (Natural.value a : ℝ) <
        ((Natural.value w * (Natural.value a / Natural.value w + 1) : ℕ) : ℝ) := by
      exact_mod_cast h
    push_cast at h' ⊢
    linarith

theorem nearest_spec {m : math.naturals.Natural} {k : ℕ} (hm : LimbsWithin k m) (hk : k ≤ 50000) :
    math.approximate.nearest m ⦃ r => LimbsWithin (k + 20) r ∧
      (Natural.value r : ℝ) ≤ (Natural.value m : ℝ) / (base : ℝ) ^ 15 * 10 ^ 28 + 1 / 2 ∧
      (Natural.value m : ℝ) / (base : ℝ) ^ 15 * 10 ^ 28 + 1 / 2 < Natural.value r + 1 ⦄ :=
  @nearest_spec_monitored plain m k hm hk

/-! ### The decision -/

/-- Two multiples from the ends of an enclosure: the nearest one when they are the same, next to
the middle of two otherwise. -/
theorem nearest_of_ends {m a b l v w : ℕ} {S T g e : ℝ} (hS : 0 < S) (hT : 0 < T)
    (he : 2 * ((w : ℝ) / S * T) < e) (hh : (w : ℝ) / S * T ≤ 1 / 2)
    (hn : |(m : ℝ) - S * g| ≤ w) (ha : a = m - w) (hb : b = m + w)
    (hl1 : (l : ℝ) ≤ (a : ℝ) / S * T + 1 / 2) (hl2 : (a : ℝ) / S * T + 1 / 2 < l + 1)
    (hv1 : (v : ℝ) ≤ (b : ℝ) / S * T + 1 / 2) (hv2 : (b : ℝ) / S * T + 1 / 2 < v + 1) :
    (l = v → round (g * T) = v) ∧ (l ≠ v → |g * T + 1 / 2 - v| < e) := by
  set d := (w : ℝ) / S * T with hd
  set c := (m : ℝ) / S * T with hc
  have hd0 : 0 ≤ d := by positivity
  have hc0 : 0 ≤ c := by positivity
  have hy : |g * T - c| ≤ d := by
    have e1 : g * T - c = (S * g - m) / S * T := by
      rw [hc]; field_simp
    rw [e1, abs_mul, abs_div, abs_of_pos hS, abs_of_pos hT, hd, abs_sub_comm]
    gcongr
  rw [abs_le] at hy
  have hupper : (b : ℝ) / S * T = c + d := by
    rw [hb, hc, hd]
    push_cast
    ring
  have hlower : c - d ≤ (a : ℝ) / S * T ∧ (a : ℝ) / S * T ≤ max (c - d) 0 := by
    by_cases hle : w ≤ m
    · have e1 : (a : ℝ) / S * T = c - d := by
        rw [ha, Nat.cast_sub hle, hc, hd]
        ring
      rw [e1]
      exact ⟨le_rfl, le_max_left _ _⟩
    · have hlt : m ≤ w := by omega
      have hz : a = 0 := by omega
      rw [hz]
      simp only [Nat.cast_zero, zero_div, zero_mul]
      refine ⟨?_, le_max_right _ _⟩
      have hltr : (m : ℝ) ≤ w := by exact_mod_cast hlt
      have : c ≤ d := by
        rw [hc, hd]
        gcongr
      linarith
  rw [hupper] at hv1 hv2
  constructor
  · intro heq
    refine round_eq_of ?_ ?_
    · rw [heq] at hl1
      rw [Int.cast_natCast]
      by_cases h0 : c - d ≤ 0
      · have h1 : (a : ℝ) / S * T ≤ 0 := by
          have := hlower.2
          rwa [max_eq_right h0] at this
        have h2 : v = 0 := by
          by_contra hne
          have : (1 : ℝ) ≤ v := by
            exact_mod_cast Nat.one_le_iff_ne_zero.mpr hne
          linarith
        rw [h2, Nat.cast_zero]
        linarith [hy.1]
      · have h1 : (a : ℝ) / S * T ≤ c - d := by
          have := hlower.2
          rwa [max_eq_left (by linarith)] at this
        linarith [hy.1]
    · rw [Int.cast_natCast]
      linarith [hy.2]
  · intro hne
    have hmle : (a : ℝ) / S * T ≤ c + d := hlower.2.trans (max_le (by linarith) (by linarith))
    have hlt : l < v := by
      by_contra hge
      have hgt : v + 1 ≤ l := by omega
      have : ((v + 1 : ℕ) : ℝ) ≤ l := by exact_mod_cast hgt
      push_cast at this
      linarith
    have hltr : ((l + 1 : ℕ) : ℝ) ≤ v := by exact_mod_cast hlt
    push_cast at hltr
    refine lt_of_le_of_lt ?_ he
    rw [abs_le]
    constructor <;> linarith [hy.1, hy.2, hlower.1]

/-- An enclosure of units of 15 limbs, by a limb at each side, is narrow. -/
theorem enclosure_narrow {w S T : ℝ} (hw : w = 2 ^ 32) (hS : S = w ^ 15) (hT : T = 10 ^ 28) :
    2 * (w / S * T) < halfWidth ∧ w / S * T ≤ 1 / 2 := by
  unfold halfWidth
  rw [hS, hT, hw]
  constructor <;> norm_num

theorem base_real : (base : ℝ) = 2 ^ 32 := by
  rw [base_eq]
  norm_num

/-- A magnitude of units of 15 limbs, within a limb of one real value that is not rational,
decides its nearest multiple of `10^-28`, unless it is next to the middle of two. -/
theorem decided_spec_monitored (watch : Monitor) {m : math.naturals.Natural} {k : ℕ} {g : ℝ} (s : Bool) (hm : LimbsWithin k m)
    (hk : k ≤ 10000) (hg : Irrational g)
    (hn : |(Natural.value m : ℝ) - (base : ℝ) ^ 15 * g| ≤ base) :
    Watch.approximate.decided watch s m ⦃ r => Approximates (if s then -g else g) r ⦄ := by
  unfold Watch.approximate.decided
  have hu := usize_large
  step as ⟨u, hu1, huv⟩
  have hul : LimbsWithin 2 u := LimbsWithin.unit hu1 huv
  step with Watch.difference_spec watch hm.wf hul.wf (hm.length.trans (by omega)) as ⟨a, ha, hav⟩
  have hal : LimbsWithin k a := hm.le ha (by rw [hav]; omega)
  step with nearest_spec_monitored watch hal (by omega) as ⟨l, hl, hl1, hl2⟩
  step with Watch.add_spec watch (hm.mono (by omega : k ≤ k + 2)) (hul.mono (by omega : 2 ≤ k + 2))
    (by omega) as ⟨b, hb, hbv⟩
  step with nearest_spec_monitored watch hb (by omega) as ⟨v, hv, hv1, hv2⟩
  have huv : Natural.value u = base := by rw [huv]; simp
  rw [huv] at hav hbv
  have hT : (0 : ℝ) < 10 ^ 28 := by positivity
  generalize hTe : (10 : ℝ) ^ 28 = T at hT hl1 hl2 hv1 hv2
  generalize hSe : (base : ℝ) ^ 15 = S at hn hl1 hl2 hv1 hv2
  have hS : 0 < S := by rw [← hSe]; exact base_pow_pos 15
  obtain ⟨n1, n2⟩ := enclosure_narrow base_real hSe.symm hTe.symm
  obtain ⟨h1, h2⟩ := nearest_of_ends hS hT n1 n2 hn hav hbv hl1 hl2 hv1 hv2
  rw [← hTe] at h1 h2
  unfold Watch.approximate.agreed
  step with same_spec hl.wf hv.wf as ⟨t, ht⟩
  cases t with
  | true =>
    have hround := h1 (ht.mp rfl)
    refine spec_mono (multiple_spec_monitored watch s hv (by omega) (by omega)) fun r hr => ?_
    rw [rounded_signed hg s hround] at hr
    refine hr.irrational ?_ rfl
    cases s with
    | false => exact hg
    | true => exact hg.neg
  | false =>
    have hne : Natural.value l ≠ Natural.value v := fun h => by simpa using ht.mpr h
    have hmain := h2 hne
    simp only [Bool.false_eq_true, ite_false, spec_ok]
    cases s with
    | false =>
      refine ⟨hg, (Natural.value v : ℤ) - 1, ?_⟩
      refine lt_of_eq_of_lt ?_ hmain
      rw [Int.cast_sub, Int.cast_natCast, Int.cast_one]
      congr 1
      simp only [Bool.false_eq_true, ite_false]
      ring
    | true =>
      refine ⟨hg.neg, -(Natural.value v : ℤ), ?_⟩
      refine lt_of_eq_of_lt ?_ hmain
      rw [Int.cast_neg, Int.cast_natCast, ← abs_neg]
      congr 1
      simp only [ite_true]
      ring

theorem decided_spec {m : math.naturals.Natural} {k : ℕ} {g : ℝ} (s : Bool) (hm : LimbsWithin k m)
    (hk : k ≤ 10000) (hg : Irrational g)
    (hn : |(Natural.value m : ℝ) - (base : ℝ) ^ 15 * g| ≤ base) :
    math.approximate.decided s m ⦃ r => Approximates (if s then -g else g) r ⦄ :=
  @decided_spec_monitored plain m k g s hm hk hg hn

end Lemma.Proofs.Approximate
