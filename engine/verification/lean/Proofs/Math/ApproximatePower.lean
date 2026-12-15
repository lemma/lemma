module
public import Proofs.Math.ApproximateGrowth

/-! Powers of `approximate` (`engine/src/core/math/approximate.rs`). -/

@[expose] public section

open Aeneas Aeneas.Std Result ControlFlow WP

namespace Lemma.Proofs.Approximate

open Lemma.Proofs.Notions

/-! ### The real power -/

theorem realPower_int (x : ℚ) (k : ℤ) : realPower x k = ((x ^ k : ℚ) : ℝ) := by
  unfold realPower
  rw [Rat.num_intCast, Rat.cast_intCast, Real.rpow_intCast, Real.rpow_intCast, Rat.cast_zpow]
  split_ifs with h
  · have hx : (x : ℝ) < 0 := by exact_mod_cast h
    rw [abs_of_neg hx, ← mul_zpow]
    simp
  · rfl

/-! ### The size of an exponent -/

theorem more_limbs_spec {e : math.rationals.Parts} (he : Parts.Operand e) :
    math.approximate.more_limbs e ⦃ r => r.val ≤ 1025 ∧ magnitude e ≤ (base : ℝ) ^ r.val ⦄ := by
  unfold math.approximate.more_limbs
  have hu : 4294967295 ≤ Usize.max := by scalar_tac
  have hd0 := he.wf.pos
  have hd0r : (0 : ℝ) < Natural.value e.denominator := by exact_mod_cast hd0
  have hnl := he.numerator.length
  step with limb_count_bounds he.wf.numerator as ⟨n, hn1, _, hn3⟩
  step with limb_count_bounds he.wf.denominator as ⟨d, hd1, hd2, hd3⟩
  obtain ⟨hdp, hdge⟩ := hd2 hd0
  have key : ∀ k : ℕ, n.val ≤ (d.val - 1) + k → magnitude e ≤ (base : ℝ) ^ k := by
    intro k hk
    unfold magnitude
    rw [div_le_iff₀ hd0r]
    have h1 : Natural.value e.numerator ≤ base ^ k * Natural.value e.denominator := by
      calc Natural.value e.numerator ≤ base ^ n.val := hn1.le
        _ ≤ base ^ ((d.val - 1) + k) := Nat.pow_le_pow_right base_pos hk
        _ = base ^ k * base ^ (d.val - 1) := by rw [pow_add, mul_comm]
        _ ≤ _ := Nat.mul_le_mul_left _ hdge
    exact_mod_cast h1
  split_ifs with h
  · have hlt : n.val < d.val := by scalar_tac
    simp only [spec_ok]
    exact ⟨by simp, key 0 (by omega)⟩
  · have hge : d.val ≤ n.val := by scalar_tac
    step as ⟨i, hi⟩
    step as ⟨r, hr⟩
    exact ⟨by omega, key r.val (by omega)⟩

/-- The exponent times the logarithm, and its bounds. -/
theorem growth_bounds {a b m D p q : ℕ} (hb : 0 < b) (hD : D = b * 2 ^ m) (hle : D ≤ a)
    (hlt : a < 2 * D) (hq : 0 < q) :
    Real.log 2 * (((D * m + (a - D)) * p / (D * q) : ℕ) : ℝ) ≤
        (p : ℝ) / q * Real.log ((a : ℝ) / b) ∧
      (p : ℝ) / q * Real.log ((a : ℝ) / b) ≤ (((D * m + (a - D)) * p / (D * q) : ℕ) : ℝ) + 1 := by
  have hD0 : 0 < D := lt_of_lt_of_le (by omega : 0 < D) le_rfl
  have hbr : (0 : ℝ) < b := by exact_mod_cast hb
  have hDr : (0 : ℝ) < D := by exact_mod_cast hD0
  have hqr : (0 : ℝ) < q := by exact_mod_cast hq
  have hler : (D : ℝ) ≤ a := by exact_mod_cast hle
  have hltr : (a : ℝ) < 2 * D := by exact_mod_cast hlt
  have hund := under_div ((D * m + (a - D)) * p) (D * q) (Nat.mul_pos hD0 hq)
  have e1 : (((D * m + (a - D)) * p : ℕ) : ℝ) / ((D * q : ℕ) : ℝ) =
      (p : ℝ) / q * (m + ((a : ℝ) / D - 1)) := by
    push_cast [Nat.cast_sub hle]
    field_simp
  rw [e1] at hund
  have hb1 : 1 ≤ (a : ℝ) / D := by rw [le_div_iff₀ hDr]; linarith
  have hb2 : (a : ℝ) / D ≤ 2 := by rw [div_le_iff₀ hDr]; linarith
  obtain ⟨g1, g2⟩ := log_bounds (m := m) hb1 hb2
  have e2 : (2 : ℝ) ^ m * ((a : ℝ) / D) = (a : ℝ) / b := by
    rw [hD]
    push_cast
    field_simp
  rw [e2] at g1 g2
  have hpq : 0 ≤ (p : ℝ) / q := by positivity
  have hl2 := Real.log_two_gt_d9
  constructor
  · calc Real.log 2 * _ ≤ Real.log 2 * ((p : ℝ) / q * (m + ((a : ℝ) / D - 1))) := by
          refine mul_le_mul_of_nonneg_left hund.le ?_
          linarith
      _ = (p : ℝ) / q * (Real.log 2 * (m + ((a : ℝ) / D - 1))) := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_left g1 hpq
  · exact (mul_le_mul_of_nonneg_left g2 hpq).trans hund.near

theorem growth_spec_monitored (watch : Monitor) {a b : math.naturals.Natural} {e : math.rationals.Parts} (ha : LimbsWithin 1024 a)
    (hb : LimbsWithin 1024 b) (h0 : 0 < Natural.value b)
    (h : Natural.value b ≤ Natural.value a) (he : Parts.Operand e) :
    Watch.approximate.growth watch a b e ⦃ r => LimbsWithin 3000 r ∧
      Real.log 2 * Natural.value r ≤
        magnitude e * Real.log ((Natural.value a : ℝ) / Natural.value b) ∧
      magnitude e * Real.log ((Natural.value a : ℝ) / Natural.value b) ≤
        Natural.value r + 1 ⦄ := by
  unfold Watch.approximate.growth
  step with mantissa_spec_monitored watch ha hb h0 h as ⟨m, hm⟩
  step as ⟨i, hi⟩
  have hie : i.val = m.exponent.val := by
    rw [hi, UScalar.cast_val_eq]
    have := hm.exponent
    exact Nat.mod_eq_of_lt (by scalar_tac)
  step as ⟨s, hs, hsv⟩
  step with Watch.multiply_spec watch hm.divisor (LimbsWithin.small hs (by rw [hsv]; exact limb_lt i))
    (by omega) as ⟨w, hw, hwv⟩
  step with Watch.difference_spec watch ha.wf hm.divisor.wf (ha.length.trans (by omega)) as ⟨n, hn, hnv⟩
  have hnl : LimbsWithin 1025 n := (ha.le hn (by rw [hnv]; omega)).mono (by omega)
  step with Watch.add_spec watch hw hnl (by omega) as ⟨t, ht, htv⟩
  step with Watch.multiply_spec watch ht he.numerator (by omega) as ⟨x, hx, hxv⟩
  step with Watch.multiply_spec watch hm.divisor he.denominator (by omega) as ⟨y, hy, hyv⟩
  have hD0 : 0 < Natural.value m.divisor := by
    rw [hm.value]; exact Nat.mul_pos h0 (by positivity)
  have hy0 : 0 < Natural.value y := by rw [hyv]; exact Nat.mul_pos hD0 he.wf.pos
  step with Watch.divide_spec watch hx hy.wf hy0 (by omega) as ⟨d, hd, _, hdv, _⟩
  have hg := growth_bounds (p := Natural.value e.numerator) h0 hm.value hm.le hm.lt he.wf.pos
  have hv : Natural.value d.quotient = (Natural.value m.divisor * m.exponent.val +
      (Natural.value a - Natural.value m.divisor)) * Natural.value e.numerator /
        (Natural.value m.divisor * Natural.value e.denominator) := by
    rw [hdv, hxv, hyv, htv, hwv, hnv, hsv, hie]
  rw [← hv] at hg
  exact ⟨hd.mono (by omega), hg.1, hg.2⟩

theorem growth_spec {a b : math.naturals.Natural} {e : math.rationals.Parts} (ha : LimbsWithin 1024 a)
    (hb : LimbsWithin 1024 b) (h0 : 0 < Natural.value b)
    (h : Natural.value b ≤ Natural.value a) (he : Parts.Operand e) :
    math.approximate.growth a b e ⦃ r => LimbsWithin 3000 r ∧
      Real.log 2 * Natural.value r ≤
        magnitude e * Real.log ((Natural.value a : ℝ) / Natural.value b) ∧
      magnitude e * Real.log ((Natural.value a : ℝ) / Natural.value b) ≤
        Natural.value r + 1 ⦄ :=
  @growth_spec_monitored plain a b e ha hb h0 h he

/-! ### The exponent as a fraction -/

theorem product_near {B P y l : ℝ} {L X T p q : ℕ} (hB : 1 ≤ B) (hy : y = (p : ℝ) / q)
    (hyB : y ≤ B) (hL : |(L : ℝ) - P * B * l| ≤ 2 ^ 35)
    (hX : Under 1 X (((L * p : ℕ) : ℝ) / q)) (hT : Under 1 T ((X : ℝ) / B)) :
    |(T : ℝ) - P * (y * l)| ≤ 2 ^ 36 := by
  have hB0 : 0 < B := by linarith
  have hy0 : 0 ≤ y := by rw [hy]; positivity
  have e1 : ((L * p : ℕ) : ℝ) / q = L * y := by rw [hy]; push_cast; ring
  rw [e1] at hX
  have h1 : |(L : ℝ) * y - P * B * l * y| ≤ 2 ^ 35 * B := by
    rw [← sub_mul, abs_mul, abs_of_nonneg hy0]
    exact mul_le_mul hL hyB hy0 (by positivity)
  have h2 := abs_add_three hX.abs h1 (le_refl _)
  have h3 : |(X : ℝ) / B - P * (y * l)| ≤ 2 ^ 35 + 1 := by
    have e2 : (X : ℝ) / B - P * (y * l) = (X - P * B * l * y) / B := by
      field_simp
    rw [e2, abs_div, abs_of_pos hB0, div_le_iff₀ hB0]
    refine h2.trans ?_
    linarith
  exact abs_add_three hT.abs h3 (by norm_num)

theorem exponent_of_spec_monitored (watch : Monitor) {a b : math.naturals.Natural} {e : math.rationals.Parts} {size : Usize} {w : ℕ}
    (ha : LimbsWithin 1024 a) (hb : LimbsWithin 1024 b) (h0 : 0 < Natural.value b)
    (h : Natural.value b ≤ Natural.value a) (he : Parts.Operand e) (hw : w < 2 ^ 15)
    (hs : size.val = (3 * w + 3) / 64 + 1)
    (ht : magnitude e * Real.log ((Natural.value a : ℝ) / Natural.value b) ≤ w + 1) :
    Watch.approximate.exponent_of watch a b e size ⦃ x => Exponent x size w
      (magnitude e * Real.log ((Natural.value a : ℝ) / Natural.value b)) ⦄ := by
  unfold Watch.approximate.exponent_of
  have hu := usize_large
  have hsize : size.val ≤ 1537 := by omega
  step as ⟨p, hp⟩
  step with more_limbs_spec he as ⟨j, hj, hjm⟩
  step as ⟨i, hi⟩
  step with logarithm_spec_monitored watch (precision := i) ha hb h0 (by omega) h as ⟨L, hL, hLn⟩
  step with Watch.multiply_spec watch hL he.numerator (by omega) as ⟨n, hn, hnv⟩
  step with Watch.divide_spec watch hn he.wf.denominator he.wf.pos (by omega) as ⟨d, hd, _, hdv, _⟩
  step with Watch.without_spec watch d.quotient j (hd.length.trans (by omega)) as ⟨T, hT, hTv⟩
  step as ⟨u, hu1, huv⟩
  have hTl : LimbsWithin 8000 T :=
    (hd.mono (by omega : _ ≤ 8000)).le hT (by rw [hTv]; exact Nat.div_le_self _ _)
  have hlog : 0 ≤ Real.log ((Natural.value a : ℝ) / Natural.value b) := by
    have hbr : (0 : ℝ) < Natural.value b := by exact_mod_cast h0
    apply Real.log_nonneg
    rw [le_div_iff₀ hbr, one_mul]
    exact_mod_cast h
  refine ⟨⟨hTl, (LimbsWithin.unit hu1 huv).mono (by omega), ?_⟩, hw, hs,
    mul_nonneg (magnitude_nonneg e) hlog, ht, ?_⟩
  · simp only [huv]; exact pow_base_pos _
  · rw [← hp]
    have hpos := base_pow_pos p.val
    have hX := under_div (Natural.value n) (Natural.value e.denominator) he.wf.pos
    rw [← hdv, hnv] at hX
    have hTu := under_div (Natural.value d.quotient) (base ^ j.val) (pow_base_pos _)
    rw [← hTv] at hTu
    push_cast at hTu
    rw [hi, pow_add] at hLn
    have hnear := product_near (y := magnitude e) (base_pow_one_le j.val) rfl hjm hLn hX hTu
    have hv : Fraction.value ⟨T, u⟩ = (Natural.value T : ℝ) / (base : ℝ) ^ p.val := by
      simp only [Fraction.value, huv]
      push_cast
      rfl
    rw [hv, ← abs_of_pos hpos, ← abs_mul, abs_of_pos hpos, mul_sub, mul_div_cancel₀ _ hpos.ne']
    exact hnear

theorem exponent_of_spec {a b : math.naturals.Natural} {e : math.rationals.Parts} {size : Usize} {w : ℕ}
    (ha : LimbsWithin 1024 a) (hb : LimbsWithin 1024 b) (h0 : 0 < Natural.value b)
    (h : Natural.value b ≤ Natural.value a) (he : Parts.Operand e) (hw : w < 2 ^ 15)
    (hs : size.val = (3 * w + 3) / 64 + 1)
    (ht : magnitude e * Real.log ((Natural.value a : ℝ) / Natural.value b) ≤ w + 1) :
    math.approximate.exponent_of a b e size ⦃ x => Exponent x size w
      (magnitude e * Real.log ((Natural.value a : ℝ) / Natural.value b)) ⦄ :=
  @exponent_of_spec_monitored plain a b e size w ha hb h0 h he hw hs ht

/-! ### Powers that are not rational -/

theorem power_above_spec_monitored (watch : Monitor) {s inv : Bool} {a b : math.naturals.Natural} {e : math.rationals.Parts} {t : ℝ}
    (ha : LimbsWithin 1024 a) (hb : LimbsWithin 1024 b) (h0 : 0 < Natural.value b)
    (h : Natural.value b ≤ Natural.value a) (he : Parts.Operand e)
    (ht : t = magnitude e * Real.log ((Natural.value a : ℝ) / Natural.value b))
    {g : ℝ} (hg : g = if inv then Real.exp (-t) else Real.exp t) (hi : Irrational g) :
    Watch.approximate.power_above watch s inv a b e ⦃ r => Approximates (if s then -g else g) r ⦄ := by
  unfold Watch.approximate.power_above
  step with growth_spec_monitored watch ha hb h0 h he as ⟨w, hw, hw1, hw2⟩
  rw [← ht] at hw1 hw2
  have hir : Irrational (if s then -g else g) := by
    cases s
    · exact hi
    · exact hi.neg
  cases inv with
  | true =>
    simp only [ite_true] at hg ⊢
    step with is_below_spec (n := 8#usize) (hw.mono (by omega : 3000 ≤ 4000)) as ⟨c, hc⟩
    have hc : c = true ↔ Natural.value w < 2 ^ 8 := hc
    cases c with
    | true =>
      have hlt := hc.mp rfl
      have hw15 : Natural.value w < 2 ^ 15 := by omega
      simp only [ite_true]
      step with size_of_spec hw15 as ⟨size, hsize⟩
      step with exponent_of_spec_monitored watch ha hb h0 h he hw15 hsize (by rw [← ht]; exact hw2) as ⟨x, hx⟩
      rw [← ht] at hx
      rw [hg] at hi ⊢
      exact shrinking_spec_monitored watch hx hi
    | false =>
      have hge : ¬ Natural.value w < 2 ^ 8 := fun h => by simpa using hc.mpr h
      simp only [Bool.false_eq_true, ite_false]
      refine spec_mono nothing_spec fun r hr => hr.irrational hir ?_
      rw [hg]
      refine (rounded_tiny (Real.exp_pos _) ?_ s).symm
      rw [Real.exp_neg, ← one_div]
      refine one_div_le_one_div_of_le (by positivity) (two_pow_le_exp ?_)
      refine le_trans ?_ hw1
      have h1 : 128 ≤ Natural.value w := by omega
      have h2 : ((128 : ℕ) : ℝ) ≤ Natural.value w := by exact_mod_cast h1
      have h3 := Real.log_two_gt_d9
      exact mul_le_mul_of_nonneg_left h2 (by linarith)
  | false =>
    simp only [Bool.false_eq_true, ite_false] at hg ⊢
    step with is_below_spec (n := 15#usize) (hw.mono (by omega : 3000 ≤ 4000)) as ⟨c, hc⟩
    have hc : c = true ↔ Natural.value w < 2 ^ 15 := hc
    cases c with
    | true =>
      have hw15 := hc.mp rfl
      simp only [ite_true]
      step with size_of_spec hw15 as ⟨size, hsize⟩
      step with exponent_of_spec_monitored watch ha hb h0 h he hw15 hsize (by rw [← ht]; exact hw2) as ⟨x, hx⟩
      rw [← ht] at hx
      rw [hg] at hi ⊢
      exact growing_spec_monitored watch hx hi
    | false =>
      have hge : ¬ Natural.value w < 2 ^ 15 := fun h => by simpa using hc.mpr h
      simp only [Bool.false_eq_true, ite_false, spec_ok]
      refine .inr ⟨hir, rounded_beyond ?_⟩
      have habs : |if s then -g else g| = Real.exp t := by
        rw [hg]
        cases s
        · exact abs_of_pos (Real.exp_pos t)
        · rw [ite_eq_left rfl, abs_neg]
          exact abs_of_pos (Real.exp_pos t)
      rw [habs]
      refine exp_beyond (le_trans ?_ hw1)
      have h1 : limitBits ≤ Natural.value w := by unfold limitBits; omega
      have h2 : ((limitBits : ℕ) : ℝ) ≤ Natural.value w := by exact_mod_cast h1
      have h3 := Real.log_two_gt_d9
      exact mul_le_mul_of_nonneg_left h2 (by linarith)

theorem power_above_spec {s inv : Bool} {a b : math.naturals.Natural} {e : math.rationals.Parts} {t : ℝ}
    (ha : LimbsWithin 1024 a) (hb : LimbsWithin 1024 b) (h0 : 0 < Natural.value b)
    (h : Natural.value b ≤ Natural.value a) (he : Parts.Operand e)
    (ht : t = magnitude e * Real.log ((Natural.value a : ℝ) / Natural.value b))
    {g : ℝ} (hg : g = if inv then Real.exp (-t) else Real.exp t) (hi : Irrational g) :
    math.approximate.power_above s inv a b e ⦃ r => Approximates (if s then -g else g) r ⦄ :=
  @power_above_spec_monitored plain s inv a b e t ha hb h0 h he ht g hg hi

theorem value_sign {y : math.rationals.Parts} (hy : Parts.Operand y) (p : ℕ)
    (hp : Natural.value y.numerator = p) : (Parts.value y).num =
      if y.negative then -(p : ℤ) else (p : ℤ) := by
  rw [← hp]
  exact hy.wf.num

/-- The real power of a base other than zero from that of its distance to zero. -/
theorem realPower_signed {x y : math.rationals.Parts} (hx : Parts.Operand x) (hy : Parts.Operand y) :
    realPower (Parts.value x) (Parts.value y) =
      if x.negative && decide (Natural.value y.numerator % 2 = 1) then
        -(magnitude x ^ (Parts.value y : ℝ)) else magnitude x ^ (Parts.value y : ℝ) := by
  unfold realPower
  cases hneg : x.negative with
  | false =>
    have h0 : 0 ≤ Parts.value x := Parts.nonneg hneg
    rw [ite_eq_right (not_lt.mpr h0)]
    simp only [Bool.false_and, Bool.false_eq_true, ite_false]
    rw [value_real x, hneg]
    simp
  | true =>
    have h0 := hx.wf.neg_of hneg
    rw [ite_eq_left h0, ← magnitude_eq, hy.wf.num]
    simp only [Bool.true_and, decide_eq_true_eq]
    have hpow : ((-1 : ℝ)) ^ (if y.negative then -(Natural.value y.numerator : ℤ)
        else Natural.value y.numerator) =
        if Natural.value y.numerator % 2 = 1 then -1 else 1 := by
      have h1 : ((-1 : ℝ)) ^ (Natural.value y.numerator) =
          if Natural.value y.numerator % 2 = 1 then -1 else 1 := by
        rcases Nat.even_or_odd (Natural.value y.numerator) with he | ho
        · rw [he.neg_one_pow, ite_eq_right (by rw [Nat.even_iff.mp he]; decide)]
        · rw [ho.neg_one_pow, ite_eq_left (Nat.odd_iff.mp ho)]
      split_ifs with hs hp hp
      · rw [zpow_neg, zpow_natCast, h1, ite_eq_left hp]; norm_num
      · rw [zpow_neg, zpow_natCast, h1, ite_eq_right hp]; norm_num
      · rw [zpow_natCast, h1, ite_eq_left hp]
      · rw [zpow_natCast, h1, ite_eq_right hp]
    rw [hpow]
    split_ifs <;> ring

theorem irrational_power_spec_monitored (watch : Monitor) {x y : math.rationals.Parts} (hx : Parts.Operand x) (hy : Parts.Operand y)
    (hx0 : Parts.value x ≠ 0)
    (hi : Irrational (magnitude x ^ (Parts.value y : ℝ))) :
    Watch.approximate.irrational_power watch x y ⦃ r =>
      Approximates (realPower (Parts.value x) (Parts.value y)) r ⦄ := by
  unfold Watch.approximate.irrational_power
  rw [realPower_signed hx hy]
  step with power_is_negative_spec (a := x) y as ⟨s, hs⟩
  rw [← hs]
  have hn0 := numerator_pos hx hx0
  have hd0 := hx.wf.pos
  have hn0r : (0 : ℝ) < Natural.value x.numerator := by exact_mod_cast hn0
  have hd0r : (0 : ℝ) < Natural.value x.denominator := by exact_mod_cast hd0
  have hm0 : 0 < magnitude x := by unfold magnitude; positivity
  have hpow : magnitude x ^ (Parts.value y : ℝ) =
      Real.exp (Real.log (magnitude x) * Parts.value y) := by
    rw [Real.rpow_def_of_pos hm0]
  step with compare_natural_spec hx.wf.numerator hx.wf.denominator as ⟨o, ho⟩
  cases o with
  | Less =>
    have ho : Natural.value x.numerator < Natural.value x.denominator := ho
    have hlog : Real.log (magnitude x) =
        -Real.log ((Natural.value x.denominator : ℝ) / Natural.value x.numerator) := by
      rw [magnitude, ← Real.log_inv, inv_div]
    refine power_above_spec_monitored watch hx.denominator hx.numerator hn0 ho.le hy rfl ?_ hi
    rw [hpow, hlog, value_real y]
    cases y.negative <;> simp [mul_comm]
  | Equal =>
    have ho : Natural.value x.numerator = Natural.value x.denominator := ho
    refine absurd hi ?_
    rw [magnitude, ho, div_self hd0r.ne', Real.one_rpow]
    simp
  | Greater =>
    have ho : Natural.value x.denominator < Natural.value x.numerator := ho
    refine power_above_spec_monitored watch hx.numerator hx.denominator hd0 ho.le hy rfl ?_ hi
    rw [hpow, value_real y]
    change Real.exp (Real.log (magnitude x) * _) =
      if y.negative then Real.exp (-(magnitude y * Real.log (magnitude x)))
      else Real.exp (magnitude y * Real.log (magnitude x))
    cases y.negative <;> simp [mul_comm]

theorem irrational_power_spec {x y : math.rationals.Parts} (hx : Parts.Operand x) (hy : Parts.Operand y)
    (hx0 : Parts.value x ≠ 0)
    (hi : Irrational (magnitude x ^ (Parts.value y : ℝ))) :
    math.approximate.irrational_power x y ⦃ r =>
      Approximates (realPower (Parts.value x) (Parts.value y)) r ⦄ :=
  @irrational_power_spec_monitored plain x y hx hy hx0 hi

/-! ### Powers of exact roots -/

theorem pow_coprime {x y q : ℕ} (hq : 0 < q) (h : Nat.Coprime (x ^ q) (y ^ q)) :
    Nat.Coprime x y := (Nat.coprime_pow_left_iff hq _ _).mp
      ((Nat.coprime_pow_right_iff hq _ _).mp h)

theorem power_of_root_spec_monitored (watch : Monitor) {x y : math.rationals.Parts} {n d : math.naturals.Natural} (hx : Parts.Operand x)
    (hy : Parts.Operand y) (hx0 : Parts.value x ≠ 0) (hn : Natural.Wf n) (hd : Natural.Wf d)
    (hnv : Natural.value n ^ Natural.value y.denominator = Natural.value x.numerator)
    (hdv : Natural.value d ^ Natural.value y.denominator = Natural.value x.denominator) :
    Watch.approximate.power_of_root watch n d x y ⦃ r =>
      Approximates (realPower (Parts.value x) (Parts.value y)) r ⦄ := by
  unfold Watch.approximate.power_of_root
  have hq0 := hy.wf.pos
  have hn0 : 0 < Natural.value n := by
    by_contra hz
    have hz : Natural.value n = 0 := by omega
    have := numerator_pos hx hx0
    rw [← hnv, hz, zero_pow hq0.ne'] at this
    omega
  have hd0 : 0 < Natural.value d := by
    by_contra hz
    have hz : Natural.value d = 0 := by omega
    have := hx.wf.pos
    rw [← hdv, hz, zero_pow hq0.ne'] at this
    omega
  have hle : ∀ {m k : ℕ}, m ^ Natural.value y.denominator = k → m ≤ k := by
    intro m k h
    rw [← h]
    exact Nat.le_self_pow hq0.ne' m
  have hxf := hx.wf.fits_iff.mp hx.fits
  have hcop : Nat.Coprime (Natural.value n) (Natural.value d) :=
    pow_coprime hq0 (by rw [hnv, hdv]; exact hx.wf.coprime)
  step with Watch.ratio_spec watch x.negative (hx.numerator.le hn (hle hnv)) (hx.denominator.le hd (hle hdv))
    hd0 (by omega) as ⟨r, hr, hrv⟩
  have hrop : Operand r := ⟨hr, by
    rw [hrv, fits_signed _ hd0 hcop]
    exact ⟨lt_of_le_of_lt (hle hnv) hxf.1, lt_of_le_of_lt (hle hdv) hxf.2⟩⟩
  step with Watch.clone_spec watch hy.numerator (by decide) as ⟨c, hc⟩
  subst hc
  step with Watch.whole_spec watch y.negative hy.wf.numerator (hy.wf.fits_iff.mp hy.fits).1
    as ⟨e, he, hev⟩
  have hek : Rational.value e = ((Parts.value y).num : ℚ) := by
    rw [hev, hy.wf.num]
    cases y.negative <;> simp
  have hr0 : Rational.value r ≠ 0 := by
    rw [hrv]
    have h1 : (Natural.value n : ℚ) / Natural.value d ≠ 0 := by
      have : (0 : ℚ) < Natural.value n := by exact_mod_cast hn0
      have : (0 : ℚ) < Natural.value d := by exact_mod_cast hd0
      positivity
    cases x.negative
    · exact h1
    · exact neg_ne_zero.mpr h1
  step with Watch.ratPower_spec watch hrop he hek (.inl hr0) as ⟨z, hz⟩
  refine spec_mono (exactly_spec hz) fun v hv => hv.rational ?_
  rw [realPower_signed hx hy, hrv]
  have hbase : magnitude x ^ (Parts.value y : ℝ) =
      ((((Natural.value n : ℚ) / Natural.value d) ^ (Parts.value y).num : ℚ) : ℝ) := by
    have hnum := hx.wf.num
    have hden := hx.wf.den
    have hyd := hy.wf.den
    have hq : (0 : ℚ) < Natural.value x.denominator := by exact_mod_cast hx.wf.pos
    have hnd := signed_num_den false hx.wf.pos hx.wf.coprime
    simp only [signed_false, Bool.false_eq_true, ite_false] at hnd
    have h := rat_rpow_eq ((Natural.value x.numerator : ℚ) / Natural.value x.denominator)
      (Parts.value y) (Natural.value n) (Natural.value d)
      (by rw [hnd.1, hyd, ← hnv]; push_cast; rfl) (by rw [hnd.2, hyd, ← hdv])
    rw [← h]
    push_cast
    rfl
  rw [hbase]
  cases hneg : x.negative with
  | false => simp
  | true =>
    simp only [signed_true, Bool.true_and, decide_eq_true_eq]
    have hodd : Odd (Parts.value y).num ↔ Natural.value y.numerator % 2 = 1 := by
      rw [hy.wf.num, ← Nat.odd_iff]
      cases y.negative <;> simp
    split_ifs with h
    · rw [(hodd.mpr h).neg_zpow]
      push_cast
      rfl
    · have heven : Even (Parts.value y).num := by
        rw [← Int.not_odd_iff_even]
        exact fun ho => h (hodd.mp ho)
      rw [heven.neg_zpow]

theorem power_of_root_spec {x y : math.rationals.Parts} {n d : math.naturals.Natural} (hx : Parts.Operand x)
    (hy : Parts.Operand y) (hx0 : Parts.value x ≠ 0) (hn : Natural.Wf n) (hd : Natural.Wf d)
    (hnv : Natural.value n ^ Natural.value y.denominator = Natural.value x.numerator)
    (hdv : Natural.value d ^ Natural.value y.denominator = Natural.value x.denominator) :
    math.approximate.power_of_root n d x y ⦃ r =>
      Approximates (realPower (Parts.value x) (Parts.value y)) r ⦄ :=
  @power_of_root_spec_monitored plain x y n d hx hy hx0 hn hd hnv hdv

theorem power_of_nonzero_spec_monitored (watch : Monitor) {x y : math.rationals.Parts} (hx : Parts.Operand x) (hy : Parts.Operand y)
    (hx0 : Parts.value x ≠ 0) (hq : 2 ≤ Natural.value y.denominator) :
    Watch.approximate.power_of_nonzero watch x y ⦃ r =>
      Approximates (realPower (Parts.value x) (Parts.value y)) r ⦄ := by
  unfold Watch.approximate.power_of_nonzero
  have hxf := hx.wf.fits_iff.mp hx.fits
  have hyf := hy.wf.fits_iff.mp hy.fits
  have hn0 := numerator_pos hx hx0
  have hn0q : (0 : ℚ) < Natural.value x.numerator := by exact_mod_cast hn0
  have hd0q : (0 : ℚ) < Natural.value x.denominator := by exact_mod_cast hx.wf.pos
  step with exact_root_spec_monitored watch hx.wf.numerator hy.wf.denominator hn0 hxf.1 hq hyf.2 as ⟨n, hn⟩
  step with exact_root_spec_monitored watch hx.wf.denominator hy.wf.denominator hx.wf.pos hxf.2 hq hyf.2
    as ⟨d, hd⟩
  have hirr : ¬ ((∃ m, m ^ Natural.value y.denominator = Natural.value x.numerator) ∧
      ∃ m, m ^ Natural.value y.denominator = Natural.value x.denominator) →
      Irrational (magnitude x ^ (Parts.value y : ℝ)) := by
    intro h
    have hnd := signed_num_den false hx.wf.pos hx.wf.coprime
    simp only [signed_false, Bool.false_eq_true, ite_false] at hnd
    have hi := (irrational_rpow_rat_iff ((Natural.value x.numerator : ℚ) /
      Natural.value x.denominator) (Parts.value y) (by positivity)).mpr ?_
    · push_cast at hi
      exact hi
    · rw [hy.wf.den, hnd.1, hnd.2]
      rintro ⟨a, b, ha, hb⟩
      exact h ⟨⟨a, by exact_mod_cast ha.symm⟩, ⟨b, hb.symm⟩⟩
  unfold Watch.approximate.power_with_roots
  cases n with
  | none => exact irrational_power_spec_monitored watch hx hy hx0 (hirr fun h => hn h.1)
  | some n =>
    cases d with
    | none => exact irrational_power_spec_monitored watch hx hy hx0 (hirr fun h => hd h.2)
    | some d => exact power_of_root_spec_monitored watch hx hy hx0 hn.1 hd.1 hn.2 hd.2

theorem power_of_nonzero_spec {x y : math.rationals.Parts} (hx : Parts.Operand x) (hy : Parts.Operand y)
    (hx0 : Parts.value x ≠ 0) (hq : 2 ≤ Natural.value y.denominator) :
    math.approximate.power_of_nonzero x y ⦃ r =>
      Approximates (realPower (Parts.value x) (Parts.value y)) r ⦄ :=
  @power_of_nonzero_spec_monitored plain x y hx hy hx0 hq

/-! ### The power -/

theorem is_even_root_spec {x y : math.rationals.Parts} (hx : Parts.Operand x) (hy : Parts.Operand y) :
    math.approximate.is_even_root x y ⦃ r => r = true ↔
      Parts.value x < 0 ∧ Even (Parts.value y).den ⦄ := by
  unfold math.approximate.is_even_root
  rw [hy.wf.den]
  split_ifs with h
  · have hneg := hx.wf.neg_of h
    step as ⟨b, hb⟩
    have hb : b = true ↔ Natural.value y.denominator % 2 = 1 := by simpa using hb
    simp only [hneg, true_and, Nat.even_iff]
    cases b with
    | true =>
      have := hb.mp rfl
      simp [this]
    | false =>
      have : ¬ _ := fun h => by simpa using hb.mpr h
      simp only [Bool.false_eq_true, not_false_eq_true, decide_true, true_iff]
      omega
  · have h0 : 0 ≤ Parts.value x := Parts.nonneg (by simpa using h)
    simp only [spec_ok, Bool.false_eq_true, false_iff, not_and]
    exact fun hlt => absurd hlt (not_lt.mpr h0)

theorem is_half_spec_monitored (watch : Monitor) {y : math.rationals.Parts} (hy : Parts.Operand y) :
    Watch.approximate.is_half watch y ⦃ r => r = true → Parts.value y = 1 / 2 ⦄ := by
  unfold Watch.approximate.is_half
  split_ifs with h
  · simp
  · step with is_one_spec hy.wf.numerator as ⟨b, hb⟩
    split_ifs with h1
    · step as ⟨t, ht, htv⟩
      refine spec_mono (same_spec hy.wf.denominator ht) fun r hr hrt => ?_
      have hd := hr.mp hrt
      have hn := hb.mp h1
      have h : y.negative = false := by simpa using h
      rw [Parts.value, h, signed_false, hd, hn, htv]
      norm_num
    · simp

theorem is_half_spec {y : math.rationals.Parts} (hy : Parts.Operand y) :
    math.approximate.is_half y ⦃ r => r = true → Parts.value y = 1 / 2 ⦄ :=
  @is_half_spec_monitored plain y hy

/-- What a power is: a division by zero for zero to an exponent below zero, outside the domain for
an even root of a number below zero, and the real power otherwise. -/
def IsPower (x y : ℚ) (r : math.approximate.Approximation) : Prop :=
  if x = 0 ∧ y < 0 then r = .DivisionByZero
  else if x < 0 ∧ Even y.den then r = .OutsideDomain
  else Approximates (realPower x y) r

/-- `pow` (`powered`, `approximate`). -/
theorem power_spec_monitored (watch : Monitor) {x y : math.rationals.Rational} (hx : Operand x) (hy : Operand y) :
    Watch.approximate.power watch x y ⦃ r => IsPower (Rational.value x) (Rational.value y) r ⦄ := by
  unfold Watch.approximate.power
  step with is_integer_spec hy.wf as ⟨b, hb⟩
  split_ifs with h
  · obtain ⟨k, hk⟩ := hb.mp h
    unfold Watch.approximate.integer_power
    have hden : ¬ Even (Rational.value y).den := by
      rw [hk, Rat.den_intCast]
      decide
    have hdiv : math.approximate.divides_by_zero x y ⦃ c => c = true ↔
          Rational.value x = 0 ∧ Rational.value y < 0 ⦄ := by
      unfold math.approximate.divides_by_zero
      step with is_negative_spec hy.wf as ⟨n, hn⟩
      split_ifs with hneg
      · refine spec_mono (is_zero_rational_spec hx.wf) fun c hc => ?_
        rw [hc]
        simp [hn.mp hneg]
      · simp only [spec_ok, Bool.false_eq_true, false_iff, not_and]
        exact fun _ hl => hneg (hn.mpr hl)
    step with hdiv as ⟨c, hc⟩
    by_cases hcase : Rational.value x = 0 ∧ Rational.value y < 0
    · rw [ite_eq_left (hc.mpr hcase), spec_ok, IsPower, ite_eq_left hcase]
    · rw [ite_eq_right (fun h => hcase (hc.mp h))]
      have hz : Rational.value x ≠ 0 ∨ 0 ≤ k := by
        by_contra hn
        push Not at hn
        refine hcase ⟨hn.1, ?_⟩
        rw [hk]
        exact_mod_cast hn.2
      step with Watch.ratPower_spec watch hx hy hk hz as ⟨z, hz'⟩
      refine spec_mono (exactly_spec hz') fun r hr => ?_
      rw [IsPower, ite_eq_right hcase, ite_eq_right (fun h => hden h.2)]
      refine hr.rational ?_
      rw [hk, realPower_int]
  · have hq2 : 2 ≤ Rational.denominatorOf y := by
      have h1 := hy.wf.pos
      have h2 : Rational.denominatorOf y ≠ 1 := fun h1 =>
        h (hb.mpr (hy.wf.integer_iff.mp h1))
      omega
    have hy0 : Rational.value y ≠ 0 := by
      intro hz
      exact h (hb.mpr ⟨0, by rw [hz]; simp⟩)
    unfold Watch.approximate.root_power
    step with Watch.parts_spec watch hx as ⟨px, hpx, hpxo, hpxv⟩
    step with Watch.parts_spec watch hy as ⟨py, hpy, hpyo, hpyv⟩
    rw [← hpyo.denominator] at hq2
    step with is_zero_rational_spec hx.wf as ⟨c, hc⟩
    by_cases hx0 : Rational.value x = 0
    · rw [ite_eq_left (hc.mpr hx0)]
      unfold math.approximate.power_of_zero
      by_cases hneg : Rational.value y < 0
      · have hn : py.negative = true := by
          by_contra hf
          refine absurd hneg (not_lt.mpr ?_)
          rw [← hpyv]
          exact Parts.nonneg (by simpa using hf)
        rw [ite_eq_left hn, spec_ok, IsPower, ite_eq_left ⟨hx0, hneg⟩]
      · have hn : ¬ py.negative = true := fun ht => hneg (by rw [← hpyv]; exact hpy.wf.neg_of ht)
        rw [ite_eq_right hn]
        refine spec_mono nothing_spec fun r hr => ?_
        rw [IsPower, ite_eq_right (fun h => hneg h.2), ite_eq_right (by rw [hx0]; simp)]
        refine hr.rational ?_
        unfold realPower
        rw [hx0, ite_eq_right (lt_irrefl _), Rat.cast_zero, Real.zero_rpow]
        exact_mod_cast hy0
    · rw [ite_eq_right (fun h => hx0 (hc.mp h))]
      step with is_even_root_spec hpx hpy as ⟨e, he⟩
      rw [hpxv, hpyv] at he
      have hcase : ¬ (Rational.value x = 0 ∧ Rational.value y < 0) := fun h => hx0 h.1
      by_cases heven : Rational.value x < 0 ∧ Even (Rational.value y).den
      · rw [ite_eq_left (he.mpr heven), spec_ok, IsPower, ite_eq_right hcase, ite_eq_left heven]
      · rw [ite_eq_right (fun h => heven (he.mp h))]
        have hgoal : ∀ r, Approximates (realPower (Rational.value x) (Rational.value y)) r →
            IsPower (Rational.value x) (Rational.value y) r := by
          intro r hr
          rw [IsPower, ite_eq_right hcase, ite_eq_right heven]
          exact hr
        step with is_half_spec_monitored watch hpy as ⟨f, hf⟩
        rw [hpyv] at hf
        cases f with
        | true =>
          have hhalf := hf rfl
          have hx0' : 0 ≤ Rational.value x := by
            by_contra hn
            refine heven ⟨not_le.mp hn, ?_⟩
            rw [hhalf]
            have : (1 / 2 : ℚ).den = 2 := by norm_num
            rw [this]
            decide
          simp only [ite_true]
          refine spec_mono (sqrt_spec_monitored watch hx) fun r hr => hgoal r ?_
          have h1 := (hr.1 hx0').1
          have e1 : realPower (Rational.value x) (Rational.value y) =
              √(Rational.value x : ℝ) := by
            unfold realPower
            rw [ite_eq_right (not_lt.mpr hx0'), hhalf, Real.sqrt_eq_rpow]
            congr 1
            push_cast
            rfl
          rw [e1]
          exact h1
        | false =>
          simp only [Bool.false_eq_true, ite_false]
          refine spec_mono (power_of_nonzero_spec_monitored watch hpx hpy (by rw [hpxv]; exact hx0) hq2)
            fun r hr => hgoal r ?_
          rw [← hpxv, ← hpyv]
          exact hr

theorem power_spec {x y : math.rationals.Rational} (hx : Operand x) (hy : Operand y) :
    math.approximate.power x y ⦃ r => IsPower (Rational.value x) (Rational.value y) r ⦄ :=
  @power_spec_monitored plain x y hx hy

end Lemma.Proofs.Approximate
