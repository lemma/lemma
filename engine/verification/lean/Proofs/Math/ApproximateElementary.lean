module
public import Proofs.Math.ApproximateTrigonometry
public import Proofs.Math.ApproximateExponential
public import Proofs.Math.ApproximateLogarithm

/-! Square roots, exponentials and logarithms of `approximate` (`engine/src/core/math/approximate.rs`). -/

@[expose] public section

open Aeneas Aeneas.Std Result ControlFlow WP

namespace Lemma.Proofs.Approximate

open Lemma.Proofs.Notions

/-! ### Square roots -/

/-- The rounding of a square root from the integer part of one. -/
theorem rounded_root {n d : ℕ} (hd : 0 < d) :
    round (√((n : ℝ) / d) * 10 ^ 28) =
      (((Nat.sqrt (2 * 10 ^ 28 * (2 * 10 ^ 28) * n / d) + 1) / 2 : ℕ) : ℤ) := by
  generalize hT : 10 ^ 28 = T
  have hTr : (10 : ℝ) ^ 28 = T := by rw [← hT]; push_cast; ring
  rw [hTr]
  set z := √((n : ℝ) / d) * T with hz
  set k := 2 * T * (2 * T) * n / d with hk
  have hdr : (0 : ℝ) < d := by exact_mod_cast hd
  have hz2 : (2 * z) * (2 * z) = ((2 * T * (2 * T) * n : ℕ) : ℝ) / d := by
    have hs : √((n : ℝ) / d) * √((n : ℝ) / d) = (n : ℝ) / d :=
      Real.mul_self_sqrt (by positivity)
    rw [hz]
    push_cast
    linear_combination 4 * (T : ℝ) * T * hs
  have hz0 : 0 ≤ 2 * z := by positivity
  have hund := under_div (2 * T * (2 * T) * n) d hd
  rw [← hk, ← hz2] at hund
  have h1 : ((Nat.sqrt k : ℕ) : ℝ) ≤ 2 * z := by
    have h2 : ((Nat.sqrt k * Nat.sqrt k : ℕ) : ℝ) ≤ k := by exact_mod_cast Nat.sqrt_le k
    push_cast at h2
    nlinarith [hund.le]
  have h3 : 2 * z < (Nat.sqrt k : ℕ) + 1 := by
    have h4 : 2 * T * (2 * T) * n < d * (k + 1) := Nat.lt_mul_div_succ _ hd
    have h5 : (2 * z) * (2 * z) < k + 1 := by
      rw [hz2, div_lt_iff₀ hdr]
      have : ((2 * T * (2 * T) * n : ℕ) : ℝ) < ((d * (k + 1) : ℕ) : ℝ) := by exact_mod_cast h4
      push_cast at this ⊢
      linarith
    have h6 : ((k + 1 : ℕ) : ℝ) ≤ (((Nat.sqrt k + 1) * (Nat.sqrt k + 1) : ℕ) : ℝ) := by
      exact_mod_cast Nat.lt_succ_sqrt k
    push_cast at h6
    by_contra hn
    have hn : (Nat.sqrt k : ℝ) + 1 ≤ 2 * z := not_lt.mp hn
    have : ((Nat.sqrt k : ℝ) + 1) * ((Nat.sqrt k : ℝ) + 1) ≤ 2 * z * (2 * z) := by gcongr
    linarith
  set r := Nat.sqrt k
  have hr1 : (((r + 1) / 2 * 2 : ℕ) : ℝ) ≤ ((r + 1 : ℕ) : ℝ) := by
    exact_mod_cast Nat.div_mul_le_self (r + 1) 2
  have hr2 : ((r + 1 : ℕ) : ℝ) ≤ (((r + 1) / 2 * 2 + 1 : ℕ) : ℝ) := by
    have : r + 1 ≤ (r + 1) / 2 * 2 + 1 := by omega
    exact_mod_cast this
  push_cast at hr1 hr2
  refine round_eq_of ?_ ?_
  · rw [Int.cast_natCast]; linarith
  · rw [Int.cast_natCast]; linarith

theorem rounded_square_root_spec_monitored (watch : Monitor) {a : math.rationals.Parts} (ha : Parts.Operand a)
    (hi : Irrational √(magnitude a)) :
    Watch.approximate.rounded_square_root watch a ⦃ r => Approximates √(magnitude a) r ∧
      r ≠ .NotDecided ⦄ := by
  unfold Watch.approximate.rounded_square_root
  have hu := usize_large
  step with parts_spec_monitored watch as ⟨p, hp, hpv⟩
  step with Watch.double_spec watch hp (by omega) as ⟨t, ht, htv⟩
  step with Watch.multiply_spec watch ht ht (by omega) as ⟨q, hq, hqv⟩
  step with Watch.multiply_spec watch hq ha.numerator (by omega) as ⟨s, hs, hsv⟩
  step with Watch.divide_spec watch hs ha.wf.denominator ha.wf.pos (by omega) as ⟨d, hd, _, hdv, _⟩
  step with square_root_spec_monitored watch (hd.mono (by omega : _ ≤ 4000)) as ⟨r, hr, hrv⟩
  have hrl : LimbsWithin 2000 r :=
    (hd.mono (by omega : _ ≤ 2000)).le hr (by rw [hrv]; exact Nat.sqrt_le_self _)
  step as ⟨o, ho, hov⟩
  step with Watch.add_spec watch hrl ((LimbsWithin.small ho (by rw [hov]; decide)).mono
    (by omega : 1 ≤ 2000)) (by omega) as ⟨m, hm, hmv⟩
  step as ⟨w, hw, hwv⟩
  step with Watch.divide_spec watch hm hw (by rw [hwv]; decide) (by omega) as ⟨e, he, _, hev, _⟩
  refine spec_mono (multiple_spec_monitored watch false he (by omega) (by omega)) fun x hx => ?_
  have hround := rounded_root (n := Natural.value a.numerator) ha.wf.pos
  have hN : Natural.value e.quotient = (Nat.sqrt (2 * 10 ^ 28 * (2 * 10 ^ 28) *
      Natural.value a.numerator / Natural.value a.denominator) + 1) / 2 := by
    rw [hev, hmv, hwv, hov, hrv, hdv, hsv, hqv, htv, hpv]
  rw [← hN] at hround
  have h1 := rounded_signed hi false hround
  simp only [Bool.false_eq_true, ite_false] at h1
  refine ⟨hx.irrational hi h1, ?_⟩
  rintro rfl
  exact hx

theorem rounded_square_root_spec {a : math.rationals.Parts} (ha : Parts.Operand a)
    (hi : Irrational √(magnitude a)) :
    math.approximate.rounded_square_root a ⦃ r => Approximates √(magnitude a) r ∧
      r ≠ .NotDecided ⦄ :=
  @rounded_square_root_spec_monitored plain a ha hi

/-- The square root of an operand with an exact root. -/
theorem sqrt_of_roots {n d x y : ℕ} (hn : x ^ 2 = n) (hd : y ^ 2 = d) :
    (((x : ℚ) / y : ℚ) : ℝ) = √((n : ℝ) / d) := by
  rw [← hn, ← hd]
  push_cast
  rw [← div_pow, Real.sqrt_sq (by positivity)]

theorem irrational_sqrt_of {a : math.rationals.Parts} (ha : Parts.Wf a)
    (h : ¬ ((∃ x, x ^ 2 = Natural.value a.numerator) ∧
      ∃ y, y ^ 2 = Natural.value a.denominator)) : Irrational √(magnitude a) := by
  have hd0 : (0 : ℚ) < Natural.value a.denominator := by exact_mod_cast ha.pos
  have hn0 : 0 < Natural.value a.numerator := by
    by_contra hz
    have hz : Natural.value a.numerator = 0 := by omega
    have hc := ha.coprime
    rw [hz, Nat.coprime_zero_left] at hc
    exact h ⟨⟨0, by rw [hz]; rfl⟩, ⟨1, by rw [hc]; rfl⟩⟩
  have hn0q : (0 : ℚ) < Natural.value a.numerator := by exact_mod_cast hn0
  have hnd := signed_num_den false ha.pos ha.coprime
  simp only [signed_false, Bool.false_eq_true, ite_false] at hnd
  have hi := (irrational_rpow_rat_iff ((Natural.value a.numerator : ℚ) /
    Natural.value a.denominator) (1 / 2) (by positivity)).mpr ?_
  · have e : (((1 / 2 : ℚ) : ℚ) : ℝ) = 1 / 2 := by push_cast; rfl
    rw [e, ← Real.sqrt_eq_rpow] at hi
    push_cast at hi
    exact hi
  · have hden : (1 / 2 : ℚ).den = 2 := by norm_num
    rw [hden, hnd.1, hnd.2]
    rintro ⟨x, y, hx, hy⟩
    exact h ⟨⟨x, by exact_mod_cast hx.symm⟩, ⟨y, hy.symm⟩⟩

/-- Exact classification before the optional numerical preview. -/
def RootResult (a : ℚ) : math.quadratic.SquareRoot → Prop
  | .Rational q => 0 ≤ a ∧ Operand q ∧ (Rational.value q : ℝ) = √(a : ℝ)
  | .Radical p => 0 ≤ a ∧ Parts.Operand p ∧ Parts.value p = a ∧ Irrational √(a : ℝ)
  | .OutsideDomain => a < 0

theorem square_root_of_spec_monitored (watch : Monitor) {a : math.rationals.Parts} (ha : Parts.Operand a)
    (h : 0 ≤ Parts.value a)
    {x y : Option math.naturals.Natural} (hx : IsRoot (Natural.value a.numerator) 2 x)
    (hy : IsRoot (Natural.value a.denominator) 2 y) :
    Watch.quadratic.square_root_of watch a x y ⦃ r => RootResult (Parts.value a) r ⦄ := by
  have mag : (Parts.value a : ℝ) = magnitude a := by
    rw [← magnitude_rat, abs_of_nonneg h]
  unfold Watch.quadratic.square_root_of
  cases x with
  | none =>
    simp only [spec_ok, RootResult, mag]
    exact ⟨h,ha,trivial,irrational_sqrt_of ha.wf fun sq => hx sq.1⟩
  | some n =>
    cases y with
    | none =>
      simp only [spec_ok, RootResult, mag]
      exact ⟨h,ha,trivial,irrational_sqrt_of ha.wf fun sq => hy sq.2⟩
    | some d =>
      obtain ⟨hn,en⟩ := hx
      obtain ⟨hd,ed⟩ := hy
      have pos := ha.wf.pos
      rw [← ed] at pos
      have hd0 : 0 < Natural.value d := Nat.pos_of_ne_zero (by
        intro hz
        simp [hz] at pos)
      have ln := (Nat.le_self_pow two_ne_zero (Natural.value n)).trans_eq en
      have ld := (Nat.le_self_pow two_ne_zero (Natural.value d)).trans_eq ed
      simp only
      step with Watch.ratio_spec watch false (ha.numerator.le hn ln) (ha.denominator.le hd ld)
        hd0 (by decide) as ⟨k,vk,ek⟩
      simp only [RootResult]
      refine ⟨h,⟨vk,?_⟩,?_⟩
      · rw [ek]
        have cop := Nat.Coprime.of_dvd_left ⟨_,en.symm.trans (sq _)⟩ ha.wf.coprime
        have both := Nat.Coprime.of_dvd_right ⟨_,ed.symm.trans (sq _)⟩ cop
        obtain ⟨bn,bd⟩ := ha.wf.fits_iff.mp ha.fits
        exact (fits_signed false hd0 both).mpr ⟨ln.trans_lt bn,ld.trans_lt bd⟩
      · rw [ek, signed_false, mag]
        exact sqrt_of_roots en ed

theorem square_root_classification_monitored (watch : Monitor) {a : math.rationals.Rational} (ha : Operand a) :
    Watch.quadratic.square_root watch a ⦃ r => RootResult (Rational.value a) r ⦄ := by
  unfold Watch.quadratic.square_root
  step with is_negative_spec ha.wf as ⟨n, hn⟩
  split_ifs with h
  · exact (by simp only [spec_ok, RootResult]; exact hn.mp h)
  · have h0 : 0 ≤ Rational.value a := not_lt.mp fun hl => h (hn.mpr hl)
    step with Watch.parts_spec watch ha as ⟨p, hp, hpo, hpv⟩
    rw [← hpv] at h0 ⊢
    step with exact_square_root_spec_monitored watch (hp.numerator.mono (by omega : 1024 ≤ 4000)) as ⟨x, hx⟩
    step with exact_square_root_spec_monitored watch (hp.denominator.mono (by omega : 1024 ≤ 4000)) as ⟨y, hy⟩
    exact square_root_of_spec_monitored watch hp h0 hx hy

theorem square_root_classification {a : math.rationals.Rational} (ha : Operand a) :
    math.quadratic.square_root a ⦃ r => RootResult (Rational.value a) r ⦄ :=
  @square_root_classification_monitored plain a ha

/-- Only irrational square roots invoke rounding. -/
theorem sqrt_spec_monitored (watch : Monitor) {a : math.rationals.Rational} (ha : Operand a) :
    Watch.approximate.sqrt watch a ⦃ r => (0 ≤ Rational.value a →
        Approximates √(Rational.value a : ℝ) r ∧ r ≠ .NotDecided) ∧
      (Rational.value a < 0 → r = .OutsideDomain) ⦄ := by
  unfold Watch.approximate.sqrt
  step with square_root_classification_monitored watch ha as ⟨s,hs⟩
  cases s with
  | OutsideDomain =>
    simp only [spec_ok, RootResult] at *
    exact ⟨fun h => absurd hs (not_lt.mpr h),fun _ => trivial⟩
  | Rational q =>
    obtain ⟨h,v,e⟩ := hs
    simp only [spec_ok]
    exact ⟨fun _ => ⟨⟨v,.inl e⟩,by simp⟩,fun hl => absurd hl (not_lt.mpr h)⟩
  | Radical p =>
    obtain ⟨h,hp,ep,irr⟩ := hs
    have mag : magnitude p = (Rational.value a : ℝ) := by
      rw [← magnitude_rat, ep, abs_of_nonneg h]
    rw [← mag] at irr ⊢
    exact spec_mono (rounded_square_root_spec_monitored watch hp irr)
      fun _ hr => ⟨fun _ => hr,fun hl => absurd hl (not_lt.mpr h)⟩

theorem sqrt_spec {a : math.rationals.Rational} (ha : Operand a) :
    math.approximate.sqrt a ⦃ r => (0 ≤ Rational.value a →
        Approximates √(Rational.value a : ℝ) r ∧ r ≠ .NotDecided) ∧
      (Rational.value a < 0 → r = .OutsideDomain) ⦄ :=
  @sqrt_spec_monitored plain a ha

/-! ### Logarithms -/

theorem log_of_spec_monitored (watch : Monitor) {s : Bool} {a b : math.naturals.Natural} (ha : LimbsWithin 1024 a)
    (hb : LimbsWithin 1024 b) (h0 : 0 < Natural.value b)
    (h : Natural.value b ≤ Natural.value a)
    (hi : Irrational (Real.log ((Natural.value a : ℝ) / Natural.value b))) :
    Watch.approximate.log_of watch s a b ⦃ r => Approximates
      (if s then -Real.log ((Natural.value a : ℝ) / Natural.value b)
        else Real.log ((Natural.value a : ℝ) / Natural.value b)) r ⦄ := by
  unfold Watch.approximate.log_of
  step with logarithm_spec_monitored watch (precision := 17#usize) ha hb h0 (by simp) h as ⟨f, hf, hfn⟩
  step with Watch.without_spec watch f 2#usize (hf.length.trans (by omega)) as ⟨m, hm, hmv⟩
  have hmv : Natural.value m = Natural.value f / base ^ 2 := hmv
  have hfn : |(Natural.value f : ℝ) - (base : ℝ) ^ 17 *
      Real.log ((Natural.value a : ℝ) / Natural.value b)| ≤ 2 ^ 35 := hfn
  have hund := under_div (Natural.value f) (base ^ 2) (pow_base_pos 2)
  rw [← hmv] at hund
  push_cast at hund
  have hB := base_pow_pos 2
  have hB2 : (2 : ℝ) ^ 35 ≤ (base : ℝ) ^ 2 := by rw [base_real]; norm_num
  have hres : |(Natural.value m : ℝ) - (base : ℝ) ^ 15 *
      Real.log ((Natural.value a : ℝ) / Natural.value b)| ≤ 2 := by
    refine abs_add_three hund.abs (e := 1) ?_ (by norm_num)
    have e1 : (Natural.value f : ℝ) / (base : ℝ) ^ 2 - (base : ℝ) ^ 15 *
        Real.log ((Natural.value a : ℝ) / Natural.value b) =
        (Natural.value f - (base : ℝ) ^ 17 *
          Real.log ((Natural.value a : ℝ) / Natural.value b)) / (base : ℝ) ^ 2 := by
      rw [show (17 : ℕ) = 15 + 2 by rfl, pow_add]
      field_simp
    rw [e1, abs_div, abs_of_pos hB, div_le_one hB]
    exact hfn.trans hB2
  exact decided_spec_monitored watch s (hf.le hm (by rw [hmv]; exact Nat.div_le_self _ _)) (by simp) hi
    (small_error (by norm_num : 1 ≤ 32) (by norm_num at hres ⊢; exact hres))

theorem log_of_spec {s : Bool} {a b : math.naturals.Natural} (ha : LimbsWithin 1024 a)
    (hb : LimbsWithin 1024 b) (h0 : 0 < Natural.value b)
    (h : Natural.value b ≤ Natural.value a)
    (hi : Irrational (Real.log ((Natural.value a : ℝ) / Natural.value b))) :
    math.approximate.log_of s a b ⦃ r => Approximates
      (if s then -Real.log ((Natural.value a : ℝ) / Natural.value b)
        else Real.log ((Natural.value a : ℝ) / Natural.value b)) r ⦄ :=
  @log_of_spec_monitored plain s a b ha hb h0 h hi

/-- `log` (`approximate`). -/
theorem log_spec_monitored (watch : Monitor) {a : math.rationals.Rational} (ha : Operand a) :
    Watch.approximate.log watch a ⦃ r => (0 < Rational.value a →
        Approximates (Real.log (Rational.value a)) r) ∧
      (Rational.value a ≤ 0 → r = .OutsideDomain) ⦄ := by
  unfold Watch.approximate.log
  step with is_negative_spec ha.wf as ⟨n, hn⟩
  split_ifs with h
  · simp only [spec_ok]
    have := hn.mp h
    exact ⟨fun h0 => absurd this (not_lt.mpr h0.le), fun _ => by trivial⟩
  · have h0 : 0 ≤ Rational.value a := not_lt.mp fun hl => h (hn.mpr hl)
    step with is_zero_rational_spec ha.wf as ⟨b, hb⟩
    split_ifs with hz
    · simp only [spec_ok]
      rw [hb.mp hz]
      exact ⟨fun h => absurd h (lt_irrefl _), fun _ => by trivial⟩
    · have hne : Rational.value a ≠ 0 := fun h => hz (hb.mpr h)
      have hpos : 0 < Rational.value a := lt_of_le_of_ne h0 (Ne.symm hne)
      step with Watch.parts_spec watch ha as ⟨p, hp, hpo, hpv⟩
      rw [← hpv] at hne hpos ⊢
      have hneg : p.negative = false := by
        cases hq : p.negative
        · rfl
        · exact absurd (hp.wf.neg_of hq) (not_lt.mpr hpos.le)
      have e : (Parts.value p : ℝ) = magnitude p := by
        rw [value_real, hneg]
        simp
      have hgoal : ∀ r, Approximates (Real.log (Parts.value p)) r →
          (0 < Parts.value p → Approximates (Real.log (Parts.value p)) r) ∧
          (Parts.value p ≤ 0 → r = .OutsideDomain) :=
        fun r hr => ⟨fun _ => hr, fun h => absurd hpos (not_lt.mpr h)⟩
      have hn0 := numerator_pos hp hne
      have hd0 := hp.wf.pos
      have hn0r : (0 : ℝ) < Natural.value p.numerator := by exact_mod_cast hn0
      have hd0r : (0 : ℝ) < Natural.value p.denominator := by exact_mod_cast hd0
      unfold Watch.approximate.log_positive
      step with compare_natural_spec hp.wf.numerator hp.wf.denominator as ⟨o, ho⟩
      have hirr : Natural.value p.numerator ≠ Natural.value p.denominator →
          Irrational (Real.log (magnitude p)) := by
        intro hnd
        rw [← e]
        refine irrational_log_rat _ hpos fun h1 => hnd ?_
        have h2 : (Parts.value p : ℝ) = 1 := by rw [h1]; simp
        rw [e, magnitude, div_eq_one_iff_eq hd0r.ne'] at h2
        exact_mod_cast h2
      cases o with
      | Less =>
        have ho : Natural.value p.numerator < Natural.value p.denominator := ho
        have hi := hirr ho.ne
        have hlog : Real.log ((Natural.value p.denominator : ℝ) / Natural.value p.numerator) =
            -Real.log (magnitude p) := by
          rw [magnitude, ← Real.log_inv, inv_div]
        have hl := log_of_spec_monitored watch (s := true) hp.denominator hp.numerator hn0 ho.le
          (by rw [hlog]; exact hi.neg)
        simp only [ite_true, hlog, neg_neg, ← e] at hl
        exact spec_mono hl fun r hr => hgoal r hr
      | Equal =>
        have ho : Natural.value p.numerator = Natural.value p.denominator := ho
        refine spec_mono nothing_spec fun r hr => hgoal r (hr.rational ?_)
        rw [e, magnitude, ho, div_self hd0r.ne']
        simp
      | Greater =>
        have ho : Natural.value p.denominator < Natural.value p.numerator := ho
        have hl := log_of_spec_monitored watch (s := false) hp.numerator hp.denominator hd0 ho.le
          (hirr ho.ne')
        simp only [Bool.false_eq_true, ite_false] at hl
        rw [← magnitude, ← e] at hl
        exact spec_mono hl fun r hr => hgoal r hr

theorem log_spec {a : math.rationals.Rational} (ha : Operand a) :
    math.approximate.log a ⦃ r => (0 < Rational.value a →
        Approximates (Real.log (Rational.value a)) r) ∧
      (Rational.value a ≤ 0 → r = .OutsideDomain) ⦄ :=
  @log_spec_monitored plain a ha

end Lemma.Proofs.Approximate
