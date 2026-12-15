module
public import Proofs.Math.ApproximatePowers
public import Proofs.Math.ApproximateRoots

/-! The trigonometric enclosures of `engine/src/core/math/enclosures.rs`: pi, arctangents, arccosines, and
the reduction of angles. -/

@[expose] public section

open Aeneas Aeneas.Std Result ControlFlow WP

namespace Lemma.Proofs.Approximate


/-! ### Quotients in units -/

theorem base_pow_ge {k : ℕ} (hk : 0 < k) : (2 : ℝ) ^ 32 ≤ (base : ℝ) ^ k := by
  have h1 : (1 : ℝ) ≤ base := by rw [base_eq]; norm_num
  calc (2 : ℝ) ^ 32 = (base : ℝ) ^ 1 := by rw [base_eq]; norm_num
    _ ≤ (base : ℝ) ^ k := pow_le_pow_right₀ h1 hk

theorem base_pow_one_le (k : ℕ) : (1 : ℝ) ≤ (base : ℝ) ^ k :=
  one_le_pow₀ (by rw [base_eq]; norm_num)

/-- A natural difference, zero when negative, against a real one that is not far below zero. -/
theorem difference_near {a b : ℕ} {x e g : ℝ} (h : |(a : ℝ) - b - x| ≤ e) (hx : -g ≤ x)
    (hg : 0 ≤ g) : |((a - b : ℕ) : ℝ) - x| ≤ e + g := by
  rw [abs_le] at h ⊢
  by_cases hab : b ≤ a
  · rw [Nat.cast_sub hab]
    constructor <;> linarith
  · have hab : a ≤ b := by omega
    have hr : (a : ℝ) ≤ b := by exact_mod_cast hab
    rw [Nat.sub_eq_zero_of_le hab, Nat.cast_zero]
    constructor <;> linarith

theorem sized_of_near {a : math.naturals.Natural} {k : ℕ} {x c e : ℝ} (ha : Natural.Wf a)
    (h : |(Natural.value a : ℝ) - (base : ℝ) ^ k * x| ≤ e) (hx : x ≤ c) (he : 0 ≤ e)
    (hc : c + e < base) : LimbsWithin (k + 1) a := by
  have hp := base_pow_one_le k
  refine sized_of_le ha (c := c + e) ?_ hc
  have h1 := (abs_le.mp h).2
  have h2 : (base : ℝ) ^ k * x ≤ (base : ℝ) ^ k * c := by gcongr
  nlinarith

theorem scaled_spec_monitored (watch : Monitor) {a b : math.naturals.Natural} {k : ℕ} {precision : Usize} (ha : LimbsWithin k a)
    (hb : Natural.Wf b) (h0 : 0 < Natural.value b) (h : k + precision.val ≤ 60000) :
    Watch.enclosures.scaled watch a b precision ⦃ r => LimbsWithin (k + precision.val + 1) r ∧
      Natural.value r = Natural.value a * base ^ precision.val / Natural.value b ⦄ := by
  unfold Watch.enclosures.scaled
  step as ⟨u, hu, huv⟩
  step with Watch.multiply_spec watch ha (LimbsWithin.unit hu huv) (by omega) as ⟨n, hn, hnv⟩
  step with Watch.divide_spec watch hn hb h0 (by omega) as ⟨d, hd, _, hdv, _⟩
  exact ⟨hd.mono (by omega), by rw [hdv, hnv, huv]⟩

theorem scaled_spec {a b : math.naturals.Natural} {k : ℕ} {precision : Usize} (ha : LimbsWithin k a)
    (hb : Natural.Wf b) (h0 : 0 < Natural.value b) (h : k + precision.val ≤ 60000) :
    math.enclosures.scaled a b precision ⦃ r => LimbsWithin (k + precision.val + 1) r ∧
      Natural.value r = Natural.value a * base ^ precision.val / Natural.value b ⦄ :=
  @scaled_spec_monitored plain a b k precision ha hb h0 h

theorem scaled_under (a b k : ℕ) (hb : 0 < b) :
    Under 1 (a * base ^ k / b) ((base : ℝ) ^ k * ((a : ℝ) / b)) := by
  have h := under_div (a * base ^ k) b hb
  have e : ((a * base ^ k : ℕ) : ℝ) / b = (base : ℝ) ^ k * ((a : ℝ) / b) := by push_cast; ring
  rwa [e] at h

theorem shortened_spec_monitored (watch : Monitor) {a b : math.naturals.Natural} {k : ℕ} {precision : Usize}
    (ha : LimbsWithin k a) (hb : LimbsWithin k b) (h0 : 0 < Natural.value b)
    (h : k + precision.val ≤ 50000) :
    Watch.enclosures.shortened watch a b precision ⦃ r => Fraction.Ok (k + precision.val + 1) r ∧
      Fraction.value r ≤ (Natural.value a : ℝ) / Natural.value b ∧
      (base : ℝ) ^ precision.val * ((Natural.value a : ℝ) / Natural.value b) ≤
        (base : ℝ) ^ precision.val * Fraction.value r + 1 ⦄ := by
  unfold Watch.enclosures.shortened
  step as ⟨c, hc⟩
  split_ifs with hle
  · step with Watch.clone_spec watch ha (by omega) as ⟨a', ha'⟩
    step with Watch.clone_spec watch hb (by omega) as ⟨b', hb'⟩
    subst ha' hb'
    exact ⟨⟨ha.mono (by omega), hb.mono (by omega), h0⟩, le_refl _, by simp [Fraction.value]⟩
  · step with scaled_spec_monitored watch (precision := precision) ha hb.wf h0 (by omega) as ⟨n, hn, hnv⟩
    step as ⟨u, hu, huv⟩
    have hp := base_pow_pos precision.val
    have hs := scaled_under (Natural.value a) (Natural.value b) precision.val h0
    rw [← hnv] at hs
    have hv : Fraction.value ⟨n, u⟩ = (Natural.value n : ℝ) / (base : ℝ) ^ precision.val := by
      simp only [Fraction.value, huv]
      push_cast
      rfl
    refine ⟨⟨hn, (LimbsWithin.unit hu huv).mono (by omega), ?_⟩, ?_, ?_⟩
    · simp only [huv]; exact pow_base_pos _
    · rw [hv, div_le_iff₀ hp, mul_comm]
      exact hs.le
    · rw [hv, mul_div_cancel₀ _ hp.ne']
      exact hs.near

theorem shortened_spec {a b : math.naturals.Natural} {k : ℕ} {precision : Usize}
    (ha : LimbsWithin k a) (hb : LimbsWithin k b) (h0 : 0 < Natural.value b)
    (h : k + precision.val ≤ 50000) :
    math.enclosures.shortened a b precision ⦃ r => Fraction.Ok (k + precision.val + 1) r ∧
      Fraction.value r ≤ (Natural.value a : ℝ) / Natural.value b ∧
      (base : ℝ) ^ precision.val * ((Natural.value a : ℝ) / Natural.value b) ≤
        (base : ℝ) ^ precision.val * Fraction.value r + 1 ⦄ :=
  @shortened_spec_monitored plain a b k precision ha hb h0 h

theorem inverse_spec_monitored (watch : Monitor) (n : U32) (hn : 0 < n.val) :
    Watch.enclosures.inverse watch n ⦃ r => Fraction.Ok 1 r ∧ Fraction.value r = 1 / n.val ⦄ := by
  unfold Watch.enclosures.inverse
  step as ⟨o, ho, hov⟩
  step as ⟨s, hs, hsv⟩
  refine ⟨⟨LimbsWithin.small ho (by rw [hov]; decide), LimbsWithin.small hs ?_, ?_⟩, ?_⟩
  · rw [hsv]; exact limb_lt n
  · simp only [hsv]; exact hn
  · simp [Fraction.value, hov, hsv]

theorem inverse_spec (n : U32) (hn : 0 < n.val) :
    math.enclosures.inverse n ⦃ r => Fraction.Ok 1 r ∧ Fraction.value r = 1 / n.val ⦄ :=
  @inverse_spec_monitored plain n hn

/-! ### Pi -/

theorem half_pi_spec_monitored (watch : Monitor) {precision : Usize} (hk : precision.val ≤ 4096) (h0 : 0 < precision.val) :
    Watch.enclosures.half_pi watch precision ⦃ r => LimbsWithin (precision.val + 1) r ∧
      |(Natural.value r : ℝ) - (base : ℝ) ^ precision.val * (Real.pi / 2)| ≤ 2 ^ 21 ⦄ := by
  have hu := usize_large
  unfold Watch.enclosures.half_pi
  step with inverse_spec_monitored watch 5#u32 (by decide) as ⟨f, hf, hfv⟩
  step with arctangent_series_spec_monitored watch hf hk (by omega) (by rw [hfv]; norm_num) as ⟨a, ha, hae⟩
  step with inverse_spec_monitored watch 239#u32 (by decide) as ⟨g, hg, hgv⟩
  step with arctangent_series_spec_monitored watch hg hk (by omega) (by rw [hgv]; norm_num) as ⟨b, hb, hbe⟩
  have hfv : Fraction.value f = 1 / 5 := by rw [hfv]; norm_num
  have hgv : Fraction.value g = 1 / 239 := by rw [hgv]; norm_num
  rw [hfv] at hae
  rw [hgv] at hbe
  have hbound : ∀ x : ℝ, Real.arctan x ≤ 2 := fun x => by
    linarith [Real.arctan_lt_pi_div_two x, Real.pi_le_four]
  have hal := sized_of_near ha hae (hbound _) (by norm_num) (by rw [base_eq]; norm_num)
  have hbl := sized_of_near hb hbe (hbound _) (by norm_num) (by rw [base_eq]; norm_num)
  step as ⟨e, he, hev⟩
  step with Watch.multiply_spec watch hal (LimbsWithin.small he (by rw [hev]; decide)) (by omega)
    as ⟨m, hm, hmv⟩
  step with Watch.double_spec watch hbl (by omega) as ⟨d, hd, hdv⟩
  step with Watch.difference_spec watch hm.wf hd.wf (hm.length.trans (by omega)) as ⟨r, hr, hrv⟩
  have hp := base_pow_pos precision.val
  have hnear : |((Natural.value m : ℕ) : ℝ) - (Natural.value d : ℕ) -
      (base : ℝ) ^ precision.val * (Real.pi / 2)| ≤ 10 * 2 ^ 17 := by
    rw [hmv, hdv, hev, half_pi_eq]
    push_cast
    rw [abs_le] at hae hbe ⊢
    constructor <;> nlinarith [hae.1, hae.2, hbe.1, hbe.2]
  have hres := difference_near (g := 0) hnear (by rw [neg_zero]; positivity) le_rfl
  rw [← hrv] at hres
  have hres : |(Natural.value r : ℝ) - (base : ℝ) ^ precision.val * (Real.pi / 2)| ≤ 2 ^ 21 :=
    hres.trans (by norm_num)
  exact ⟨sized_of_near hr hres (c := 2) (by linarith [Real.pi_le_four]) (by norm_num)
    (by rw [base_eq]; norm_num), hres⟩

theorem half_pi_spec {precision : Usize} (hk : precision.val ≤ 4096) (h0 : 0 < precision.val) :
    math.enclosures.half_pi precision ⦃ r => LimbsWithin (precision.val + 1) r ∧
      |(Natural.value r : ℝ) - (base : ℝ) ^ precision.val * (Real.pi / 2)| ≤ 2 ^ 21 ⦄ :=
  @half_pi_spec_monitored plain precision hk h0

/-! ### Arctangents -/

theorem arctan_le_two (x : ℝ) : Real.arctan x ≤ 2 := by
  linarith [Real.arctan_lt_pi_div_two x, Real.pi_le_four]

/-- The arctangent of a shortened quotient. -/
theorem arctangent_shortened_spec_monitored (watch : Monitor) {a b : math.naturals.Natural} {k : ℕ} {precision : Usize}
    (ha : LimbsWithin k a) (hb : LimbsWithin k b) (h0 : 0 < Natural.value b)
    (hk : k ≤ 4000) (hp : precision.val ≤ 4096)
    (h1 : (Natural.value a : ℝ) / Natural.value b ≤ 1 / 2) :
    (do
      let f ← Watch.enclosures.shortened watch a b precision
      Watch.enclosures.arctangent_series watch f precision) ⦃ r => Natural.Wf r ∧
      |(Natural.value r : ℝ) - (base : ℝ) ^ precision.val *
        Real.arctan ((Natural.value a : ℝ) / Natural.value b)| ≤ 2 ^ 18 ⦄ := by
  step with shortened_spec_monitored watch ha hb h0 (precision := precision) (by omega) as ⟨f, hf, hfle, hfn⟩
  step with arctangent_series_spec_monitored watch hf hp (by omega) (hfle.trans h1) as ⟨r, hr, hre⟩
  refine ⟨hr, ?_⟩
  have hpos := base_pow_pos precision.val
  have hl := abs_arctan_sub_le (Fraction.value f) ((Natural.value a : ℝ) / Natural.value b)
  rw [abs_of_nonpos (by linarith : Fraction.value f -
    (Natural.value a : ℝ) / Natural.value b ≤ 0)] at hl
  have hl2 := mul_le_mul_of_nonneg_left hl hpos.le
  rw [← abs_of_pos hpos, ← abs_mul, abs_of_pos hpos, abs_le] at hl2
  rw [abs_le] at hre ⊢
  constructor <;> linarith [hre.1, hre.2, hl2.1, hl2.2]

theorem arctangent_shortened_spec {a b : math.naturals.Natural} {k : ℕ} {precision : Usize}
    (ha : LimbsWithin k a) (hb : LimbsWithin k b) (h0 : 0 < Natural.value b)
    (hk : k ≤ 4000) (hp : precision.val ≤ 4096)
    (h1 : (Natural.value a : ℝ) / Natural.value b ≤ 1 / 2) :
    (do
      let f ← math.enclosures.shortened a b precision
      math.enclosures.arctangent_series f precision) ⦃ r => Natural.Wf r ∧
      |(Natural.value r : ℝ) - (base : ℝ) ^ precision.val *
        Real.arctan ((Natural.value a : ℝ) / Natural.value b)| ≤ 2 ^ 18 ⦄ :=
  @arctangent_shortened_spec_monitored plain a b k precision ha hb h0 hk hp h1

theorem arctangent_upper_spec_monitored (watch : Monitor) {a b : math.naturals.Natural} {k : ℕ} {precision : Usize}
    (ha : LimbsWithin k a) (hb : LimbsWithin k b) (h0 : 0 < Natural.value b)
    (hk : k ≤ 3000) (hp : precision.val ≤ 4096) (hab : Natural.value a ≤ Natural.value b)
    (h2 : Natural.value b ≤ 2 * Natural.value a) :
    Watch.enclosures.arctangent_upper watch a b precision ⦃ r => LimbsWithin (precision.val + 1) r ∧
      |(Natural.value r : ℝ) - (base : ℝ) ^ precision.val *
        Real.arctan ((Natural.value a : ℝ) / Natural.value b)| ≤ 2 ^ 19 ⦄ := by
  have hu := usize_large
  unfold Watch.enclosures.arctangent_upper
  step with Watch.double_spec watch ha (by omega) as ⟨n, hn, hnv⟩
  step with Watch.difference_spec watch hn.wf hb.wf (hn.length.trans (by omega)) as ⟨m, hm, hmv⟩
  step with Watch.double_spec watch hb (by omega) as ⟨d, hd, hdv⟩
  step with Watch.add_spec watch hd (ha.mono (by omega : k ≤ k + 1)) (by omega) as ⟨s, hs, hsv⟩
  have hml : LimbsWithin (k + 1 + 1) m :=
    (hn.le hm (by rw [hmv]; omega)).mono (by omega)
  have hs0 : 0 < Natural.value s := by omega
  have hbr : (0 : ℝ) < Natural.value b := by exact_mod_cast h0
  have har : (0 : ℝ) ≤ Natural.value a := Nat.cast_nonneg _
  have habr : (Natural.value a : ℝ) ≤ Natural.value b := by exact_mod_cast hab
  have hq : (Natural.value m : ℝ) / Natural.value s =
      (2 * ((Natural.value a : ℝ) / Natural.value b) - 1) /
        (2 + (Natural.value a : ℝ) / Natural.value b) := by
    rw [hmv, hsv, hnv, hdv, Nat.cast_sub h2]
    push_cast
    field_simp
  have hqle : (Natural.value m : ℝ) / Natural.value s ≤ 1 / 2 := by
    have hsr : (0 : ℝ) < Natural.value s := by exact_mod_cast hs0
    rw [div_le_iff₀ hsr, hmv, hsv, hnv, hdv, Nat.cast_sub h2]
    push_cast
    linarith
  step with shortened_spec_monitored watch hml hs hs0 (precision := precision) (by omega) as ⟨f, hf, hfle, hfn⟩
  step with inverse_spec_monitored watch 2#u32 (by decide) as ⟨i, hi, hiv⟩
  step with arctangent_series_spec_monitored watch hi hp (by omega) (by rw [hiv]; norm_num) as ⟨x, hx, hxe⟩
  step with arctangent_series_spec_monitored watch hf hp (by omega) (hfle.trans hqle) as ⟨y, hy, hye⟩
  have hxl := sized_of_near hx hxe (arctan_le_two _) (by norm_num) (by rw [base_eq]; norm_num)
  have hyl := sized_of_near hy hye (arctan_le_two _) (by norm_num) (by rw [base_eq]; norm_num)
  step with Watch.add_spec watch hxl hyl (by omega) as ⟨r, hr, hrv⟩
  have hpos := base_pow_pos precision.val
  have hl := abs_arctan_sub_le (Fraction.value f) ((Natural.value m : ℝ) / Natural.value s)
  rw [abs_of_nonpos (by linarith : Fraction.value f -
    (Natural.value m : ℝ) / Natural.value s ≤ 0)] at hl
  have hl2 := mul_le_mul_of_nonneg_left hl hpos.le
  rw [← abs_of_pos hpos, ← abs_mul, abs_of_pos hpos, abs_le] at hl2
  have hsum := arctan_upper (x := (Natural.value a : ℝ) / Natural.value b) (by positivity)
  rw [← hq] at hsum
  have hiv : Fraction.value i = 1 / 2 := by rw [hiv]; norm_num
  rw [hiv] at hxe
  have hres : |(Natural.value r : ℝ) - (base : ℝ) ^ precision.val *
      Real.arctan ((Natural.value a : ℝ) / Natural.value b)| ≤ 2 ^ 19 := by
    rw [hsum, hrv]
    push_cast
    rw [abs_le] at hxe hye ⊢
    constructor <;> linarith [hxe.1, hxe.2, hye.1, hye.2, hl2.1, hl2.2]
  exact ⟨sized_of_near hr.wf hres (arctan_le_two _) (by norm_num) (by rw [base_eq]; norm_num),
    hres⟩

theorem arctangent_upper_spec {a b : math.naturals.Natural} {k : ℕ} {precision : Usize}
    (ha : LimbsWithin k a) (hb : LimbsWithin k b) (h0 : 0 < Natural.value b)
    (hk : k ≤ 3000) (hp : precision.val ≤ 4096) (hab : Natural.value a ≤ Natural.value b)
    (h2 : Natural.value b ≤ 2 * Natural.value a) :
    math.enclosures.arctangent_upper a b precision ⦃ r => LimbsWithin (precision.val + 1) r ∧
      |(Natural.value r : ℝ) - (base : ℝ) ^ precision.val *
        Real.arctan ((Natural.value a : ℝ) / Natural.value b)| ≤ 2 ^ 19 ⦄ :=
  @arctangent_upper_spec_monitored plain a b k precision ha hb h0 hk hp hab h2

theorem arctangent_unit_spec_monitored (watch : Monitor) {a b : math.naturals.Natural} {k : ℕ} {precision : Usize}
    (ha : LimbsWithin k a) (hb : LimbsWithin k b) (h0 : 0 < Natural.value b)
    (hk : k ≤ 3000) (hp : precision.val ≤ 4096) (hab : Natural.value a ≤ Natural.value b) :
    Watch.enclosures.arctangent_unit watch a b precision ⦃ r => LimbsWithin (precision.val + 1) r ∧
      |(Natural.value r : ℝ) - (base : ℝ) ^ precision.val *
        Real.arctan ((Natural.value a : ℝ) / Natural.value b)| ≤ 2 ^ 19 ⦄ := by
  unfold Watch.enclosures.arctangent_unit
  step with Watch.double_spec watch ha (by omega) as ⟨n, hn, hnv⟩
  step with at_most_spec hn.wf hb.wf as ⟨c, hc⟩
  split_ifs with h
  · have h2 := hc.mp h
    rw [hnv] at h2
    have hbr : (0 : ℝ) < Natural.value b := by exact_mod_cast h0
    have hh : (Natural.value a : ℝ) / Natural.value b ≤ 1 / 2 := by
      have : ((2 * Natural.value a : ℕ) : ℝ) ≤ Natural.value b := by exact_mod_cast h2
      push_cast at this
      rw [div_le_iff₀ hbr]
      linarith
    refine spec_mono (arctangent_shortened_spec_monitored watch ha hb h0 (by omega) hp hh) fun r hr => ?_
    have hres := hr.2.trans (by norm_num : (2 : ℝ) ^ 18 ≤ 2 ^ 19)
    exact ⟨sized_of_near hr.1 hres (arctan_le_two _) (by norm_num) (by rw [base_eq]; norm_num),
      hres⟩
  · refine arctangent_upper_spec_monitored watch ha hb h0 hk hp hab ?_
    have : ¬ Natural.value n ≤ Natural.value b := fun hle => h (hc.mpr hle)
    omega

theorem arctangent_unit_spec {a b : math.naturals.Natural} {k : ℕ} {precision : Usize}
    (ha : LimbsWithin k a) (hb : LimbsWithin k b) (h0 : 0 < Natural.value b)
    (hk : k ≤ 3000) (hp : precision.val ≤ 4096) (hab : Natural.value a ≤ Natural.value b) :
    math.enclosures.arctangent_unit a b precision ⦃ r => LimbsWithin (precision.val + 1) r ∧
      |(Natural.value r : ℝ) - (base : ℝ) ^ precision.val *
        Real.arctan ((Natural.value a : ℝ) / Natural.value b)| ≤ 2 ^ 19 ⦄ :=
  @arctangent_unit_spec_monitored plain a b k precision ha hb h0 hk hp hab

theorem arctangent_spec_monitored (watch : Monitor) {a b : math.naturals.Natural} {k : ℕ} {precision : Usize}
    (ha : LimbsWithin k a) (hb : LimbsWithin k b) (h0 : 0 < Natural.value b)
    (hk : k ≤ 3000) (hp : precision.val ≤ 4096) (hp0 : 0 < precision.val) :
    Watch.enclosures.arctangent watch a b precision ⦃ r => LimbsWithin (precision.val + 1) r ∧
      |(Natural.value r : ℝ) - (base : ℝ) ^ precision.val *
        Real.arctan ((Natural.value a : ℝ) / Natural.value b)| ≤ 2 ^ 22 ⦄ := by
  unfold Watch.enclosures.arctangent
  step with at_most_spec ha.wf hb.wf as ⟨c, hc⟩
  split_ifs with h
  · refine spec_mono (arctangent_unit_spec_monitored watch ha hb h0 hk hp (hc.mp h)) fun r hr => ?_
    exact ⟨hr.1, hr.2.trans (by norm_num)⟩
  · have hlt : Natural.value b < Natural.value a := Nat.lt_of_not_le fun hle => h (hc.mpr hle)
    have ha0 : 0 < Natural.value a := by omega
    step with half_pi_spec_monitored watch hp hp0 as ⟨n, hn, hne⟩
    step with arctangent_unit_spec_monitored watch hb ha ha0 hk hp hlt.le as ⟨m, hm, hme⟩
    step with Watch.difference_spec watch hn.wf hm.wf (hn.length.trans (by omega)) as ⟨r, hr, hrv⟩
    have hbr : (0 : ℝ) < Natural.value b := by exact_mod_cast h0
    have har : (0 : ℝ) < Natural.value a := by exact_mod_cast ha0
    have hinv := Real.arctan_inv_of_pos (x := (Natural.value a : ℝ) / Natural.value b)
      (by positivity)
    rw [inv_div] at hinv
    have hx : Real.arctan ((Natural.value a : ℝ) / Natural.value b) =
        Real.pi / 2 - Real.arctan ((Natural.value b : ℝ) / Natural.value a) := by linarith
    have hpos := base_pow_pos precision.val
    have hnn : 0 ≤ (base : ℝ) ^ precision.val *
        Real.arctan ((Natural.value a : ℝ) / Natural.value b) := by
      have : 0 ≤ Real.arctan ((Natural.value a : ℝ) / Natural.value b) :=
        Real.arctan_nonneg.mpr (by positivity)
      positivity
    have hnear : |((Natural.value n : ℕ) : ℝ) - (Natural.value m : ℕ) -
        (base : ℝ) ^ precision.val *
          Real.arctan ((Natural.value a : ℝ) / Natural.value b)| ≤ 2 ^ 21 + 2 ^ 19 := by
      rw [hx]
      rw [abs_le] at hne hme ⊢
      constructor <;> linarith [hne.1, hne.2, hme.1, hme.2]
    have hres := difference_near (g := 0) hnear (by linarith) le_rfl
    rw [← hrv] at hres
    have hres := hres.trans (by norm_num : (2 : ℝ) ^ 21 + 2 ^ 19 + 0 ≤ 2 ^ 22)
    exact ⟨sized_of_near hr hres (arctan_le_two _) (by norm_num) (by rw [base_eq]; norm_num),
      hres⟩

theorem arctangent_spec {a b : math.naturals.Natural} {k : ℕ} {precision : Usize}
    (ha : LimbsWithin k a) (hb : LimbsWithin k b) (h0 : 0 < Natural.value b)
    (hk : k ≤ 3000) (hp : precision.val ≤ 4096) (hp0 : 0 < precision.val) :
    math.enclosures.arctangent a b precision ⦃ r => LimbsWithin (precision.val + 1) r ∧
      |(Natural.value r : ℝ) - (base : ℝ) ^ precision.val *
        Real.arctan ((Natural.value a : ℝ) / Natural.value b)| ≤ 2 ^ 22 ⦄ :=
  @arctangent_spec_monitored plain a b k precision ha hb h0 hk hp hp0

/-! ### Arccosines -/

theorem sqrt_near {n : ℕ} {y : ℝ} (h : Under 1 n y) : |((Nat.sqrt n : ℕ) : ℝ) - √y| ≤ 1 := by
  have hy : 0 ≤ y := le_trans (Nat.cast_nonneg _) h.le
  have h1 : ((Nat.sqrt n * Nat.sqrt n : ℕ) : ℝ) ≤ n := by exact_mod_cast Nat.sqrt_le n
  have h2 : ((n + 1 : ℕ) : ℝ) ≤ (((Nat.sqrt n + 1) * (Nat.sqrt n + 1) : ℕ) : ℝ) := by
    exact_mod_cast Nat.lt_succ_sqrt n
  push_cast at h1 h2
  have h3 : (Nat.sqrt n : ℝ) ≤ √y := by
    apply Real.le_sqrt_of_sq_le
    rw [sq]
    exact h1.trans h.le
  have h4 : √y ≤ (Nat.sqrt n : ℝ) + 1 := by
    apply Real.sqrt_le_iff.mpr
    refine ⟨by positivity, ?_⟩
    rw [sq]
    linarith [h.near]
  rw [abs_le]
  constructor <;> linarith

theorem arccosine_spec_monitored (watch : Monitor) {a b : math.naturals.Natural} {k : ℕ} {precision : Usize}
    (ha : LimbsWithin k a) (hb : LimbsWithin k b) (h0 : 0 < Natural.value b)
    (hk : k ≤ 1024) (hp : precision.val ≤ 1000) (hab : Natural.value a ≤ Natural.value b) :
    Watch.enclosures.arccosine watch a b precision ⦃ r => LimbsWithin (precision.val + 1) r ∧
      |(Natural.value r : ℝ) - (base : ℝ) ^ precision.val *
        Real.arccos ((Natural.value a : ℝ) / Natural.value b)| ≤ 2 ^ 21 ⦄ := by
  have hu := usize_large
  unfold Watch.enclosures.arccosine
  step with Watch.difference_spec watch hb.wf ha.wf (hb.length.trans (by omega)) as ⟨n, hn, hnv⟩
  step with Watch.add_spec watch hb ha (by omega) as ⟨d, hd, hdv⟩
  step as ⟨i, hi⟩
  have hnl : LimbsWithin (k + 1) n := (hb.le hn (by rw [hnv]; omega)).mono (by omega)
  have hd0 : 0 < Natural.value d := by omega
  step with scaled_spec_monitored watch (precision := i) hnl hd.wf hd0 (by omega) as ⟨s, hs, hsv⟩
  step with square_root_spec_monitored watch (hs.mono (by omega : _ ≤ 4000)) as ⟨t, ht, htv⟩
  step as ⟨w, hw, hwv⟩
  have hpos := base_pow_pos precision.val
  have hbr : (0 : ℝ) < Natural.value b := by exact_mod_cast h0
  have har : (0 : ℝ) ≤ Natural.value a := Nat.cast_nonneg _
  have habr : (Natural.value a : ℝ) ≤ Natural.value b := by exact_mod_cast hab
  have hdr : (0 : ℝ) < Natural.value d := by exact_mod_cast hd0
  have hy : (Natural.value n : ℝ) / Natural.value d =
      (1 - (Natural.value a : ℝ) / Natural.value b) /
        (1 + (Natural.value a : ℝ) / Natural.value b) := by
    rw [hnv, hdv, Nat.cast_sub hab]
    push_cast
    field_simp
  set q := (Natural.value a : ℝ) / Natural.value b with hq
  have hq0 : 0 ≤ q := by positivity
  have hq1 : q ≤ 1 := by rw [hq, div_le_one hbr]; exact habr
  have hund := scaled_under (Natural.value n) (Natural.value d) i.val hd0
  rw [← hsv, hy] at hund
  have hnear := sqrt_near hund
  have hsqrt : √((base : ℝ) ^ i.val * ((1 - q) / (1 + q))) =
      (base : ℝ) ^ precision.val * √((1 - q) / (1 + q)) := by
    rw [hi, mul_comm 2, pow_mul, Real.sqrt_mul (by positivity), Real.sqrt_sq hpos.le]
  rw [hsqrt, ← htv] at hnear
  have hy1 : √((1 - q) / (1 + q)) ≤ 1 := by
    rw [Real.sqrt_le_iff, one_pow, div_le_one (by linarith)]
    constructor <;> linarith
  have htw : Natural.value t ≤ Natural.value w := by
    have hsle : Natural.value s ≤ base ^ precision.val * base ^ precision.val := by
      have h1 : (Natural.value s : ℝ) ≤ (base : ℝ) ^ i.val := by
        refine hund.le.trans ?_
        have : (1 - q) / (1 + q) ≤ 1 := by rw [div_le_one (by linarith)]; linarith
        have := base_pow_pos i.val
        nlinarith
      have h2 : Natural.value s ≤ base ^ i.val := by exact_mod_cast h1
      rwa [← pow_add, ← two_mul, ← hi]
    rw [htv, hwv]
    calc Nat.sqrt (Natural.value s) ≤ Nat.sqrt (base ^ precision.val * base ^ precision.val) :=
          Nat.sqrt_le_sqrt hsle
      _ = _ := Nat.sqrt_eq _
  have hwl := LimbsWithin.unit hw hwv
  have hw0 : 0 < Natural.value w := by rw [hwv]; exact pow_base_pos _
  step with arctangent_unit_spec_monitored watch (precision := precision) (hwl.le ht htw) hwl hw0 (by omega) (by omega) htw
    as ⟨v, hv, hve⟩
  step with Watch.double_spec watch hv (by omega) as ⟨r, hr, hrv⟩
  have hwr : (Natural.value w : ℝ) = (base : ℝ) ^ precision.val := by rw [hwv]; push_cast; rfl
  rw [hwr] at hve
  have hl := abs_arctan_sub_le ((Natural.value t : ℝ) / (base : ℝ) ^ precision.val)
    (√((1 - q) / (1 + q)))
  have hl2 := mul_le_mul_of_nonneg_left hl hpos.le
  rw [← abs_of_pos hpos, ← abs_mul, ← abs_mul, abs_of_pos hpos, mul_sub, mul_sub,
    mul_div_cancel₀ _ hpos.ne'] at hl2
  have hl3 := hl2.trans hnear
  have hres : |(Natural.value r : ℝ) - (base : ℝ) ^ precision.val * Real.arccos q| ≤ 2 ^ 21 := by
    rw [arccos_eq hq0 hq1, hrv]
    push_cast
    rw [abs_le] at hve hl3 ⊢
    constructor <;> linarith [hve.1, hve.2, hl3.1, hl3.2]
  refine ⟨sized_of_near hr.wf hres (c := 4) ?_ (by norm_num) (by rw [base_eq]; norm_num), hres⟩
  linarith [Real.arccos_le_pi q, Real.pi_le_four]

theorem arccosine_spec {a b : math.naturals.Natural} {k : ℕ} {precision : Usize}
    (ha : LimbsWithin k a) (hb : LimbsWithin k b) (h0 : 0 < Natural.value b)
    (hk : k ≤ 1024) (hp : precision.val ≤ 1000) (hab : Natural.value a ≤ Natural.value b) :
    math.enclosures.arccosine a b precision ⦃ r => LimbsWithin (precision.val + 1) r ∧
      |(Natural.value r : ℝ) - (base : ℝ) ^ precision.val *
        Real.arccos ((Natural.value a : ℝ) / Natural.value b)| ≤ 2 ^ 21 ⦄ :=
  @arccosine_spec_monitored plain a b k precision ha hb h0 hk hp hab

end Lemma.Proofs.Approximate
