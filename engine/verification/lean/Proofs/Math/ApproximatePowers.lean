module
public import Proofs.Math.ApproximateSeries

/-! The series of odd powers of `engine/src/core/math/enclosures.rs`: arctangents and logarithms. -/

@[expose] public section

open Aeneas Aeneas.Std Result ControlFlow WP

namespace Lemma.Proofs.Approximate

/-- What the sums of odd powers are after a number of rounds. -/
structure PowersInv (k : ℕ) (z : ℝ) (j : ℕ) (s : math.enclosures.Powers) : Prop where
  even : Natural.Wf s.even
  odd : Natural.Wf s.odd
  power : Natural.Wf s.power
  even_under : Under (3 * j) (Natural.value s.even) ((base : ℝ) ^ k * oddSum z 1 j)
  odd_under : Under (3 * j) (Natural.value s.odd) ((base : ℝ) ^ k * oddSum z 3 j)
  power_under : Under 2 (Natural.value s.power) ((base : ℝ) ^ k * z ^ (4 * j + 1))
  order : Natural.value s.odd ≤ Natural.value s.even
  exponent : s.exponent.val = 4 * j + 1

/-- A power that is not zero has a small exponent. -/
theorem exponent_le {k n t : ℕ} {z e : ℝ} (h0 : 0 ≤ z) (h1 : z ≤ 1 / 2)
    (h : Under e t ((base : ℝ) ^ k * z ^ n)) (ht : 0 < t) : n ≤ 32 * k := by
  have h1' : (1 : ℝ) ≤ t := by exact_mod_cast ht
  have h3 : z ^ n ≤ (1 / 2) ^ n := pow_le_pow_left₀ h0 h1 n
  have hp := base_pow_pos k
  have hb : (base : ℝ) ^ k = (2 : ℝ) ^ (32 * k) := by
    have : ((base ^ k : ℕ) : ℝ) = ((2 ^ (32 * k) : ℕ) : ℝ) := by rw [base_pow]
    push_cast at this
    exact this
  have h4 : (1 : ℝ) ≤ (2 : ℝ) ^ (32 * k) * (1 / 2) ^ n := by
    rw [← hb]
    exact (h1'.trans h.le).trans (mul_le_mul_of_nonneg_left h3 hp.le)
  by_contra hn
  have h5 : (2 : ℝ) ^ (32 * k) < (2 : ℝ) ^ n := pow_lt_pow_right₀ (by norm_num) (by omega)
  rw [one_div, inv_pow, ← div_eq_mul_inv, le_div_iff₀ (by positivity)] at h4
  linarith

theorem odd_power_le {z : ℝ} (h0 : 0 ≤ z) (h1 : z ≤ 1 / 2) (n : ℕ) : z ^ n ≤ 1 :=
  pow_le_one₀ h0 (by linarith)

theorem oddSum_le {z : ℝ} (h0 : 0 ≤ z) (h1 : z ≤ 1 / 2) {r : ℕ} (hr : 0 < r) (j : ℕ) :
    oddSum z r j ≤ j := by
  induction j with
  | zero => simp [oddSum_zero]
  | succ j ih =>
    rw [oddSum_succ]
    have h2 : z ^ (4 * j + r) / (4 * j + r : ℕ) ≤ 1 := by
      have hn : (1 : ℝ) ≤ ((4 * j + r : ℕ) : ℝ) := by exact_mod_cast (by omega : 1 ≤ 4 * j + r)
      rw [div_le_one (by linarith)]
      exact (odd_power_le h0 h1 _).trans hn
    have e : ((j + 1 : ℕ) : ℝ) = j + 1 := by push_cast; rfl
    linarith

theorem next_power_spec_monitored (watch : Monitor) {a : math.naturals.Natural} {y : math.enclosures.Fraction} {k l n : ℕ} {z : ℝ}
    (ha : Natural.Wf a) (hy : Fraction.Ok l y) (h : k + l ≤ 50000) (h0 : 0 ≤ z) (h1 : z ≤ 1 / 2)
    (hz : Fraction.value y = z ^ 2)
    (hu : Under 2 (Natural.value a) ((base : ℝ) ^ k * z ^ n)) :
    Watch.enclosures.times watch a y ⦃ r => Natural.Wf r ∧
      Under 2 (Natural.value r) ((base : ℝ) ^ k * z ^ (n + 2)) ∧
      (Natural.value r : ℝ) ≤ Natural.value a / 4 ⦄ := by
  have hs : LimbsWithin (k + 1) a := sized_of_le ha
    (hu.le.trans (mul_le_mul_of_nonneg_left (odd_power_le h0 h1 n) (base_pow_pos k).le))
    (by rw [base_eq]; norm_num)
  have hq : z ^ 2 ≤ 1 / 4 := by nlinarith
  step with times_spec_monitored watch hs hy (by omega) as ⟨r, hr, hrv⟩
  have ht := hu.times (Natural.value y.above) hy.pos
  rw [← hrv] at ht
  have hself := (Under.mk (e := 0) (t := Natural.value a) (x := Natural.value a) (le_refl _)
    (by simp)).times (Natural.value y.above) hy.pos
  rw [← hrv] at hself
  change Under (2 * Fraction.value y + 1) _ (_ * Fraction.value y) at ht
  have hle : (Natural.value r : ℝ) ≤ Natural.value a * Fraction.value y := hself.le
  rw [hz] at ht hle
  refine ⟨hr.wf, ?_, ?_⟩
  · rw [pow_add, ← mul_assoc]
    exact ht.mono (by linarith)
  · have := (Natural.value a).cast_nonneg (α := ℝ)
    nlinarith

theorem next_power_spec {a : math.naturals.Natural} {y : math.enclosures.Fraction} {k l n : ℕ} {z : ℝ}
    (ha : Natural.Wf a) (hy : Fraction.Ok l y) (h : k + l ≤ 50000) (h0 : 0 ≤ z) (h1 : z ≤ 1 / 2)
    (hz : Fraction.value y = z ^ 2)
    (hu : Under 2 (Natural.value a) ((base : ℝ) ^ k * z ^ n)) :
    math.enclosures.times a y ⦃ r => Natural.Wf r ∧
      Under 2 (Natural.value r) ((base : ℝ) ^ k * z ^ (n + 2)) ∧
      (Natural.value r : ℝ) ≤ Natural.value a / 4 ⦄ :=
  @next_power_spec_monitored plain a y k l n z ha hy h h0 h1 hz hu

theorem powers_round_spec_monitored (watch : Monitor) {s : math.enclosures.Powers} {y : math.enclosures.Fraction} {k l j : ℕ} {z : ℝ}
    (hy : Fraction.Ok l y) (hk : k ≤ 4096) (hl : l ≤ 16384) (h0 : 0 ≤ z) (h1 : z ≤ 1 / 2)
    (hz : Fraction.value y = z ^ 2) (h : PowersInv k z j s) (hpos : 0 < Natural.value s.power) :
    Watch.enclosures.powers_round watch s y ⦃ r => PowersInv k z (j + 1) r ∧
      Natural.value r.power < Natural.value s.power ⦄ := by
  have hu := usize_large
  have hj : 4 * j + 1 ≤ 131072 := by
    have := exponent_le h0 h1 h.power_under hpos
    omega
  have he := h.exponent
  have hjr : (j : ℝ) ≤ 40000 := by
    have : j ≤ 40000 := by omega
    exact_mod_cast this
  have hsum : ∀ {a : math.naturals.Natural} {r : ℕ}, 0 < r → Natural.Wf a →
      Under (3 * j) (Natural.value a) ((base : ℝ) ^ k * oddSum z r j) →
      a.limbs.val.length < 65536 := by
    intro a r hr ha hua
    have := (sized_of_le ha (hua.le.trans (mul_le_mul_of_nonneg_left
      (oddSum_le h0 h1 hr j) (base_pow_pos k).le)) (by rw [base_eq]; norm_num; linarith)).length
    omega
  have hpow : ∀ {a : math.naturals.Natural} {n : ℕ}, Natural.Wf a →
      Under 2 (Natural.value a) ((base : ℝ) ^ k * z ^ n) → LimbsWithin (k + 1) a := by
    intro a n ha hua
    exact sized_of_le ha (hua.le.trans (mul_le_mul_of_nonneg_left
      (odd_power_le h0 h1 n) (base_pow_pos k).le)) (by rw [base_eq]; norm_num)
  unfold Watch.enclosures.powers_round
  step with next_power_spec_monitored watch h.power hy (by omega) h0 h1 hz h.power_under as ⟨p1, hp1, hu1, hv1⟩
  step with over_spec_monitored watch (hpow h.power h.power_under) (n := s.exponent) (by omega) (by omega)
    as ⟨q0, hq0, hqv0⟩
  step with Watch.sum_spec watch s.even q0 (hsum (by omega) h.even h.even_under)
    (by have := hq0.length; omega) as ⟨a0, ha0, hva0⟩
  step as ⟨i, hi⟩
  step with over_spec_monitored watch (hpow hp1 hu1) (n := i) (by omega) (by omega) as ⟨q1, hq1, hqv1⟩
  step with Watch.sum_spec watch s.odd q1 (hsum (by omega) h.odd h.odd_under)
    (by have := hq1.length; omega) as ⟨a1, ha1, hva1⟩
  step with next_power_spec_monitored watch hp1 hy (by omega) h0 h1 hz hu1 as ⟨p2, hp2, hu2, hv2⟩
  step as ⟨i', hi'⟩
  have hp : (0 : ℝ) < Natural.value s.power := by exact_mod_cast hpos
  have hj0 : (0 : ℝ) ≤ j := j.cast_nonneg
  have e3 : (3 : ℝ) * j + 3 = 3 * ((j + 1 : ℕ) : ℝ) := by push_cast; ring
  have b1 : Natural.value p1 ≤ Natural.value s.power := by
    have : (Natural.value p1 : ℝ) ≤ Natural.value s.power := by linarith
    exact_mod_cast this
  have u0 : Under 3 (Natural.value q0) ((base : ℝ) ^ k * (z ^ (4 * j + 1) / (4 * j + 1 : ℕ))) := by
    rw [hqv0, he, ← mul_div_assoc]
    refine (h.power_under.over (Nat.succ_pos (4 * j))).mono ?_
    rw [← le_sub_iff_add_le, div_le_iff₀ (by positivity)]
    push_cast
    linarith
  have u1 : Under 3 (Natural.value q1) ((base : ℝ) ^ k * (z ^ (4 * j + 3) / (4 * j + 3 : ℕ))) := by
    rw [hqv1, hi, he, ← mul_div_assoc]
    refine (hu1.over (Nat.succ_pos (4 * j + 2))).mono ?_
    rw [← le_sub_iff_add_le, div_le_iff₀ (by positivity)]
    push_cast
    linarith
  refine ⟨⟨ha0, ha1, hp2, ?_, ?_, hu2, ?_, ?_⟩, ?_⟩
  · rw [hva0, oddSum_succ, mul_add, ← e3]
    exact h.even_under.add u0
  · rw [hva1, oddSum_succ, mul_add, ← e3]
    exact h.odd_under.add u1
  · simp only
    rw [hva0, hva1]
    refine Nat.add_le_add h.order ?_
    rw [hqv0, hqv1]
    exact Nat.div_le_div b1 (by omega) (by omega)
  · simp only; omega
  · have : (Natural.value p2 : ℝ) < Natural.value s.power := by linarith
    exact_mod_cast this

theorem powers_round_spec {s : math.enclosures.Powers} {y : math.enclosures.Fraction} {k l j : ℕ} {z : ℝ}
    (hy : Fraction.Ok l y) (hk : k ≤ 4096) (hl : l ≤ 16384) (h0 : 0 ≤ z) (h1 : z ≤ 1 / 2)
    (hz : Fraction.value y = z ^ 2) (h : PowersInv k z j s) (hpos : 0 < Natural.value s.power) :
    math.enclosures.powers_round s y ⦃ r => PowersInv k z (j + 1) r ∧
      Natural.value r.power < Natural.value s.power ⦄ :=
  @powers_round_spec_monitored plain s y k l j z hy hk hl h0 h1 hz h hpos

/-- The sums of odd powers, when the next power is below a unit. -/
structure PowersDone (k : ℕ) (z : ℝ) (s : math.enclosures.Powers) : Prop where
  even : Natural.Wf s.even
  odd : Natural.Wf s.odd
  order : Natural.value s.odd ≤ Natural.value s.even
  sums : ∃ j : ℕ, j ≤ 8 * k + 1 ∧
    Under (3 * j) (Natural.value s.even) ((base : ℝ) ^ k * oddSum z 1 j) ∧
    Under (3 * j) (Natural.value s.odd) ((base : ℝ) ^ k * oddSum z 3 j) ∧
    (base : ℝ) ^ k * z ^ (4 * j + 1) ≤ 2

theorem powers_spec_monitored (watch : Monitor) {x : math.enclosures.Fraction} {l : ℕ} {precision : Usize}
    (hx : Fraction.Ok l x) (hk : precision.val ≤ 4096) (hl : l ≤ 8192)
    (h1 : Fraction.value x ≤ 1 / 2) :
    Watch.enclosures.powers watch x precision ⦃ r => PowersDone precision.val (Fraction.value x) r ⦄ := by
  have h0 := Fraction.nonneg x
  unfold Watch.enclosures.powers
  step with Watch.multiply_spec watch hx.above hx.above (by omega) as ⟨n, hn, hnv⟩
  step with Watch.multiply_spec watch hx.below hx.below (by omega) as ⟨d, hd, hdv⟩
  have hy : Fraction.Ok (l + l) ⟨n, d⟩ :=
    ⟨hn, hd, by simp only [hdv]; exact Nat.mul_pos hx.pos hx.pos⟩
  have hyv : Fraction.value ⟨n, d⟩ = Fraction.value x ^ 2 := by
    simp only [Fraction.value, hnv, hdv]
    push_cast
    rw [div_pow]
    ring
  step as ⟨z, hz, hzv⟩
  step as ⟨u, hu, huv⟩
  step with times_spec_monitored watch (LimbsWithin.unit hu huv) hx (by omega) as ⟨p, hp, hpv⟩
  have hpu : Under 1 (Natural.value p) ((base : ℝ) ^ precision.val * Fraction.value x) := by
    have := (Under.mk (e := 0) (t := base ^ precision.val) (x := (base ^ precision.val : ℕ))
      (le_refl _) (by simp)).times (Natural.value x.above) hx.pos
    rw [← huv, ← hpv, huv] at this
    push_cast at this
    simpa [Fraction.value] using this
  have hloop : Watch.enclosures.powers_loop watch n d ⟨z, z, p, 1#u32⟩ ⦃ p => ∃ j,
      PowersInv precision.val (Fraction.value x) j ⟨p.1, p.2.1, p.2.2.1, p.2.2.2⟩ ∧
        j ≤ 8 * precision.val + 1 ∧ Natural.value p.2.2.1 = 0 ⦄ := by
    unfold Watch.enclosures.powers_loop
    apply loop.spec_decr_nat
      (measure := fun (s : math.enclosures.Powers) => Natural.value s.power)
      (inv := fun s => ∃ j, j ≤ 8 * precision.val + 1 ∧
        PowersInv precision.val (Fraction.value x) j s)
    · rintro s ⟨j, hj, hs⟩
      unfold Watch.enclosures.powers_loop.body
      step with is_zero_spec hs.power as ⟨b, hb⟩
      split_ifs with hc
      · simp only [spec_ok]
        exact ⟨j, hs, hj, hb.mp hc⟩
      · have hpos : 0 < Natural.value s.power := Nat.pos_of_ne_zero fun h => hc (hb.mpr h)
        have hpl := exponent_le h0 h1 hs.power_under hpos
        step with powers_round_spec_monitored watch hy hk (by omega) h0 h1 hyv hs hpos as ⟨r, hr, hlt⟩
        exact ⟨⟨j + 1, by omega, hr⟩, hlt⟩
    · refine ⟨0, by omega, ⟨hz, hz, hp.wf, ?_, ?_, ?_, ?_, ?_⟩⟩
      · simp [hzv, oddSum_zero, under_zero]
      · simp [hzv, oddSum_zero, under_zero]
      · simpa using hpu.mono one_le_two
      · simp
      · simp
  step with hloop as ⟨p0, p1, p2, p3, j, h, hj, ht⟩
  refine ⟨h.even, h.odd, h.order, j, hj, h.even_under, h.odd_under, ?_⟩
  have := h.power_under.near
  simp only [ht, Nat.cast_zero, zero_add] at this
  exact this

theorem powers_spec {x : math.enclosures.Fraction} {l : ℕ} {precision : Usize}
    (hx : Fraction.Ok l x) (hk : precision.val ≤ 4096) (hl : l ≤ 8192)
    (h1 : Fraction.value x ≤ 1 / 2) :
    math.enclosures.powers x precision ⦃ r => PowersDone precision.val (Fraction.value x) r ⦄ :=
  @powers_spec_monitored plain x l precision hx hk hl h1

/-! ### Arctangents and inverse hyperbolic tangents -/

theorem abs_add_three {a b c d e f : ℝ} (h1 : |a - b| ≤ d) (h2 : |b - c| ≤ e) (h : d + e ≤ f) :
    |a - c| ≤ f := (abs_sub_le a b c).trans (by linarith)

theorem arctangent_series_spec_monitored (watch : Monitor) {x : math.enclosures.Fraction} {l : ℕ} {precision : Usize}
    (hx : Fraction.Ok l x) (hk : precision.val ≤ 4096) (hl : l ≤ 8192)
    (h1 : Fraction.value x ≤ 1 / 2) :
    Watch.enclosures.arctangent_series watch x precision ⦃ r => Natural.Wf r ∧
      |(Natural.value r : ℝ) - (base : ℝ) ^ precision.val * Real.arctan (Fraction.value x)| ≤
        2 ^ 17 ⦄ := by
  have h0 := Fraction.nonneg x
  unfold Watch.enclosures.arctangent_series
  step with powers_spec_monitored watch hx hk hl h1 as ⟨s, hs⟩
  obtain ⟨j, hj, hu1, hu3, ht⟩ := hs.sums
  have even := sized_of_le hs.even
    (hu1.le.trans (mul_le_mul_of_nonneg_left (oddSum_le h0 h1 (by omega) j)
      (base_pow_pos precision.val).le))
    (by have : j ≤ 32769 := by omega
        exact_mod_cast (show j < base by rw [base_eq]; omega))
  step with Watch.difference_spec watch hs.even hs.odd (even.length.trans (by omega)) as ⟨r, hr, hrv⟩
  refine ⟨hr, ?_⟩
  have hb := base_pow_pos precision.val
  have hcast : (Natural.value r : ℝ) = Natural.value s.even - Natural.value s.odd := by
    rw [hrv, Nat.cast_sub hs.order]
  have hjr : (j : ℝ) ≤ 32769 := by
    have : j ≤ 32769 := by omega
    exact_mod_cast this
  set S := (base : ℝ) ^ precision.val
  have htail := mul_le_mul_of_nonneg_left (arctan_tail h0 h1 j) hb.le
  rw [← abs_of_pos hb, ← abs_mul, abs_of_pos hb, abs_le] at htail
  rw [abs_le, hcast]
  constructor <;> linarith [hu1.le, hu1.near, hu3.le, hu3.near, htail.1, htail.2]

theorem arctangent_series_spec {x : math.enclosures.Fraction} {l : ℕ} {precision : Usize}
    (hx : Fraction.Ok l x) (hk : precision.val ≤ 4096) (hl : l ≤ 8192)
    (h1 : Fraction.value x ≤ 1 / 2) :
    math.enclosures.arctangent_series x precision ⦃ r => Natural.Wf r ∧
      |(Natural.value r : ℝ) - (base : ℝ) ^ precision.val * Real.arctan (Fraction.value x)| ≤
        2 ^ 17 ⦄ :=
  @arctangent_series_spec_monitored plain x l precision hx hk hl h1

theorem area_tangent_series_spec_monitored (watch : Monitor) {x : math.enclosures.Fraction} {l : ℕ} {precision : Usize}
    (hx : Fraction.Ok l x) (hk : precision.val ≤ 4096) (hl : l ≤ 8192)
    (h1 : Fraction.value x ≤ 1 / 2) :
    Watch.enclosures.area_tangent_series watch x precision ⦃ r => LimbsWithin (precision.val + 1) r ∧
      |(Natural.value r : ℝ) - (base : ℝ) ^ precision.val * areaTan (Fraction.value x)| ≤
        2 ^ 18 ⦄ := by
  have h0 := Fraction.nonneg x
  have hu := usize_large
  unfold Watch.enclosures.area_tangent_series
  step with powers_spec_monitored watch hx hk hl h1 as ⟨s, hs⟩
  obtain ⟨j, hj, hu1, hu3, ht⟩ := hs.sums
  have hb := base_pow_pos precision.val
  have hjr : (j : ℝ) ≤ 32769 := by
    have : j ≤ 32769 := by omega
    exact_mod_cast this
  have hl1 : (Natural.value s.even : ℝ) ≤ (base : ℝ) ^ precision.val * 32769 :=
    hu1.le.trans (mul_le_mul_of_nonneg_left ((oddSum_le h0 h1 (by omega) j).trans hjr) hb.le)
  have hl3 : (Natural.value s.odd : ℝ) ≤ (base : ℝ) ^ precision.val * 32769 :=
    hu3.le.trans (mul_le_mul_of_nonneg_left ((oddSum_le h0 h1 (by omega) j).trans hjr) hb.le)
  have hs1 := (sized_of_le hs.even hl1 (by rw [base_eq]; norm_num)).length
  have hs3 := (sized_of_le hs.odd hl3 (by rw [base_eq]; norm_num)).length
  step with Watch.sum_spec watch s.even s.odd (by omega) (by omega) as ⟨r, hr, hrv⟩
  have hcast : (Natural.value r : ℝ) = Natural.value s.even + Natural.value s.odd := by
    rw [hrv]; push_cast; rfl
  refine ⟨sized_of_le hr (c := 65538) (by rw [hcast]; linarith) (by rw [base_eq]; norm_num), ?_⟩
  set S := (base : ℝ) ^ precision.val
  have htail := mul_le_mul_of_nonneg_left (areaTan_tail h0 h1 j) hb.le
  rw [← abs_of_pos hb, ← abs_mul, abs_of_pos hb, abs_le] at htail
  rw [abs_le, hcast]
  constructor <;> linarith [hu1.le, hu1.near, hu3.le, hu3.near, htail.1, htail.2]

theorem area_tangent_series_spec {x : math.enclosures.Fraction} {l : ℕ} {precision : Usize}
    (hx : Fraction.Ok l x) (hk : precision.val ≤ 4096) (hl : l ≤ 8192)
    (h1 : Fraction.value x ≤ 1 / 2) :
    math.enclosures.area_tangent_series x precision ⦃ r => LimbsWithin (precision.val + 1) r ∧
      |(Natural.value r : ℝ) - (base : ℝ) ^ precision.val * areaTan (Fraction.value x)| ≤
        2 ^ 18 ⦄ :=
  @area_tangent_series_spec_monitored plain x l precision hx hk hl h1

end Lemma.Proofs.Approximate
