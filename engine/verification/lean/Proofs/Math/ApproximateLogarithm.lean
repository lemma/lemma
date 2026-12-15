module
public import Proofs.Math.ApproximateAngles

/-! Logarithms (`engine/src/core/math/enclosures.rs`). -/

@[expose] public section

open Aeneas Aeneas.Std Result ControlFlow WP

namespace Lemma.Proofs.Approximate

/-- The greatest power of two times a number that is at most another. -/
structure MantissaOk (a b : ℕ) (m : math.enclosures.Mantissa) : Prop where
  divisor : LimbsWithin 1024 m.divisor
  exponent : m.exponent.val ≤ 32768
  value : Natural.value m.divisor = b * 2 ^ m.exponent.val
  le : Natural.value m.divisor ≤ a
  lt : a < 2 * Natural.value m.divisor

theorem mantissa_of_spec_monitored (watch : Monitor) {b : math.naturals.Natural} {e : Usize} (hb : LimbsWithin 1024 b)
    (he : e.val ≤ 32768) :
    Watch.enclosures.mantissa_of watch b e ⦃ m => Natural.Wf m.divisor ∧ m.exponent = e ∧
      Natural.value m.divisor = Natural.value b * 2 ^ e.val ⦄ := by
  unfold Watch.enclosures.mantissa_of
  step with power_of_two_spec_monitored watch e (by omega) as ⟨t, ht, htv⟩
  have htl : LimbsWithin 1025 t := LimbsWithin.of_lt ht (by rw [htv]; exact two_pow_lt (by omega))
  step with Watch.multiply_spec watch hb htl (by omega) as ⟨m, hm, hmv⟩
  exact ⟨hm.wf, by simp only [hmv, htv]⟩

theorem mantissa_of_spec {b : math.naturals.Natural} {e : Usize} (hb : LimbsWithin 1024 b)
    (he : e.val ≤ 32768) :
    math.enclosures.mantissa_of b e ⦃ m => Natural.Wf m.divisor ∧ m.exponent = e ∧
      Natural.value m.divisor = Natural.value b * 2 ^ e.val ⦄ :=
  @mantissa_of_spec_monitored plain b e hb he

theorem mantissa_spec_monitored (watch : Monitor) {a b : math.naturals.Natural} (ha : LimbsWithin 1024 a)
    (hb : LimbsWithin 1024 b) (h0 : 0 < Natural.value b)
    (h : Natural.value b ≤ Natural.value a) :
    Watch.enclosures.mantissa watch a b ⦃ m => MantissaOk (Natural.value a) (Natural.value b) m ⦄ := by
  unfold Watch.enclosures.mantissa
  have hu : 4294967295 ≤ Usize.max := by scalar_tac
  have hal := ha.length
  have hbl := hb.length
  step with bit_length_spec ha.wf (by omega) as ⟨n, hn⟩
  step with bit_length_spec hb.wf (by omega) as ⟨k, hk⟩
  have hnk : k.val ≤ n.val := by rw [hn, hk]; exact Nat.size_le_size h
  have hn32 : n.val ≤ 32768 := by
    rw [hn, Nat.size_le]
    refine lt_of_lt_of_le ha.lt ?_
    rw [base_pow]
  have hk0 : 0 < k.val := by rw [hk]; exact Nat.size_pos.mpr h0
  have hakb : Natural.value a < 2 ^ n.val := by rw [hn]; exact Nat.lt_size_self _
  have hbk : Natural.value b < 2 ^ k.val := by rw [hk]; exact Nat.lt_size_self _
  have hag : 2 ^ (n.val - 1) ≤ Natural.value a := by
    rw [← Nat.lt_size]; omega
  have hbg : 2 ^ (k.val - 1) ≤ Natural.value b := by
    rw [← Nat.lt_size]; omega
  step as ⟨e, he⟩
  have he' : n.val = k.val + e.val := by omega
  step with mantissa_of_spec_monitored watch (e := e) hb (by omega) as ⟨m, hm, hme, hmv⟩
  step with at_most_spec hm ha.wf as ⟨c, hc⟩
  split_ifs with hle
  · simp only [spec_ok]
    have hle := hc.mp hle
    refine ⟨ha.le hm hle, by rw [hme]; omega, by rw [hme, hmv], hle, ?_⟩
    rw [hmv]
    calc Natural.value a < 2 ^ n.val := hakb
      _ = 2 * (2 ^ (k.val - 1) * 2 ^ e.val) := by
        rw [← Nat.pow_add, ← Nat.pow_succ']
        congr 1
        omega
      _ ≤ _ := by gcongr
  · have hgt : ¬ Natural.value m.divisor ≤ Natural.value a := fun hx => hle (hc.mpr hx)
    have he0 : 0 < e.val := by
      by_contra hz
      have hz : e.val = 0 := by omega
      rw [hmv, hz] at hgt
      simp at hgt
      omega
    step as ⟨e1, he1⟩
    refine spec_mono (mantissa_of_spec_monitored watch (e := e1) hb (by omega)) fun m' ⟨hm', hme', hmv'⟩ => ?_
    have hle' : Natural.value m'.divisor ≤ Natural.value a := by
      rw [hmv']
      calc Natural.value b * 2 ^ e1.val ≤ 2 ^ k.val * 2 ^ e1.val := by gcongr
        _ = 2 ^ (n.val - 1) := by rw [← Nat.pow_add]; congr 1; omega
        _ ≤ _ := hag
    refine ⟨ha.le hm' hle', by rw [hme']; omega, by rw [hme', hmv'], hle', ?_⟩
    rw [hmv']
    have e2 : 2 * (Natural.value b * 2 ^ e1.val) = Natural.value b * 2 ^ e.val := by
      rw [show e.val = e1.val + 1 by omega, Nat.pow_succ]; ring
    rw [e2, ← hmv]
    omega

theorem mantissa_spec {a b : math.naturals.Natural} (ha : LimbsWithin 1024 a)
    (hb : LimbsWithin 1024 b) (h0 : 0 < Natural.value b)
    (h : Natural.value b ≤ Natural.value a) :
    math.enclosures.mantissa a b ⦃ m => MantissaOk (Natural.value a) (Natural.value b) m ⦄ :=
  @mantissa_spec_monitored plain a b ha hb h0 h

theorem areaTan_le_one {z : ℝ} (h0 : 0 ≤ z) (h1 : z ≤ 1 / 2) : areaTan z ≤ 1 := by
  have h := (areaTan_sub_le (x := z) (y := 0) le_rfl h0 h1).2
  simp only [areaTan, add_zero, sub_zero, Real.log_one, sub_self, zero_div] at h ⊢
  linarith

theorem half_log_of_power_spec_monitored (watch : Monitor) {e precision : Usize} (he : e.val ≤ 32768)
    (hp : precision.val ≤ 4096) :
    Watch.enclosures.half_log_of_power watch e precision ⦃ r => LimbsWithin (precision.val + 2) r ∧
      |(Natural.value r : ℝ) - (base : ℝ) ^ precision.val * (e.val * areaTan (1 / 3))| ≤
        2 ^ 33 ⦄ := by
  unfold Watch.enclosures.half_log_of_power
  split_ifs with h
  · have hz : e.val = 0 := by scalar_tac
    step as ⟨z, hzw, hzv⟩
    refine ⟨LimbsWithin.of_lt hzw (by rw [hzv]; exact pow_base_pos _), ?_⟩
    rw [hzv, hz]
    simp
  · step with inverse_spec_monitored watch 3#u32 (by decide) as ⟨f, hf, hfv⟩
    have hfv : Fraction.value f = 1 / 3 := by rw [hfv]; norm_num
    step with area_tangent_series_spec_monitored watch hf hp (by omega) (by rw [hfv]; norm_num) as ⟨n, hn, hne⟩
    rw [hfv] at hne
    step as ⟨i, hi⟩
    have hie : i.val = e.val := by
      rw [hi, UScalar.cast_val_eq]
      exact Nat.mod_eq_of_lt (by scalar_tac)
    step as ⟨s, hs, hsv⟩
    step with Watch.multiply_spec watch hn (LimbsWithin.small hs (by rw [hsv]; exact limb_lt i)) (by omega)
      as ⟨r, hr, hrv⟩
    refine ⟨hr, ?_⟩
    rw [hrv, hsv, hie]
    have her : (e.val : ℝ) ≤ 32768 := by exact_mod_cast he
    have he0 : (0 : ℝ) ≤ e.val := Nat.cast_nonneg _
    push_cast
    have e1 : (Natural.value n : ℝ) * e.val -
        (base : ℝ) ^ precision.val * (e.val * areaTan (1 / 3)) =
        e.val * (Natural.value n - (base : ℝ) ^ precision.val * areaTan (1 / 3)) := by ring
    rw [e1, abs_mul, abs_of_nonneg he0]
    calc (e.val : ℝ) * _ ≤ 32768 * 2 ^ 18 := by gcongr
      _ = 2 ^ 33 := by norm_num

theorem half_log_of_power_spec {e precision : Usize} (he : e.val ≤ 32768)
    (hp : precision.val ≤ 4096) :
    math.enclosures.half_log_of_power e precision ⦃ r => LimbsWithin (precision.val + 2) r ∧
      |(Natural.value r : ℝ) - (base : ℝ) ^ precision.val * (e.val * areaTan (1 / 3))| ≤
        2 ^ 33 ⦄ :=
  @half_log_of_power_spec_monitored plain e precision he hp

theorem logarithm_spec_monitored (watch : Monitor) {a b : math.naturals.Natural} {precision : Usize}
    (ha : LimbsWithin 1024 a) (hb : LimbsWithin 1024 b) (h0 : 0 < Natural.value b)
    (hp : precision.val ≤ 4096) (h : Natural.value b ≤ Natural.value a) :
    Watch.enclosures.logarithm watch a b precision ⦃ r => LimbsWithin (precision.val + 4) r ∧
      |(Natural.value r : ℝ) - (base : ℝ) ^ precision.val *
        Real.log ((Natural.value a : ℝ) / Natural.value b)| ≤ 2 ^ 35 ⦄ := by
  unfold Watch.enclosures.logarithm
  step with mantissa_spec_monitored watch ha hb h0 h as ⟨m, hm⟩
  step with Watch.difference_spec watch ha.wf hm.divisor.wf (ha.length.trans (by omega)) as ⟨n, hn, hnv⟩
  step with Watch.add_spec watch ha hm.divisor (by omega) as ⟨d, hd, hdv⟩
  have hD0 : 0 < Natural.value m.divisor := by
    rw [hm.value]; exact Nat.mul_pos h0 (by positivity)
  have hd0 : 0 < Natural.value d := by omega
  have hnl : LimbsWithin 1025 n := (ha.le hn (by rw [hnv]; omega)).mono (by omega)
  step with shortened_spec_monitored watch hnl hd hd0 (precision := precision) (by omega) as ⟨f, hf, hfle, hfn⟩
  have hDr : (0 : ℝ) < Natural.value m.divisor := by exact_mod_cast hD0
  have hler : (Natural.value m.divisor : ℝ) ≤ Natural.value a := by exact_mod_cast hm.le
  have hltr : (Natural.value a : ℝ) < 2 * Natural.value m.divisor := by exact_mod_cast hm.lt
  have hz : (Natural.value n : ℝ) / Natural.value d =
      ((Natural.value a : ℝ) - Natural.value m.divisor) /
        (Natural.value a + Natural.value m.divisor) := by
    rw [hnv, hdv, Nat.cast_sub hm.le]
    push_cast
    rfl
  have hz2 : (Natural.value n : ℝ) / Natural.value d ≤ 1 / 2 := by
    rw [hz, div_le_iff₀ (by linarith)]
    linarith
  step with half_log_of_power_spec_monitored watch hm.exponent hp as ⟨x, hx, hxe⟩
  step with area_tangent_series_spec_monitored watch hf hp (by omega) (hfle.trans hz2) as ⟨y, hy, hye⟩
  step with Watch.add_spec watch hx (hy.mono (by omega : _ ≤ precision.val + 2)) (by omega) as ⟨s, hs, hsv⟩
  step with Watch.double_spec watch hs (by omega) as ⟨r, hr, hrv⟩
  refine ⟨hr, ?_⟩
  have hpos := base_pow_pos precision.val
  have hlog : Real.log ((Natural.value a : ℝ) / Natural.value b) =
      2 * (m.exponent.val * areaTan (1 / 3)) + 2 * areaTan ((Natural.value n : ℝ) /
        Natural.value d) := by
    have hbr : (0 : ℝ) < Natural.value b := by exact_mod_cast h0
    have h3 := areaTan_third
    have h4 := areaTan_of_quotient hDr hler
    rw [hz, h4, mul_left_comm, h3, ← Real.log_pow,
      ← Real.log_mul (by positivity) (div_pos (by linarith) hDr).ne', hm.value]
    congr 1
    push_cast
    field_simp
  have hmove := areaTan_sub_le (Fraction.nonneg f) hfle hz2
  have hm1 := mul_nonneg hpos.le hmove.1
  have hm2 := mul_le_mul_of_nonneg_left hmove.2 hpos.le
  rw [hlog, hrv, hsv]
  push_cast
  rw [abs_le] at hxe hye ⊢
  constructor <;> linarith [hxe.1, hxe.2, hye.1, hye.2]

theorem logarithm_spec {a b : math.naturals.Natural} {precision : Usize}
    (ha : LimbsWithin 1024 a) (hb : LimbsWithin 1024 b) (h0 : 0 < Natural.value b)
    (hp : precision.val ≤ 4096) (h : Natural.value b ≤ Natural.value a) :
    math.enclosures.logarithm a b precision ⦃ r => LimbsWithin (precision.val + 4) r ∧
      |(Natural.value r : ℝ) - (base : ℝ) ^ precision.val *
        Real.log ((Natural.value a : ℝ) / Natural.value b)| ≤ 2 ^ 35 ⦄ :=
  @logarithm_spec_monitored plain a b precision ha hb h0 hp h

end Lemma.Proofs.Approximate
