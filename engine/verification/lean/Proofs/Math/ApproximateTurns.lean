module
public import Proofs.Math.ApproximateAngles

/-! Sines and cosines (`engine/src/core/math/enclosures.rs`): the reduction by quarter turns. -/

@[expose] public section

open Aeneas Aeneas.Std Result ControlFlow WP

namespace Lemma.Proofs.Approximate

/-- The sine and the cosine of an angle, with the parities of its quarter turns. -/
theorem angle_spec_monitored (watch : Monitor) {rest : math.naturals.Natural} {crossed turned : Bool} {precision : Usize}
    (hr : Natural.Wf rest) (hp : precision.val ≤ 4000)
    (h2 : (Natural.value rest : ℝ) ≤ (base : ℝ) ^ precision.val * 2)
    (hc : (Natural.value rest : ℝ) ≤ (base : ℝ) ^ precision.val * (Real.pi / 2) + 2 ^ 21) :
    Watch.enclosures.angle watch rest crossed turned precision ⦃ a => Natural.Wf a.sine ∧
      Natural.Wf a.cosine ∧ a.crossed = crossed ∧ a.turned = turned ∧
      |(Natural.value a.sine : ℝ) - (base : ℝ) ^ precision.val *
        Real.sin ((Natural.value rest : ℝ) / (base : ℝ) ^ precision.val)| ≤ 2 ^ 22 ∧
      |(Natural.value a.cosine : ℝ) - (base : ℝ) ^ precision.val *
        Real.cos ((Natural.value rest : ℝ) / (base : ℝ) ^ precision.val)| ≤ 2 ^ 22 ⦄ := by
  unfold Watch.enclosures.angle
  have hpos := base_pow_pos precision.val
  step as ⟨u, hu, huv⟩
  have hul := LimbsWithin.unit hu huv
  have hrl : LimbsWithin (precision.val + 1) rest :=
    sized_of_le hr h2 (by rw [base_eq]; norm_num)
  have hok : Fraction.Ok (precision.val + 1) ⟨rest, u⟩ :=
    ⟨hrl, hul, by simp only [huv]; exact pow_base_pos _⟩
  have hv : Fraction.value ⟨rest, u⟩ = (Natural.value rest : ℝ) / (base : ℝ) ^ precision.val := by
    simp only [Fraction.value, huv]
    push_cast
    rfl
  have hle : Fraction.value ⟨rest, u⟩ ≤ 2 := by
    rw [hv, div_le_iff₀ hpos]; linarith
  step with taylor_spec_monitored watch hok (precision := precision) (by omega) (by omega) hle as ⟨s, hs⟩
  obtain ⟨j, hj0, hj, u0, u1, u2, u3, ht⟩ := hs.sums
  have len {a : math.naturals.Natural} {r : ℕ} (wf : Natural.Wf a)
      (u : Under (3 * j) (Natural.value a) ((base : ℝ) ^ precision.val * expSum (Fraction.value ⟨rest,u⟩) r j)) :
      a.limbs.val.length ≤ 65536 := by
    have bound := sized_of_le wf (u.le.trans (mul_le_mul_of_nonneg_left
      (expSum_le (Fraction.nonneg _) hle r j) (base_pow_pos precision.val).le))
      (by have hjr : (j : ℝ) ≤ 40000 := by exact_mod_cast hj
          rw [base_eq]; norm_num; linarith)
    exact bound.length.trans (by omega)
  step with Watch.difference_spec watch hs.first hs.third (len hs.first u1) as ⟨n, hn, hnv⟩
  step with Watch.difference_spec watch hs.zeroth hs.second (len hs.zeroth u0) as ⟨m, hm, hmv⟩
  rw [← hv]
  set x := Fraction.value ⟨rest, u⟩ with hx
  have h0 : 0 ≤ x := Fraction.nonneg _
  set S := (base : ℝ) ^ precision.val
  have hjr : (j : ℝ) ≤ 40000 := by exact_mod_cast hj
  have hsin := mul_le_mul_of_nonneg_left (sin_tail h0 hle hj0) hpos.le
  rw [← abs_of_pos hpos, ← abs_mul, abs_of_pos hpos, abs_le] at hsin
  have hcos := mul_le_mul_of_nonneg_left (cos_tail h0 hle hj0) hpos.le
  rw [← abs_of_pos hpos, ← abs_mul, abs_of_pos hpos, abs_le] at hcos
  have hns : |((Natural.value s.first : ℕ) : ℝ) - (Natural.value s.third : ℕ) -
      S * Real.sin x| ≤ 2 ^ 17 := by
    rw [abs_le]
    constructor <;> linarith [u1.le, u1.near, u3.le, u3.near, hsin.1, hsin.2]
  have hnc : |((Natural.value s.zeroth : ℕ) : ℝ) - (Natural.value s.second : ℕ) -
      S * Real.cos x| ≤ 2 ^ 17 := by
    rw [abs_le]
    constructor <;> linarith [u0.le, u0.near, u2.le, u2.near, hcos.1, hcos.2]
  have hs0 : 0 ≤ Real.sin x :=
    Real.sin_nonneg_of_nonneg_of_le_pi h0 (by linarith [Real.pi_gt_three])
  have hc0 : -(2 : ℝ) ^ 21 ≤ S * Real.cos x := by
    by_cases hx2 : x ≤ Real.pi / 2
    · have := Real.cos_nonneg_of_neg_pi_div_two_le_of_le (by linarith [Real.pi_pos]) hx2
      have := mul_nonneg hpos.le this
      linarith
    · have h1 := abs_le.mp (Real.abs_cos_sub_cos_le x (Real.pi / 2))
      rw [Real.cos_pi_div_two, abs_of_pos (by linarith), sub_zero] at h1
      have h3 : S * x = Natural.value rest := by
        rw [hv, mul_div_cancel₀ _ hpos.ne']
      have h4 := mul_le_mul_of_nonneg_left h1.1 hpos.le
      linarith
  refine ⟨hn, hm, ?_, ?_⟩
  · have := difference_near (g := 0) hns (by rw [neg_zero]; positivity) le_rfl
    simp only [hnv]
    exact this.trans (by norm_num)
  · have := difference_near hnc hc0 (by norm_num)
    simp only [hmv]
    exact this.trans (by norm_num)

theorem angle_spec {rest : math.naturals.Natural} {crossed turned : Bool} {precision : Usize}
    (hr : Natural.Wf rest) (hp : precision.val ≤ 4000)
    (h2 : (Natural.value rest : ℝ) ≤ (base : ℝ) ^ precision.val * 2)
    (hc : (Natural.value rest : ℝ) ≤ (base : ℝ) ^ precision.val * (Real.pi / 2) + 2 ^ 21) :
    math.enclosures.angle rest crossed turned precision ⦃ a => Natural.Wf a.sine ∧
      Natural.Wf a.cosine ∧ a.crossed = crossed ∧ a.turned = turned ∧
      |(Natural.value a.sine : ℝ) - (base : ℝ) ^ precision.val *
        Real.sin ((Natural.value rest : ℝ) / (base : ℝ) ^ precision.val)| ≤ 2 ^ 22 ∧
      |(Natural.value a.cosine : ℝ) - (base : ℝ) ^ precision.val *
        Real.cos ((Natural.value rest : ℝ) / (base : ℝ) ^ precision.val)| ≤ 2 ^ 22 ⦄ :=
  @angle_spec_monitored plain rest crossed turned precision hr hp h2 hc

/-- What the reduction of an angle gives: the sine and the cosine of the angle without a number
of quarter turns, and the parities of that number. -/
structure Turns (k : ℕ) (x : ℝ) (a : math.enclosures.Angle) (q : ℕ) : Prop where
  sine : LimbsWithin (k + 1) a.sine
  cosine : LimbsWithin (k + 1) a.cosine
  crossed : a.crossed = true ↔ q % 2 = 1
  turned : a.turned = true ↔ q / 2 % 2 = 1
  sine_near : |(Natural.value a.sine : ℝ) - (base : ℝ) ^ k * Real.sin (x - q * (Real.pi / 2))| ≤
    2 ^ 23
  cosine_near : |(Natural.value a.cosine : ℝ) -
    (base : ℝ) ^ k * Real.cos (x - q * (Real.pi / 2))| ≤ 2 ^ 23

/-- The rest of a division by an approximation of a quarter turn. -/
theorem rest_near {S B x p : ℝ} {X P q R j : ℕ} (hS : 2 ^ 32 ≤ S) (hB : 1 ≤ B)
    (hp1 : 3 / 2 ≤ p) (hX : Under 1 X (S * B * x)) (hP : |(P : ℝ) - S * B * p| ≤ 2 ^ 21)
    (hxB : x ≤ B) (hdiv : P * q + R = X) (hR : R < P) (hj : Under 1 j ((R : ℝ) / B)) :
    |(j : ℝ) - S * (x - q * p)| ≤ 2 ^ 22 ∧ (j : ℝ) ≤ S * p + 2 ^ 21 := by
  have hSp : 0 < S := by linarith
  have hBp : 0 < B := by linarith
  have hdivr : (P : ℝ) * q + R = X := by exact_mod_cast hdiv
  have hRr : (R : ℝ) < P := by exact_mod_cast hR
  have hR0 : (0 : ℝ) ≤ R := R.cast_nonneg
  have hq0 : (0 : ℝ) ≤ q := q.cast_nonneg
  rw [abs_le] at hP
  have hSB : S ≤ S * B := by nlinarith
  have hPS : S * B ≤ P := by nlinarith [hP.1]
  have hqB : (q : ℝ) ≤ B := by
    have h1 : (P : ℝ) * q ≤ S * B * B := by
      calc (P : ℝ) * q ≤ X := by linarith
        _ ≤ S * B * x := hX.le
        _ ≤ S * B * B := by gcongr
    have h2 : S * B * q ≤ S * B * B := (mul_le_mul_of_nonneg_right hPS hq0).trans h1
    exact le_of_mul_le_mul_left h2 (by positivity)
  have hRnear : |(R : ℝ) - S * B * (x - q * p)| ≤ 1 + B * 2 ^ 21 := by
    have e1 : (R : ℝ) - S * B * (x - q * p) = (X - S * B * x) - q * (P - S * B * p) := by
      linarith
    rw [e1, abs_le]
    have h1 : (q : ℝ) * (P - S * B * p) ≤ B * 2 ^ 21 := by
      calc (q : ℝ) * (P - S * B * p) ≤ q * 2 ^ 21 := by gcongr; exact hP.2
        _ ≤ _ := by gcongr
    have h2 : -(B * 2 ^ 21) ≤ (q : ℝ) * (P - S * B * p) := by
      calc -(B * 2 ^ 21) ≤ -(q * 2 ^ 21) := by gcongr
        _ = (q : ℝ) * -2 ^ 21 := by ring
        _ ≤ _ := by gcongr; exact hP.1
    constructor <;> linarith [hX.le, hX.near]
  have hdiv1 : |(R : ℝ) / B - S * (x - q * p)| ≤ 1 + 2 ^ 21 := by
    have e1 : (R : ℝ) / B - S * (x - q * p) = (R - S * B * (x - q * p)) / B := by
      field_simp
    rw [e1, abs_div, abs_of_pos hBp, div_le_iff₀ hBp]
    refine hRnear.trans ?_
    linarith
  constructor
  · rw [abs_le] at hdiv1 ⊢
    constructor <;> linarith [hj.le, hj.near, hdiv1.1, hdiv1.2]
  · refine hj.le.trans ?_
    rw [div_le_iff₀ hBp]
    nlinarith [hP.2]

theorem turns_spec_monitored (watch : Monitor) {a b : math.naturals.Natural} {precision : Usize}
    (ha : LimbsWithin 1024 a) (hb : LimbsWithin 1024 b) (h0 : 0 < Natural.value b)
    (hp : precision.val ≤ 100) (hp0 : 0 < precision.val) :
    Watch.enclosures.turns watch a b precision ⦃ r =>
      ∃ q, Turns precision.val ((Natural.value a : ℝ) / Natural.value b) r q ⦄ := by
  have hu := usize_large
  unfold Watch.enclosures.turns
  step with Watch.divide_spec watch ha hb.wf h0 (by omega) as ⟨d, hd, _, hdv, _⟩
  step with limb_count_bounds hd.wf as ⟨c, hcl, _, hcn⟩
  have hc : c.val ≤ 1024 := by rw [hcn]; exact hd.length
  step as ⟨fine, hfine⟩
  step with scaled_spec_monitored watch (precision := fine) ha hb.wf h0 (by omega) as ⟨X, hX, hXv⟩
  step with half_pi_spec_monitored watch (precision := fine) (by omega) (by omega) as ⟨P, hP, hPe⟩
  have hpos := base_pow_pos precision.val
  have hB := base_pow_one_le c.val
  have hS := base_pow_ge hp0
  have hfp : (base : ℝ) ^ fine.val = (base : ℝ) ^ precision.val * (base : ℝ) ^ c.val := by
    rw [hfine, pow_add]
  have hpi := Real.pi_gt_three
  have hP0 : 0 < Natural.value P := by
    by_contra hn
    have hz : Natural.value P = 0 := by omega
    rw [hz, hfp, abs_le] at hPe
    have : (2 : ℝ) ^ 32 * 1 ≤ (base : ℝ) ^ precision.val * (base : ℝ) ^ c.val := by gcongr
    push_cast at hPe
    nlinarith [hPe.1]
  step with Watch.divide_spec watch hX hP.wf hP0 (by omega) as ⟨e, he, hr, hqv, hrv⟩
  step with Watch.without_spec watch e.remainder c (hr.length.trans (by omega)) as ⟨rest, hrest, hrestv⟩
  have hbr : (0 : ℝ) < Natural.value b := by exact_mod_cast h0
  have hxB : (Natural.value a : ℝ) / Natural.value b ≤ (base : ℝ) ^ c.val := by
    rw [div_le_iff₀ hbr]
    have h1 : Natural.value a < base ^ c.val * Natural.value b := by
      rw [hdv] at hcl
      exact (Nat.div_lt_iff_lt_mul h0).mp hcl
    have h2 : (Natural.value a : ℝ) < ((base ^ c.val * Natural.value b : ℕ) : ℝ) := by
      exact_mod_cast h1
    push_cast at h2
    exact h2.le
  have hXu := scaled_under (Natural.value a) (Natural.value b) fine.val h0
  rw [← hXv, hfp] at hXu
  rw [hfp] at hPe
  have hju := under_div (Natural.value e.remainder) (base ^ c.val) (pow_base_pos _)
  rw [← hrestv] at hju
  push_cast at hju
  obtain ⟨hn1, hn2⟩ := rest_near (p := Real.pi / 2) (x := (Natural.value a : ℝ) / Natural.value b)
    (q := Natural.value e.quotient) (R := Natural.value e.remainder) hS hB (by linarith) hXu hPe hxB
    (by rw [hqv, hrv]; exact Nat.div_add_mod _ _)
    (by rw [hrv]; exact Nat.mod_lt _ hP0) hju
  have hrest2 : (Natural.value rest : ℝ) ≤ (base : ℝ) ^ precision.val * 2 := by
    nlinarith [Real.pi_lt_d2]
  step as ⟨b0, hb0⟩
  step as ⟨b1, hb1⟩
  step with angle_spec_monitored watch (precision := precision) (crossed := b0) (turned := b1) hrest (by omega)
    hrest2 hn2 as ⟨r, hsw, hcw, hcr, htu, hse, hce⟩
  have hlip : ∀ f : ℝ → ℝ, (∀ y z, |f y - f z| ≤ |y - z|) → ∀ v : ℝ,
      |v - (base : ℝ) ^ precision.val *
        f ((Natural.value rest : ℝ) / (base : ℝ) ^ precision.val)| ≤ 2 ^ 22 →
      |v - (base : ℝ) ^ precision.val * f ((Natural.value a : ℝ) / Natural.value b -
        Natural.value e.quotient * (Real.pi / 2))| ≤ 2 ^ 23 := by
    intro f hf v hv
    refine abs_add_three hv (e := 2 ^ 22) ?_ (by norm_num)
    rw [← mul_sub, abs_mul, abs_of_pos hpos]
    refine (mul_le_mul_of_nonneg_left (hf _ _) hpos.le).trans ?_
    rw [← abs_of_pos hpos, ← abs_mul, abs_of_pos hpos, mul_sub, mul_div_cancel₀ _ hpos.ne']
    exact hn1
  have hs2 := hlip Real.sin Real.abs_sin_sub_sin_le _ hse
  have hc2 := hlip Real.cos Real.abs_cos_sub_cos_le _ hce
  refine ⟨Natural.value e.quotient, sized_of_near hsw hs2 (Real.sin_le_one _) (by norm_num)
    (by rw [base_eq]; norm_num), sized_of_near hcw hc2 (Real.cos_le_one _) (by norm_num)
    (by rw [base_eq]; norm_num), ?_, ?_, hs2, hc2⟩
  · rw [hcr, hb0]
    simp
  · rw [htu, hb1]
    simp

theorem turns_spec {a b : math.naturals.Natural} {precision : Usize}
    (ha : LimbsWithin 1024 a) (hb : LimbsWithin 1024 b) (h0 : 0 < Natural.value b)
    (hp : precision.val ≤ 100) (hp0 : 0 < precision.val) :
    math.enclosures.turns a b precision ⦃ r =>
      ∃ q, Turns precision.val ((Natural.value a : ℝ) / Natural.value b) r q ⦄ :=
  @turns_spec_monitored plain a b precision ha hb h0 hp hp0

end Lemma.Proofs.Approximate
