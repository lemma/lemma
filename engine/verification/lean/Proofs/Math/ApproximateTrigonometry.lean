module
public import Proofs.Math.ApproximateDecision
public import Proofs.Math.ApproximateDispatchStorage
public import Proofs.Math.ApproximateTurns

/-! The trigonometric functions of `approximate` (`engine/src/core/math/approximate.rs`). -/

@[expose] public section

open Aeneas Aeneas.Std Result ControlFlow WP

namespace Lemma.Proofs.Approximate

open Lemma.Proofs.Notions

/-! ### Operands as real numbers -/

/-- The distance of an operand to zero, from its parts. -/
noncomputable def magnitude (a : math.rationals.Parts) : ℝ :=
  (Natural.value a.numerator : ℝ) / Natural.value a.denominator

theorem magnitude_nonneg (a : math.rationals.Parts) : 0 ≤ magnitude a := by
  unfold magnitude
  positivity

theorem value_real (a : math.rationals.Parts) :
    (Parts.value a : ℝ) = if a.negative then -magnitude a else magnitude a := by
  unfold Parts.value magnitude
  cases a.negative <;> simp

theorem magnitude_eq (a : math.rationals.Parts) : magnitude a = |(Parts.value a : ℝ)| := by
  rw [value_real]
  have := magnitude_nonneg a
  split_ifs
  · rw [abs_neg, abs_of_nonneg this]
  · rw [abs_of_nonneg this]

theorem magnitude_rat (a : math.rationals.Parts) : ((|Parts.value a| : ℚ) : ℝ) = magnitude a := by
  rw [magnitude_eq, Rat.cast_abs]

theorem magnitude_ne_zero {a : math.rationals.Parts} (h : Parts.value a ≠ 0) :
    (|Parts.value a| : ℚ) ≠ 0 := abs_ne_zero.mpr h

theorem numerator_pos {a : math.rationals.Parts} (ha : Parts.Operand a) (h : Parts.value a ≠ 0) :
    0 < Natural.value a.numerator :=
  Nat.pos_of_ne_zero fun hz => h (ha.wf.zero_iff.mpr hz)

/-- The magnitude is at most one exactly when the numerator is at most the denominator. -/
theorem magnitude_le_one {a : math.rationals.Parts} (ha : Parts.Operand a) :
    magnitude a ≤ 1 ↔ Natural.value a.numerator ≤ Natural.value a.denominator := by
  have hd : (0 : ℝ) < Natural.value a.denominator := by exact_mod_cast ha.wf.pos
  unfold magnitude
  rw [div_le_one hd]
  exact Nat.cast_le

/-! ### Quarter turns -/

theorem quarter_cases (q : ℕ) : ∃ m : ℕ, q = 4 * m ∨ q = 4 * m + 1 ∨ q = 4 * m + 2 ∨
    q = 4 * m + 3 := ⟨q / 4, by omega⟩

theorem sin_quarter (r : ℝ) (q : ℕ) : Real.sin (r + q * (Real.pi / 2)) =
    if q / 2 % 2 = 1 then -(if q % 2 = 1 then Real.cos r else Real.sin r)
    else (if q % 2 = 1 then Real.cos r else Real.sin r) := by
  obtain ⟨m, h | h | h | h⟩ := quarter_cases q <;> subst h <;> push_cast
  · rw [ite_eq_right (by omega), ite_eq_right (by omega),
      show r + 4 * (m : ℝ) * (Real.pi / 2) = r + m * (2 * Real.pi) by ring,
      Real.sin_add_nat_mul_two_pi]
  · rw [ite_eq_right (by omega), ite_eq_left (by omega),
      show r + (4 * (m : ℝ) + 1) * (Real.pi / 2) = r + Real.pi / 2 + m * (2 * Real.pi) by ring,
      Real.sin_add_nat_mul_two_pi, Real.sin_add_pi_div_two]
  · rw [ite_eq_left (by omega), ite_eq_right (by omega),
      show r + (4 * (m : ℝ) + 2) * (Real.pi / 2) = r + Real.pi + m * (2 * Real.pi) by ring,
      Real.sin_add_nat_mul_two_pi, Real.sin_add_pi]
  · rw [ite_eq_left (by omega), ite_eq_left (by omega),
      show r + (4 * (m : ℝ) + 3) * (Real.pi / 2) =
        r + Real.pi / 2 + Real.pi + m * (2 * Real.pi) by ring,
      Real.sin_add_nat_mul_two_pi, Real.sin_add_pi, Real.sin_add_pi_div_two]

theorem cos_quarter (r : ℝ) (q : ℕ) : Real.cos (r + q * (Real.pi / 2)) =
    if ¬ (q % 2 = 1 ↔ q / 2 % 2 = 1) then -(if q % 2 = 1 then Real.sin r else Real.cos r)
    else (if q % 2 = 1 then Real.sin r else Real.cos r) := by
  obtain ⟨m, h | h | h | h⟩ := quarter_cases q <;> subst h <;> push_cast
  · rw [ite_eq_right (by omega), ite_eq_right (by omega),
      show r + 4 * (m : ℝ) * (Real.pi / 2) = r + m * (2 * Real.pi) by ring,
      Real.cos_add_nat_mul_two_pi]
  · rw [ite_eq_left (by omega), ite_eq_left (by omega),
      show r + (4 * (m : ℝ) + 1) * (Real.pi / 2) = r + Real.pi / 2 + m * (2 * Real.pi) by ring,
      Real.cos_add_nat_mul_two_pi, Real.cos_add_pi_div_two]
  · rw [ite_eq_left (by omega), ite_eq_right (by omega),
      show r + (4 * (m : ℝ) + 2) * (Real.pi / 2) = r + Real.pi + m * (2 * Real.pi) by ring,
      Real.cos_add_nat_mul_two_pi, Real.cos_add_pi]
  · rw [ite_eq_right (by omega), ite_eq_left (by omega),
      show r + (4 * (m : ℝ) + 3) * (Real.pi / 2) =
        r + Real.pi / 2 + Real.pi + m * (2 * Real.pi) by ring,
      Real.cos_add_nat_mul_two_pi, Real.cos_add_pi, Real.cos_add_pi_div_two, neg_neg]

theorem choice_spec_monitored (watch : Monitor) (c : Bool) {a b : math.naturals.Natural} {k : ℕ}
    (ha : LimbsWithin k a) (hb : LimbsWithin k b) (cap : k ≤ 65000) :
    Watch.approximate.choice watch c a b ⦃ r => r = if c then b else a ⦄ := by
  unfold Watch.approximate.choice
  split_ifs
  · step with Watch.clone_spec watch hb cap as ⟨r, hr⟩
    rw [hr]
  · step with Watch.clone_spec watch ha cap as ⟨r, hr⟩
    rw [hr]

/-- The sine of the magnitude, from the angle that the reduction gives. -/
theorem Turns.sin {k q : ℕ} {x : ℝ} {a : math.enclosures.Angle} (h : Turns k x a q) :
    Real.sin x = if a.turned then
      -(if a.crossed then Real.cos (x - q * (Real.pi / 2)) else Real.sin (x - q * (Real.pi / 2)))
      else (if a.crossed then Real.cos (x - q * (Real.pi / 2))
        else Real.sin (x - q * (Real.pi / 2))) := by
  have h1 := sin_quarter (x - q * (Real.pi / 2)) q
  rw [sub_add_cancel] at h1
  rw [h1]
  simp only [← h.crossed, ← h.turned]

theorem Turns.cos {k q : ℕ} {x : ℝ} {a : math.enclosures.Angle} (h : Turns k x a q) :
    Real.cos x = if a.crossed != a.turned then
      -(if a.crossed then Real.sin (x - q * (Real.pi / 2)) else Real.cos (x - q * (Real.pi / 2)))
      else (if a.crossed then Real.sin (x - q * (Real.pi / 2))
        else Real.cos (x - q * (Real.pi / 2))) := by
  have h1 := cos_quarter (x - q * (Real.pi / 2)) q
  rw [sub_add_cancel] at h1
  rw [h1]
  simp only [← h.crossed, ← h.turned]
  cases a.crossed <;> cases a.turned <;> simp

theorem small_error {v : ℝ} {n : ℕ} (hn : n ≤ 32) (h : v ≤ 2 ^ n) : v ≤ base := by
  rw [base_real]
  exact h.trans (pow_le_pow_right₀ one_le_two hn)

/-! ### Sine and cosine -/

theorem sin_of_spec_monitored (watch : Monitor) {s : Bool} {a : math.enclosures.Angle} {q : ℕ} {x : ℝ} (h : Turns 15 x a q)
    (hi : Irrational (Real.sin x)) :
    Watch.approximate.sin_of watch s a ⦃ r => Approximates (if s then -Real.sin x else Real.sin x) r ⦄ := by
  unfold Watch.approximate.sin_of
  step with choice_spec_monitored watch a.crossed h.sine h.cosine (by decide) as ⟨m, hm⟩
  have hsin := h.sin
  set g := if a.crossed then Real.cos (x - q * (Real.pi / 2))
    else Real.sin (x - q * (Real.pi / 2)) with hg
  have hgi : Irrational g := by
    rw [hsin] at hi
    cases ht : a.turned <;> rw [ht] at hi
    · exact hi
    · have := hi.neg
      simpa using this
  have hml : LimbsWithin 16 m := by
    rw [hm]
    cases a.crossed
    · exact h.sine
    · exact h.cosine
  have hmn : |(Natural.value m : ℝ) - (base : ℝ) ^ 15 * g| ≤ base := by
    refine small_error (by norm_num : 23 ≤ 32) ?_
    rw [hm, hg]
    cases a.crossed
    · exact h.sine_near
    · exact h.cosine_near
  have hd := decided_spec_monitored watch (s != a.turned) hml (by omega) hgi hmn
  have he : (if (s != a.turned) = true then -g else g) =
      if s then -Real.sin x else Real.sin x := by
    rw [hsin]
    cases s <;> cases a.turned <;> simp
  rwa [he] at hd

theorem cos_of_spec_monitored (watch : Monitor) {a : math.enclosures.Angle} {q : ℕ} {x : ℝ} (h : Turns 15 x a q)
    (hi : Irrational (Real.cos x)) :
    Watch.approximate.cos_of watch a ⦃ r => Approximates (Real.cos x) r ⦄ := by
  unfold Watch.approximate.cos_of
  step with choice_spec_monitored watch a.crossed h.cosine h.sine (by decide) as ⟨m, hm⟩
  have hcos := h.cos
  set g := if a.crossed then Real.sin (x - q * (Real.pi / 2))
    else Real.cos (x - q * (Real.pi / 2)) with hg
  have hgi : Irrational g := by
    rw [hcos] at hi
    cases ht : (a.crossed != a.turned) <;> rw [ht] at hi
    · exact hi
    · have := hi.neg
      simpa using this
  have hml : LimbsWithin 16 m := by
    rw [hm]
    cases a.crossed
    · exact h.cosine
    · exact h.sine
  have hmn : |(Natural.value m : ℝ) - (base : ℝ) ^ 15 * g| ≤ base := by
    refine small_error (by norm_num : 23 ≤ 32) ?_
    rw [hm, hg]
    cases a.crossed
    · exact h.cosine_near
    · exact h.sine_near
  have hd := decided_spec_monitored watch (a.crossed != a.turned) hml (by omega) hgi hmn
  rwa [← hcos] at hd

/-- `sin` (`approximate`). -/
theorem sin_spec_monitored (watch : Monitor) {a : math.rationals.Rational} (ha : Operand a) :
    Watch.approximate.sin watch a ⦃ r => Approximates (Real.sin (Rational.value a)) r ⦄ := by
  unfold Watch.approximate.sin
  step with is_zero_rational_spec ha.wf as ⟨b, hb⟩
  split_ifs with h
  · refine spec_mono nothing_spec fun r hr => hr.rational ?_
    rw [hb.mp h]
    simp
  · have hne : Rational.value a ≠ 0 := fun hz => h (hb.mpr hz)
    step with Watch.parts_spec watch ha as ⟨p, hp, hpo, hpv⟩
    rw [← hpv] at hne ⊢
    have hi := irrational_sin_rat _ (magnitude_ne_zero hne)
    rw [magnitude_rat] at hi
    step with turns_spec_monitored watch (precision := 15#usize) hp.numerator hp.denominator hp.wf.pos
      (by simp) (by simp) as ⟨t, q, ht⟩
    have hs := sin_of_spec_monitored watch (s := p.negative) ht hi
    have he : (if p.negative then -Real.sin (magnitude p) else Real.sin (magnitude p)) =
        Real.sin (Parts.value p) := by
      rw [value_real]
      cases p.negative <;> simp
    exact he ▸ hs

theorem sin_checked {a : math.rationals.Rational} (ha : Operand a) :
    Stored (Approximate.sin a) (fun slot s => math.approximate.try_sin slot s a)
      (fun r => Approximates (Real.sin (Rational.value a)) r) :=
  Corresponds.granted_spec (Watch.approximate.sin_call a)
    (@sin_spec_monitored certified a ha)

theorem sin_spec {a : math.rationals.Rational} (ha : Operand a) :
    Approximate.sin a ⦃ r => Approximates (Real.sin (Rational.value a)) r ⦄ :=
  (sin_checked ha).result

/-- `cos` (`approximate`). -/
theorem cos_spec_monitored (watch : Monitor) {a : math.rationals.Rational} (ha : Operand a) :
    Watch.approximate.cos watch a ⦃ r => Approximates (Real.cos (Rational.value a)) r ⦄ := by
  unfold Watch.approximate.cos
  step with is_zero_rational_spec ha.wf as ⟨b, hb⟩
  split_ifs with h
  · refine spec_mono unity_spec fun r hr => hr.rational ?_
    rw [hb.mp h]
    simp
  · have hne : Rational.value a ≠ 0 := fun hz => h (hb.mpr hz)
    step with Watch.parts_spec watch ha as ⟨p, hp, hpo, hpv⟩
    rw [← hpv] at hne ⊢
    have hi := irrational_cos_rat _ (magnitude_ne_zero hne)
    rw [magnitude_rat] at hi
    step with turns_spec_monitored watch (precision := 15#usize) hp.numerator hp.denominator hp.wf.pos
      (by simp) (by simp) as ⟨t, q, ht⟩
    have hs := cos_of_spec_monitored watch ht hi
    have he : Real.cos (magnitude p) = Real.cos (Parts.value p) := by
      rw [value_real]
      cases p.negative <;> simp
    exact he ▸ hs

theorem cos_checked {a : math.rationals.Rational} (ha : Operand a) :
    Stored (Approximate.cos a) (fun slot s => math.approximate.try_cos slot s a)
      (fun r => Approximates (Real.cos (Rational.value a)) r) :=
  Corresponds.granted_spec (Watch.approximate.cos_call a)
    (@cos_spec_monitored certified a ha)

theorem cos_spec {a : math.rationals.Rational} (ha : Operand a) :
    Approximate.cos a ⦃ r => Approximates (Real.cos (Rational.value a)) r ⦄ :=
  (cos_checked ha).result

/-! ### Tangent -/

/-- A quotient of two approximations, the second far from zero. -/
theorem quotient_near {S n m s c e : ℝ} (hS : 0 < S) (he : 0 ≤ e)
    (hm : 2 * e ≤ m) (hs : |s| ≤ 1) (hc : |c| ≤ 1) (hn : |n - S * s| ≤ e)
    (hmc : |m - S * c| ≤ e) (hm0 : 0 < m) : |n / m - s / c| ≤ 4 * e * S / (m * m) := by
  rw [abs_le] at hmc
  have hSc : m / 2 ≤ S * c := by linarith [hmc.2]
  have hc0 : 0 < c := by
    by_contra hneg
    have : S * c ≤ 0 := mul_nonpos_of_nonneg_of_nonpos hS.le (not_lt.mp hneg)
    linarith
  have hcm : m / (2 * S) ≤ c := by
    rw [div_le_iff₀ (by positivity)]
    linarith
  have e1 : n / m - s / c = ((n - S * s) * c - s * (m - S * c)) / (m * c) := by
    field_simp
    ring
  have hnum : |(n - S * s) * c - s * (m - S * c)| ≤ 2 * e := by
    refine (abs_sub _ _).trans ?_
    rw [abs_mul, abs_mul]
    have h1 : |n - S * s| * |c| ≤ e * 1 := by gcongr
    have h2 : |s| * |m - S * c| ≤ 1 * e := by
      gcongr
      rw [abs_le]
      exact hmc
    linarith
  rw [e1, abs_div, abs_of_pos (by positivity : 0 < m * c), div_le_div_iff₀ (by positivity)
    (by positivity)]
  have h3 : m * (m / (2 * S)) ≤ m * c := by gcongr
  calc |(n - S * s) * c - s * (m - S * c)| * (m * m) ≤ 2 * e * (m * m) := by gcongr
    _ = 4 * e * S * (m * (m / (2 * S))) := by field_simp; ring
    _ ≤ 4 * e * S * (m * c) := by gcongr

theorem pole_bound {w c S : ℝ} (hS : S = w ^ 31) (hw : w = 2 ^ 32) (hc : S * c ≤ w ^ 23 + 2 ^ 23) :
    c < poleWidth := by
  have hS0 : 0 < S := by rw [hS, hw]; positivity
  have h1 : c ≤ (w ^ 23 + 2 ^ 23) / S := by
    rw [le_div_iff₀ hS0]
    linarith
  refine lt_of_le_of_lt h1 ?_
  unfold poleWidth
  rw [hS, hw]
  norm_num

theorem tangent_error {w m S : ℝ} (hS : S = w ^ 31) (hw : w = 2 ^ 32) (hm : w ^ 23 ≤ m) :
    w ^ 15 * (4 * 2 ^ 23 * S / (m * m)) ≤ 2 ^ 25 ∧ 2 * 2 ^ 23 ≤ m ∧ 0 < m := by
  have hw0 : 0 < w := by rw [hw]; positivity
  have hm0 : 0 < m := lt_of_lt_of_le (by positivity) hm
  refine ⟨?_, ?_, hm0⟩
  · rw [← mul_div_assoc, div_le_iff₀ (by positivity)]
    have h1 : w ^ 23 * w ^ 23 ≤ m * m := by gcongr
    calc w ^ 15 * (4 * 2 ^ 23 * S) = 2 ^ 25 * (w ^ 23 * w ^ 23) := by rw [hS]; ring
      _ ≤ 2 ^ 25 * (m * m) := by gcongr
  · refine le_trans ?_ hm
    rw [hw]
    norm_num

theorem tangent_spec_monitored (watch : Monitor) {s : Bool} {n m : math.naturals.Natural} {u v : ℝ} (hn : LimbsWithin 32 n)
    (hm : LimbsWithin 32 m) (hu : |u| ≤ 1) (hv : |v| ≤ 1)
    (hnu : |(Natural.value n : ℝ) - (base : ℝ) ^ 31 * u| ≤ 2 ^ 23)
    (hmv : |(Natural.value m : ℝ) - (base : ℝ) ^ 31 * v| ≤ 2 ^ 23) (hi : Irrational (u / v))
    {f : ℝ} (hf : (if s then -(u / v) else u / v) = f) :
    Watch.approximate.tangent watch s n m ⦃ r => Approximates f r ∨
      r = .NotDecided ∧ |v| < poleWidth ⦄ := by
  unfold Watch.approximate.tangent
  step with limb_count_bounds hm.wf as ⟨c, hc1, hc2, _⟩
  have hmr : (0 : ℝ) ≤ Natural.value m := Nat.cast_nonneg _
  split_ifs with h
  · simp only [spec_ok]
    refine .inr ⟨by trivial, pole_bound rfl base_real ?_⟩
    have hc : c.val ≤ 23 := by scalar_tac
    have h1 : Natural.value m ≤ base ^ 23 :=
      hc1.le.trans (Nat.pow_le_pow_right base_pos hc)
    have h2 : (Natural.value m : ℝ) ≤ (base : ℝ) ^ 23 := by exact_mod_cast h1
    rw [← abs_of_pos (base_pow_pos 31), ← abs_mul]
    have h3 := abs_sub_abs_le_abs_sub ((base : ℝ) ^ 31 * v) (Natural.value m : ℝ)
    rw [abs_sub_comm, abs_of_nonneg hmr] at h3
    linarith
  · have hc : 23 < c.val := by scalar_tac
    have hm0 : 0 < Natural.value m := by
      by_contra hz
      have hz : Natural.value m = 0 := by omega
      have hl : m.limbs.val.length ≤ 0 := (Natural.length_iff hm.wf).mpr (by rw [hz]; simp)
      omega
    have h1 : base ^ 23 ≤ Natural.value m :=
      (Nat.pow_le_pow_right base_pos (by omega)).trans (hc2 hm0).2
    have h2 : (base : ℝ) ^ 23 ≤ Natural.value m := by exact_mod_cast h1
    step with scaled_spec_monitored watch (precision := 15#usize) hn hm.wf hm0 (by simp) as ⟨q, hq, hqv⟩
    have hund := scaled_under (Natural.value n) (Natural.value m) 15 hm0
    have hqv : Natural.value q = Natural.value n * base ^ 15 / Natural.value m := hqv
    rw [← hqv] at hund
    obtain ⟨t1, t2, t3⟩ := tangent_error rfl base_real h2
    have hnear := quotient_near (base_pow_pos 31) (by positivity) t2 hu hv hnu hmv t3
    have hpos := base_pow_pos 15
    have hnear2 : |(base : ℝ) ^ 15 * ((Natural.value n : ℝ) / Natural.value m) -
        (base : ℝ) ^ 15 * (u / v)| ≤ 2 ^ 25 := by
      rw [← mul_sub, abs_mul, abs_of_pos hpos]
      exact (mul_le_mul_of_nonneg_left hnear hpos.le).trans t1
    have hres := abs_add_three hund.abs hnear2 (by norm_num : (1 : ℝ) + 2 ^ 25 ≤ 2 ^ 26)
    refine spec_mono (decided_spec_monitored watch s hq (by simp) hi
      (small_error (by norm_num : 26 ≤ 32) hres)) fun r hr => .inl ?_
    rwa [hf] at hr

theorem tan_of_spec_monitored (watch : Monitor) {s : Bool} {a : math.enclosures.Angle} {q : ℕ} {x : ℝ} (h : Turns 31 x a q)
    (hi : Irrational (Real.tan x)) :
    Watch.approximate.tan_of watch s a ⦃ r =>
      Approximates (if s then -Real.tan x else Real.tan x) r ∨
        r = .NotDecided ∧ NearPole x ⦄ := by
  unfold Watch.approximate.tan_of
  step with choice_spec_monitored watch a.crossed h.sine h.cosine (by decide) as ⟨n, hn⟩
  step with choice_spec_monitored watch a.crossed h.cosine h.sine (by decide) as ⟨m, hm⟩
  set y := x - q * (Real.pi / 2) with hy
  set u := if a.crossed then Real.cos y else Real.sin y with hu
  set v := if a.crossed then Real.sin y else Real.cos y with hv
  have hsin : Real.sin x = if a.turned then -u else u := h.sin
  have hcos : Real.cos x = if a.crossed != a.turned then -v else v := h.cos
  have htan : Real.tan x = if a.crossed then -(u / v) else u / v := by
    rw [Real.tan_eq_sin_div_cos, hsin, hcos]
    cases a.crossed <;> cases a.turned <;> simp [neg_div, div_neg]
  have hui : Irrational (u / v) := by
    rw [htan] at hi
    cases ht : a.crossed <;> rw [ht] at hi
    · exact hi
    · have := hi.neg
      simpa using this
  have hnl : LimbsWithin 32 n := by
    rw [hn]
    cases a.crossed
    · exact h.sine
    · exact h.cosine
  have hml : LimbsWithin 32 m := by
    rw [hm]
    cases a.crossed
    · exact h.cosine
    · exact h.sine
  have hnn : |(Natural.value n : ℝ) - (base : ℝ) ^ 31 * u| ≤ 2 ^ 23 := by
    rw [hn, hu]
    cases a.crossed
    · exact h.sine_near
    · exact h.cosine_near
  have hmm : |(Natural.value m : ℝ) - (base : ℝ) ^ 31 * v| ≤ 2 ^ 23 := by
    rw [hm, hv]
    cases a.crossed
    · exact h.cosine_near
    · exact h.sine_near
  have hu1 : |u| ≤ 1 := by
    rw [hu]
    split_ifs
    · exact Real.abs_cos_le_one y
    · exact Real.abs_sin_le_one y
  have hv1 : |v| ≤ 1 := by
    rw [hv]
    split_ifs
    · exact Real.abs_sin_le_one y
    · exact Real.abs_cos_le_one y
  refine spec_mono (tangent_spec_monitored watch (s := s != a.crossed)
    (f := if s then -Real.tan x else Real.tan x) hnl hml hu1 hv1 hnn hmm hui ?_) fun r hr => ?_
  · rw [htan]
    cases s <;> cases a.crossed <;> simp
  · refine hr.imp_right fun h1 => ⟨h1.1, ?_⟩
    unfold NearPole
    rw [hcos]
    split_ifs
    · rw [abs_neg]; exact h1.2
    · exact h1.2

/-- `tan` (`approximate`). Next to a pole the result may be not decided. -/
theorem tan_spec_monitored (watch : Monitor) {a : math.rationals.Rational} (ha : Operand a) :
    Watch.approximate.tan watch a ⦃ r => Approximates (Real.tan (Rational.value a)) r ∨
      r = .NotDecided ∧ NearPole (Rational.value a) ⦄ := by
  unfold Watch.approximate.tan
  step with is_zero_rational_spec ha.wf as ⟨b, hb⟩
  split_ifs with h
  · refine spec_mono nothing_spec fun r hr => .inl (hr.rational ?_)
    rw [hb.mp h]
    simp
  · have hne : Rational.value a ≠ 0 := fun hz => h (hb.mpr hz)
    step with Watch.parts_spec watch ha as ⟨p, hp, hpo, hpv⟩
    rw [← hpv] at hne ⊢
    have hi := irrational_tan_rat _ (magnitude_ne_zero hne)
    rw [magnitude_rat] at hi
    step with turns_spec_monitored watch (precision := 31#usize) hp.numerator hp.denominator hp.wf.pos
      (by simp) (by simp) as ⟨t, q, ht⟩
    have hs := tan_of_spec_monitored watch (s := p.negative) ht hi
    have he : (if p.negative then -Real.tan (magnitude p) else Real.tan (magnitude p)) =
        Real.tan (Parts.value p) := by
      rw [value_real]
      cases p.negative <;> simp
    have hp : NearPole (magnitude p) = NearPole (Parts.value p) := by
      unfold NearPole
      rw [value_real]
      cases p.negative <;> simp
    rw [← he, ← hp]
    exact hs

theorem tan_checked {a : math.rationals.Rational} (ha : Operand a) :
    Stored (Approximate.tan a) (fun slot s => math.approximate.try_tan slot s a)
      (fun r => Approximates (Real.tan (Rational.value a)) r ∨
      r = .NotDecided ∧ NearPole (Rational.value a)) :=
  Corresponds.granted_spec (Watch.approximate.tan_call a)
    (@tan_spec_monitored certified a ha)

theorem tan_spec {a : math.rationals.Rational} (ha : Operand a) :
    Approximate.tan a ⦃ r => Approximates (Real.tan (Rational.value a)) r ∨
      r = .NotDecided ∧ NearPole (Rational.value a) ⦄ :=
  (tan_checked ha).result

/-! ### Arctangent, arcsine and arccosine -/

/-- `atan` (`approximate`). -/
theorem atan_spec_monitored (watch : Monitor) {a : math.rationals.Rational} (ha : Operand a) :
    Watch.approximate.atan watch a ⦃ r => Approximates (Real.arctan (Rational.value a)) r ⦄ := by
  unfold Watch.approximate.atan
  step with is_zero_rational_spec ha.wf as ⟨b, hb⟩
  split_ifs with h
  · refine spec_mono nothing_spec fun r hr => hr.rational ?_
    rw [hb.mp h]
    simp
  · have hne : Rational.value a ≠ 0 := fun hz => h (hb.mpr hz)
    step with Watch.parts_spec watch ha as ⟨p, hp, hpo, hpv⟩
    rw [← hpv] at hne ⊢
    have hi := irrational_arctan_rat _ (magnitude_ne_zero hne)
    rw [magnitude_rat] at hi
    step with arctangent_spec_monitored watch (precision := 15#usize) hp.numerator hp.denominator hp.wf.pos
      (by simp) (by simp) (by simp) as ⟨m, hm, hmn⟩
    have hs := decided_spec_monitored watch p.negative hm (by simp) hi
      (small_error (by norm_num : 22 ≤ 32) hmn)
    have he : (if p.negative then -Real.arctan (magnitude p) else Real.arctan (magnitude p)) =
        Real.arctan (Parts.value p) := by
      rw [value_real]
      cases p.negative <;> simp [Real.arctan_neg]
    exact he ▸ hs

theorem atan_checked {a : math.rationals.Rational} (ha : Operand a) :
    Stored (Approximate.atan a) (fun slot s => math.approximate.try_atan slot s a)
      (fun r => Approximates (Real.arctan (Rational.value a)) r) :=
  Corresponds.granted_spec (Watch.approximate.atan_call a)
    (@atan_spec_monitored certified a ha)

theorem atan_spec {a : math.rationals.Rational} (ha : Operand a) :
    Approximate.atan a ⦃ r => Approximates (Real.arctan (Rational.value a)) r ⦄ :=
  (atan_checked ha).result

theorem abs_value_le_one {a : math.rationals.Parts} (ha : Parts.Operand a) :
    |Parts.value a| ≤ 1 ↔ Natural.value a.numerator ≤ Natural.value a.denominator := by
  rw [← magnitude_le_one ha, ← magnitude_rat]
  exact_mod_cast Iff.rfl

/-- `asin` (`approximate`). -/
theorem asin_spec_monitored (watch : Monitor) {a : math.rationals.Rational} (ha : Operand a) :
    Watch.approximate.asin watch a ⦃ r => (|Rational.value a| ≤ 1 →
        Approximates (Real.arcsin (Rational.value a)) r) ∧
      (1 < |Rational.value a| → r = .OutsideDomain) ⦄ := by
  unfold Watch.approximate.asin
  step with Watch.parts_spec watch ha as ⟨p, hp, hpo, hpv⟩
  rw [← hpv]
  step with at_most_spec hp.wf.numerator hp.wf.denominator as ⟨c, hc⟩
  rw [← abs_value_le_one hp] at hc
  split_ifs with hd
  · have hd := hc.mp hd
    have hgoal : ∀ r, Approximates (Real.arcsin (Parts.value p)) r →
        (|Parts.value p| ≤ 1 → Approximates (Real.arcsin (Parts.value p)) r) ∧
        (1 < |Parts.value p| → r = .OutsideDomain) :=
      fun r hr => ⟨fun _ => hr, fun h => absurd hd (not_le.mpr h)⟩
    step with is_zero_rational_spec ha.wf as ⟨b, hb⟩
    rw [← hpv] at hb
    split_ifs with h
    · refine spec_mono nothing_spec fun r hr => hgoal r (hr.rational ?_)
      rw [hb.mp h]
      simp
    · have hne : Parts.value p ≠ 0 := fun hz => h (hb.mpr hz)
      have hi := irrational_arcsin_rat _ (by linarith [abs_nonneg (Parts.value p)]) hd
        (magnitude_ne_zero hne)
      rw [magnitude_rat] at hi
      unfold Watch.approximate.asin_of
      step with arccosine_spec_monitored watch (precision := 15#usize) hp.numerator hp.denominator hp.wf.pos
        (by simp) (by simp) ((abs_value_le_one hp).mp hd) as ⟨n, hn, hnn⟩
      step with half_pi_spec_monitored watch (precision := 15#usize) (by simp) (by simp) as ⟨w, hw, hwn⟩
      step with Watch.difference_spec watch hw.wf hn.wf (hw.length.trans (by omega)) as ⟨m, hm, hmv⟩
      change |(Natural.value n : ℝ) - (base : ℝ) ^ 15 * Real.arccos (magnitude p)| ≤ _ at hnn
      change |(Natural.value w : ℝ) - (base : ℝ) ^ 15 * (Real.pi / 2)| ≤ _ at hwn
      have hpos := base_pow_pos 15
      have hnear : |((Natural.value w : ℕ) : ℝ) - (Natural.value n : ℕ) -
          (base : ℝ) ^ 15 * Real.arcsin (magnitude p)| ≤ 2 ^ 22 := by
        have e1 := Real.arccos_eq_pi_div_two_sub_arcsin (magnitude p)
        rw [e1] at hnn
        rw [abs_le] at hnn hwn ⊢
        constructor <;> linarith [hnn.1, hnn.2, hwn.1, hwn.2]
      have hres := difference_near (g := 0) hnear (by
        have := Real.arcsin_nonneg.mpr (magnitude_nonneg p)
        have := mul_nonneg hpos.le this
        linarith) le_rfl
      rw [← hmv, add_zero] at hres
      have hml := hw.le hm (by rw [hmv]; omega)
      have hs := decided_spec_monitored watch p.negative hml (by simp) hi
        (small_error (by norm_num : 22 ≤ 32) hres)
      have he : (if p.negative then -Real.arcsin (magnitude p)
          else Real.arcsin (magnitude p)) = Real.arcsin (Parts.value p) := by
        rw [value_real]
        cases p.negative <;> simp [Real.arcsin_neg]
      rw [he] at hs
      exact spec_mono hs fun r hr => hgoal r hr
  · simp only [spec_ok]
    have hd : ¬ |Parts.value p| ≤ 1 := fun h => hd (hc.mpr h)
    exact ⟨fun h => absurd h hd, fun _ => by trivial⟩

theorem asin_checked {a : math.rationals.Rational} (ha : Operand a) :
    Stored (Approximate.asin a) (fun slot s => math.approximate.try_asin slot s a)
      (fun r => (|Rational.value a| ≤ 1 →
        Approximates (Real.arcsin (Rational.value a)) r) ∧
      (1 < |Rational.value a| → r = .OutsideDomain)) :=
  Corresponds.granted_spec (Watch.approximate.asin_call a)
    (@asin_spec_monitored certified a ha)

theorem asin_spec {a : math.rationals.Rational} (ha : Operand a) :
    Approximate.asin a ⦃ r => (|Rational.value a| ≤ 1 →
        Approximates (Real.arcsin (Rational.value a)) r) ∧
      (1 < |Rational.value a| → r = .OutsideDomain) ⦄ :=
  (asin_checked ha).result

theorem is_one_rational_spec {a : math.rationals.Parts} (ha : Parts.Operand a) :
    math.approximate.is_one a ⦃ r => r = true ↔ Parts.value a = 1 ⦄ := by
  unfold math.approximate.is_one
  have hd : (Natural.value a.denominator : ℚ) ≠ 0 := by exact_mod_cast ha.wf.pos.ne'
  split_ifs with h
  · have hneg := ha.wf.neg_of h
    simp only [spec_ok, Bool.false_eq_true, false_iff]
    linarith
  · refine spec_mono (same_spec ha.wf.numerator ha.wf.denominator) fun r hr => ?_
    rw [hr]
    have h : a.negative = false := by simpa using h
    rw [Parts.value, h, signed_false, div_eq_one_iff_eq hd]
    exact Nat.cast_inj.symm

theorem reflected_spec_monitored (watch : Monitor) {s : Bool} {n : math.naturals.Natural} {x : ℝ} (hn : LimbsWithin 16 n)
    (hnn : |(Natural.value n : ℝ) - (base : ℝ) ^ 15 * Real.arccos x| ≤ 2 ^ 21) :
    Watch.approximate.reflected watch s n ⦃ r => LimbsWithin 17 r ∧
      |(Natural.value r : ℝ) - (base : ℝ) ^ 15 * Real.arccos (if s then -x else x)| ≤ 2 ^ 23 ⦄ := by
  unfold Watch.approximate.reflected
  cases s with
  | false =>
    simp only [Bool.false_eq_true, ite_false, spec_ok]
    exact ⟨hn.mono (by omega), hnn.trans (by norm_num)⟩
  | true =>
    simp only [ite_true]
    step with half_pi_spec_monitored watch (precision := 15#usize) (by simp) (by simp) as ⟨p, hp, hpn⟩
    step with Watch.double_spec watch hp (by simp) as ⟨d, hd, hdv⟩
    step with Watch.difference_spec watch hd.wf hn.wf (hd.length.trans (by omega)) as ⟨m, hm, hmv⟩
    change |(Natural.value p : ℝ) - (base : ℝ) ^ 15 * (Real.pi / 2)| ≤ _ at hpn
    refine ⟨hd.le hm (by rw [hmv]; omega), ?_⟩
    have hpos := base_pow_pos 15
    have hnear : |((Natural.value d : ℕ) : ℝ) - (Natural.value n : ℕ) -
        (base : ℝ) ^ 15 * Real.arccos (-x)| ≤ 2 ^ 23 := by
      rw [Real.arccos_neg, hdv]
      push_cast
      rw [abs_le] at hnn hpn ⊢
      constructor <;> linarith [hnn.1, hnn.2, hpn.1, hpn.2]
    have hres := difference_near (g := 0) hnear (by
      have := mul_nonneg hpos.le (Real.arccos_nonneg (-x))
      linarith) le_rfl
    rwa [← hmv, add_zero] at hres

/-- `acos` (`approximate`). -/
theorem acos_spec_monitored (watch : Monitor) {a : math.rationals.Rational} (ha : Operand a) :
    Watch.approximate.acos watch a ⦃ r => (|Rational.value a| ≤ 1 →
        Approximates (Real.arccos (Rational.value a)) r) ∧
      (1 < |Rational.value a| → r = .OutsideDomain) ⦄ := by
  unfold Watch.approximate.acos
  step with Watch.parts_spec watch ha as ⟨p, hp, hpo, hpv⟩
  rw [← hpv]
  step with at_most_spec hp.wf.numerator hp.wf.denominator as ⟨c, hc⟩
  rw [← abs_value_le_one hp] at hc
  split_ifs with hd
  · have hd := hc.mp hd
    have hgoal : ∀ r, Approximates (Real.arccos (Parts.value p)) r →
        (|Parts.value p| ≤ 1 → Approximates (Real.arccos (Parts.value p)) r) ∧
        (1 < |Parts.value p| → r = .OutsideDomain) :=
      fun r hr => ⟨fun _ => hr, fun h => absurd hd (not_le.mpr h)⟩
    step with is_one_rational_spec hp as ⟨b, hb⟩
    split_ifs with h
    · refine spec_mono nothing_spec fun r hr => hgoal r (hr.rational ?_)
      rw [hb.mp h]
      simp
    · have hne : Parts.value p ≠ 1 := fun hz => h (hb.mpr hz)
      have hi := irrational_arccos_rat _ (abs_le.mp hd).1 (abs_le.mp hd).2 hne
      unfold Watch.approximate.acos_of
      step with arccosine_spec_monitored watch (precision := 15#usize) hp.numerator hp.denominator hp.wf.pos
        (by simp) (by simp) ((abs_value_le_one hp).mp hd) as ⟨n, hn, hnn⟩
      step with reflected_spec_monitored watch (s := p.negative) (x := magnitude p) hn hnn
        as ⟨m, hm, hmn⟩
      rw [← value_real] at hmn
      have hs := decided_spec_monitored watch false hm (by simp) hi (small_error (by norm_num : 23 ≤ 32) hmn)
      simp only [Bool.false_eq_true, ite_false] at hs
      exact spec_mono hs fun r hr => hgoal r hr
  · simp only [spec_ok]
    have hd : ¬ |Parts.value p| ≤ 1 := fun h => hd (hc.mpr h)
    exact ⟨fun h => absurd h hd, fun _ => by trivial⟩

theorem acos_checked {a : math.rationals.Rational} (ha : Operand a) :
    Stored (Approximate.acos a) (fun slot s => math.approximate.try_acos slot s a)
      (fun r => (|Rational.value a| ≤ 1 →
        Approximates (Real.arccos (Rational.value a)) r) ∧
      (1 < |Rational.value a| → r = .OutsideDomain)) :=
  Corresponds.granted_spec (Watch.approximate.acos_call a)
    (@acos_spec_monitored certified a ha)

theorem acos_spec {a : math.rationals.Rational} (ha : Operand a) :
    Approximate.acos a ⦃ r => (|Rational.value a| ≤ 1 →
        Approximates (Real.arccos (Rational.value a)) r) ∧
      (1 < |Rational.value a| → r = .OutsideDomain) ⦄ :=
  (acos_checked ha).result

end Lemma.Proofs.Approximate
