module
public import Proofs.Math.ApproximateAngles

/-! Exponentials and logarithms (`engine/src/core/math/enclosures.rs`). -/

@[expose] public section

open Aeneas Aeneas.Std Result ControlFlow WP

namespace Lemma.Proofs.Approximate


/-! ### Exponentials -/

theorem expSum_le_exp {x : ℝ} (h0 : 0 ≤ x) (j : ℕ) :
    expSum x 0 j + expSum x 1 j + (expSum x 2 j + expSum x 3 j) ≤ Real.exp x := by
  rw [← expSum_real]
  exact Real.sum_le_exp_of_nonneg h0 _

theorem exponential_series_spec_monitored (watch : Monitor) {x : math.enclosures.Fraction} {l : ℕ} {precision : Usize}
    (hx : Fraction.Ok l x) (hp : precision.val ≤ 4000) (hl : l ≤ 8192)
    (h2 : Fraction.value x ≤ 2) :
    Watch.enclosures.exponential_series watch x precision ⦃ r => Natural.Wf r ∧
      Under (2 ^ 19) (Natural.value r)
        ((base : ℝ) ^ precision.val * Real.exp (Fraction.value x)) ⦄ := by
  have hu := usize_large
  have h0 := Fraction.nonneg x
  unfold Watch.enclosures.exponential_series
  step with taylor_spec_monitored watch hx (precision := precision) (by omega) hl h2 as ⟨s, hs⟩
  obtain ⟨j, hj0, hj, u0, u1, u2, u3, ht⟩ := hs.sums
  have hjr : (j : ℝ) ≤ 40000 := by exact_mod_cast hj
  have hpos := base_pow_pos precision.val
  have hsum : ∀ {a : math.naturals.Natural} {r : ℕ}, Natural.Wf a →
      Under (3 * j) (Natural.value a) ((base : ℝ) ^ precision.val *
        expSum (Fraction.value x) r j) → LimbsWithin (precision.val + 1) a := by
    intro a r ha hua
    exact sized_of_le ha (hua.le.trans (mul_le_mul_of_nonneg_left
      (expSum_le h0 h2 r j) hpos.le)) (by rw [base_eq]; norm_num; linarith)
  step with Watch.add_spec watch (hsum hs.zeroth u0) (hsum hs.first u1) (by omega) as ⟨a, ha, hav⟩
  step with Watch.add_spec watch (hsum hs.second u2) (hsum hs.third u3) (by omega) as ⟨b, hb, hbv⟩
  step with Watch.add_spec watch ha hb (by omega) as ⟨r, hr, hrv⟩
  refine ⟨hr.wf, ?_⟩
  have hu4 := (u0.add u1).add (u2.add u3)
  rw [← hav, ← hbv, ← hrv] at hu4
  have hle := mul_le_mul_of_nonneg_left (expSum_le_exp h0 j) hpos.le
  have htail := mul_le_mul_of_nonneg_left (exp_tail h0 h2 hj0) hpos.le
  rw [← abs_of_pos hpos, ← abs_mul, abs_of_pos hpos, abs_le] at htail
  constructor
  · linarith [hu4.le]
  · linarith [hu4.near, htail.2]

theorem exponential_series_spec {x : math.enclosures.Fraction} {l : ℕ} {precision : Usize}
    (hx : Fraction.Ok l x) (hp : precision.val ≤ 4000) (hl : l ≤ 8192)
    (h2 : Fraction.value x ≤ 2) :
    math.enclosures.exponential_series x precision ⦃ r => Natural.Wf r ∧
      Under (2 ^ 19) (Natural.value r)
        ((base : ℝ) ^ precision.val * Real.exp (Fraction.value x)) ⦄ :=
  @exponential_series_spec_monitored plain x l precision hx hp hl h2

/-- The relative error after squaring. -/
theorem squared_near {S V D : ℝ} {a b : ℕ} (hS : 1 ≤ S) (hV : S ≤ V) (hD : D ≤ S)
    (h1 : (a : ℝ) ≤ V) (h2 : V * (1 - D / S) ≤ a) (hb : Under 1 b ((a : ℝ) * a / S)) :
    (b : ℝ) ≤ V * V / S ∧ V * V / S * (1 - (2 * D + 1) / S) ≤ b := by
  have hS0 : 0 < S := by linarith
  have hV0 : 0 ≤ V := by linarith
  have ha0 : (0 : ℝ) ≤ a := a.cast_nonneg
  have hVV : S ≤ V * V / S := by
    rw [le_div_iff₀ hS0]
    nlinarith
  constructor
  · refine hb.le.trans ?_
    gcongr
  · have hd : 0 ≤ 1 - D / S := by
      rw [sub_nonneg, div_le_one hS0]
      exact hD
    have h3 : V * (1 - D / S) * (V * (1 - D / S)) ≤ a * a := by gcongr
    have h4 : V * V / S * (1 - 2 * D / S) ≤ (a : ℝ) * a / S := by
      calc V * V / S * (1 - 2 * D / S) ≤ V * V / S * ((1 - D / S) * (1 - D / S)) := by
            refine mul_le_mul_of_nonneg_left ?_ (hS0.le.trans hVV)
            have : 2 * D / S = 2 * (D / S) := by ring
            nlinarith [sq_nonneg (D / S)]
        _ = V * (1 - D / S) * (V * (1 - D / S)) / S := by ring
        _ ≤ _ := by gcongr
    have h5 : 1 ≤ V * V / S * (1 / S) := by
      rw [mul_one_div, le_div_iff₀ hS0]
      linarith
    have e : V * V / S * (1 - (2 * D + 1) / S) =
        V * V / S * (1 - 2 * D / S) - V * V / S * (1 / S) := by ring
    rw [e]
    linarith [hb.near]

theorem squared_spec_monitored (watch : Monitor) {a : math.naturals.Natural} {count precision : Usize} {size : ℕ} {x : ℝ}
    (ha : Natural.Wf a) (hc : count.val ≤ 100) (hp : precision.val ≤ 2000)
    (hp8 : 8 ≤ precision.val) (hs : size ≤ 2000) (hx : 0 ≤ x)
    (hexp : Real.exp (x * 2 ^ count.val) ≤ (base : ℝ) ^ size)
    (h : Under (2 ^ 19) (Natural.value a) ((base : ℝ) ^ precision.val * Real.exp x)) :
    Watch.enclosures.squared watch a count precision ⦃ r => Natural.Wf r ∧
      Under ((base : ℝ) ^ size * 2 ^ 120) (Natural.value r)
        ((base : ℝ) ^ precision.val * Real.exp (x * 2 ^ count.val)) ⦄ := by
  have hu := usize_large
  have hpos := base_pow_pos precision.val
  have h1 := base_pow_one_le precision.val
  set S := (base : ℝ) ^ precision.val with hSdef
  have hD : ∀ i : ℕ, i ≤ 100 → (2 : ℝ) ^ i * 2 ^ 20 - 1 ≤ S := by
    intro i hi
    have hSbig : (2 : ℝ) ^ 121 ≤ S := by
      calc (2 : ℝ) ^ 121 ≤ (base : ℝ) ^ 8 := by rw [base_eq]; norm_num
        _ ≤ S := pow_le_pow_right₀ (by rw [base_eq]; norm_num) hp8
    have : (2 : ℝ) ^ i ≤ 2 ^ 100 := pow_le_pow_right₀ (by norm_num) hi
    have : (2 : ℝ) ^ i * 2 ^ 20 ≤ 2 ^ 100 * 2 ^ 20 := by gcongr
    norm_num at this hSbig ⊢
    linarith
  unfold Watch.enclosures.squared Watch.enclosures.squared_loop
  apply loop.spec_decr_nat
    (measure := fun (p : math.naturals.Natural × Usize) => count.val - p.2.val)
    (inv := fun p => p.2.val ≤ count.val ∧ Natural.Wf p.1 ∧
      (Natural.value p.1 : ℝ) ≤ S * Real.exp (x * 2 ^ p.2.val) ∧
      S * Real.exp (x * 2 ^ p.2.val) * (1 - (2 ^ p.2.val * 2 ^ 20 - 1) / S) ≤
        Natural.value p.1)
  · rintro ⟨b, i⟩ ⟨hi, hb, hle, hge⟩
    unfold Watch.enclosures.squared_loop.body
    simp only at hi hb hle hge ⊢
    have hmono : Real.exp (x * 2 ^ i.val) ≤ (base : ℝ) ^ size := by
      refine le_trans (Real.exp_le_exp.mpr ?_) hexp
      exact mul_le_mul_of_nonneg_left (pow_le_pow_right₀ one_le_two hi) hx
    split_ifs with hlt
    · have hlt : i.val < count.val := by scalar_tac
      have hbl : LimbsWithin (precision.val + size + 1) b := by
        refine LimbsWithin.of_lt hb ?_
        have h2 : (Natural.value b : ℝ) ≤ S * (base : ℝ) ^ size :=
          hle.trans (mul_le_mul_of_nonneg_left hmono hpos.le)
        rw [hSdef, ← pow_add] at h2
        have h3 : Natural.value b ≤ base ^ (precision.val + size) := by exact_mod_cast h2
        exact lt_of_le_of_lt h3 (Nat.pow_lt_pow_right (by decide) (by omega))
      step with Watch.multiply_spec watch hbl hbl (by omega) as ⟨n, hn, hnv⟩
      step with Watch.without_spec watch n precision (hn.length.trans (by omega)) as ⟨c, hc', hcv⟩
      step as ⟨i', hi'⟩
      have hund := under_div (Natural.value n) (base ^ precision.val) (pow_base_pos _)
      rw [← hcv, hnv] at hund
      push_cast at hund
      have hV : S ≤ S * Real.exp (x * 2 ^ i.val) := by
        have := Real.one_le_exp (x := x * 2 ^ i.val) (by positivity)
        nlinarith
      obtain ⟨g1, g2⟩ := squared_near h1 hV (hD i.val (by omega)) hle hge hund
      have e1 : S * Real.exp (x * 2 ^ i.val) * (S * Real.exp (x * 2 ^ i.val)) / S =
          S * Real.exp (x * 2 ^ i'.val) := by
        rw [hi', pow_succ, show x * (2 ^ i.val * 2) = x * 2 ^ i.val + x * 2 ^ i.val by ring,
          Real.exp_add]
        field_simp
      have e2 : 2 * ((2 : ℝ) ^ i.val * 2 ^ 20 - 1) + 1 = 2 ^ i'.val * 2 ^ 20 - 1 := by
        rw [hi', pow_succ]; ring
      rw [e1] at g1 g2
      rw [e2] at g2
      exact ⟨by omega, hc', g1, g2, by omega⟩
    · have hi : i.val = count.val := by scalar_tac
      simp only [spec_ok]
      rw [hi] at hle hge
      refine ⟨hb, hle, ?_⟩
      have h2 : (2 : ℝ) ^ count.val * 2 ^ 20 - 1 ≤ 2 ^ 120 := by
        have : (2 : ℝ) ^ count.val ≤ 2 ^ 100 := pow_le_pow_right₀ (by norm_num) hc
        have : (2 : ℝ) ^ count.val * 2 ^ 20 ≤ 2 ^ 100 * 2 ^ 20 := by gcongr
        norm_num at this ⊢
        linarith
      have e : S * Real.exp (x * 2 ^ count.val) * (1 - (2 ^ count.val * 2 ^ 20 - 1) / S) =
          S * Real.exp (x * 2 ^ count.val) -
            Real.exp (x * 2 ^ count.val) * (2 ^ count.val * 2 ^ 20 - 1) := by
        field_simp
      rw [e] at hge
      have h3 : Real.exp (x * 2 ^ count.val) * (2 ^ count.val * 2 ^ 20 - 1) ≤
          (base : ℝ) ^ size * 2 ^ 120 := by
        calc _ ≤ Real.exp (x * 2 ^ count.val) * 2 ^ 120 := by gcongr
          _ ≤ _ := by gcongr
      linarith
  · refine ⟨by simp, ha, ?_, ?_⟩
    · simpa using h.le
    · simp only [UScalar.ofNatCore_val_eq, pow_zero, one_mul, mul_one]
      have e : S * Real.exp x * (1 - (2 ^ 20 - 1) / S) =
          S * Real.exp x - Real.exp x * (2 ^ 20 - 1) := by
        field_simp
      rw [e]
      have := Real.one_le_exp hx
      have hn := h.near
      norm_num at hn ⊢
      nlinarith

theorem squared_spec {a : math.naturals.Natural} {count precision : Usize} {size : ℕ} {x : ℝ}
    (ha : Natural.Wf a) (hc : count.val ≤ 100) (hp : precision.val ≤ 2000)
    (hp8 : 8 ≤ precision.val) (hs : size ≤ 2000) (hx : 0 ≤ x)
    (hexp : Real.exp (x * 2 ^ count.val) ≤ (base : ℝ) ^ size)
    (h : Under (2 ^ 19) (Natural.value a) ((base : ℝ) ^ precision.val * Real.exp x)) :
    math.enclosures.squared a count precision ⦃ r => Natural.Wf r ∧
      Under ((base : ℝ) ^ size * 2 ^ 120) (Natural.value r)
        ((base : ℝ) ^ precision.val * Real.exp (x * 2 ^ count.val)) ⦄ :=
  @squared_spec_monitored plain a count precision size x ha hc hp hp8 hs hx hexp h

/-- The exponential of a fraction up to 2^16, in units of 15 limbs. -/
theorem exponential_spec_monitored (watch : Monitor) {x : math.enclosures.Fraction} {l : ℕ} {size : Usize}
    (hx : Fraction.Ok l x) (hl : l ≤ 8000) (hs : size.val ≤ 1537)
    (h15 : Fraction.value x ≤ 2 ^ 16)
    (hexp : Real.exp (Fraction.value x) ≤ (base : ℝ) ^ size.val) :
    Watch.enclosures.exponential watch x size ⦃ r => LimbsWithin (size.val + 16) r ∧
      Under (2 ^ 25) (Natural.value r) ((base : ℝ) ^ 15 * Real.exp (Fraction.value x)) ⦄ := by
  have hu := usize_large
  have h0 := Fraction.nonneg x
  unfold Watch.enclosures.exponential
  step as ⟨p, hp⟩
  step as ⟨i, hi⟩
  step as ⟨h, hh⟩
  have hh100 : h.val ≤ 100 := by omega
  have hh23 : 23 ≤ h.val := by omega
  step with Watch.clone_spec watch hx.above (by omega) as ⟨n, hn⟩
  subst hn
  step with power_of_two_spec_monitored watch h (by omega) as ⟨t, ht, htv⟩
  have htl : LimbsWithin 4 t := LimbsWithin.of_lt ht (by rw [htv]; exact two_pow_lt (by omega))
  step with Watch.multiply_spec watch hx.below htl (by omega) as ⟨m, hm, hmv⟩
  have hok : Fraction.Ok (l + 4) ⟨x.above, m⟩ := ⟨hx.above.mono (by omega), hm, by
    simp only [hmv, htv]; exact Nat.mul_pos hx.pos (by positivity)⟩
  have hv : Fraction.value ⟨x.above, m⟩ * 2 ^ h.val = Fraction.value x := by
    have hb : (Natural.value x.below : ℝ) ≠ 0 := by exact_mod_cast hx.pos.ne'
    simp only [Fraction.value, hmv, htv]
    push_cast
    field_simp
  have hv0 := Fraction.nonneg ⟨x.above, m⟩
  have hle2 : Fraction.value ⟨x.above, m⟩ ≤ 2 := by
    have h1 : (2 : ℝ) ^ 23 ≤ 2 ^ h.val := pow_le_pow_right₀ (by norm_num) hh23
    have h2 : Fraction.value ⟨x.above, m⟩ * 2 ^ 23 ≤ 2 ^ 16 := by
      refine le_trans ?_ h15
      rw [← hv]
      gcongr
    norm_num at h2
    linarith
  step with exponential_series_spec_monitored watch hok (precision := p) (by omega) (by omega) hle2
    as ⟨s, hsw, hsu⟩
  step with squared_spec_monitored watch (precision := p) hsw hh100 (by omega) (by omega) (by omega : size.val ≤ 2000)
    hv0 (by rw [hv]; exact hexp) hsu as ⟨q, hq, hqu⟩
  rw [hv] at hqu
  step as ⟨j, hj⟩
  have full : LimbsWithin (p.val + size.val + 1) q := by
    refine LimbsWithin.of_lt hq ?_
    have hbound := hqu.le.trans (mul_le_mul_of_nonneg_left hexp (base_pow_pos p.val).le)
    rw [← pow_add] at hbound
    have le : Natural.value q ≤ base ^ (p.val + size.val) := by exact_mod_cast hbound
    exact le.trans_lt (Nat.pow_lt_pow_right (by decide) (by omega))
  step with Watch.without_spec watch q j (full.length.trans (by omega)) as ⟨r, hr, hrv⟩
  have hund := under_div (Natural.value q) (base ^ j.val) (pow_base_pos _)
  rw [← hrv] at hund
  push_cast at hund
  have hB := base_pow_pos j.val
  have hpj : (base : ℝ) ^ p.val = (base : ℝ) ^ 15 * (base : ℝ) ^ j.val := by
    rw [← pow_add]; congr 1; omega
  have hjs : (base : ℝ) ^ j.val = (base : ℝ) ^ size.val * (base : ℝ) ^ 3 := by
    rw [hj, pow_add]
  have e1 : (base : ℝ) ^ p.val * Real.exp (Fraction.value x) / (base : ℝ) ^ j.val =
      (base : ℝ) ^ 15 * Real.exp (Fraction.value x) := by
    rw [hpj]; field_simp
  have hres : Under (2 ^ 25) (Natural.value r)
      ((base : ℝ) ^ 15 * Real.exp (Fraction.value x)) := by
    constructor
    · refine hund.le.trans ?_
      rw [← e1]
      exact div_le_div_of_nonneg_right hqu.le hB.le
    · rw [← e1]
      have h1 : (base : ℝ) ^ p.val * Real.exp (Fraction.value x) / (base : ℝ) ^ j.val ≤
          (Natural.value q + (base : ℝ) ^ size.val * 2 ^ 120) / (base : ℝ) ^ j.val :=
        div_le_div_of_nonneg_right hqu.near hB.le
      have h2 : (base : ℝ) ^ size.val * 2 ^ 120 / (base : ℝ) ^ j.val = 2 ^ 24 := by
        have := base_pow_pos size.val
        rw [hjs, mul_div_mul_left _ _ this.ne', base_eq]
        norm_num
      rw [add_div, h2] at h1
      norm_num at h1 ⊢
      linarith [hund.near]
  refine ⟨LimbsWithin.of_lt hr ?_, hres⟩
  have h1 : (Natural.value r : ℝ) ≤ (base : ℝ) ^ (size.val + 15) := by
    refine hres.le.trans ?_
    rw [pow_add, mul_comm]
    exact mul_le_mul_of_nonneg_right hexp (base_pow_pos 15).le
  have h2 : Natural.value r ≤ base ^ (size.val + 15) := by exact_mod_cast h1
  exact lt_of_le_of_lt h2 (Nat.pow_lt_pow_right (by decide) (by omega))

theorem exponential_spec {x : math.enclosures.Fraction} {l : ℕ} {size : Usize}
    (hx : Fraction.Ok l x) (hl : l ≤ 8000) (hs : size.val ≤ 1537)
    (h15 : Fraction.value x ≤ 2 ^ 16)
    (hexp : Real.exp (Fraction.value x) ≤ (base : ℝ) ^ size.val) :
    math.enclosures.exponential x size ⦃ r => LimbsWithin (size.val + 16) r ∧
      Under (2 ^ 25) (Natural.value r) ((base : ℝ) ^ 15 * Real.exp (Fraction.value x)) ⦄ :=
  @exponential_spec_monitored plain x l size hx hl hs h15 hexp

end Lemma.Proofs.Approximate
