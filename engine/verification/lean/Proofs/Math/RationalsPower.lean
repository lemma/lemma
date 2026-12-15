module
public import Proofs.Math.RationalsRound

/-! Rational numbers (`engine/src/core/math/rationals.rs`): the remainder (`modulo`) and the power with an
integer exponent (`power`), of numbers in the small form on machine numbers, and otherwise on
parts. -/

@[expose] public section

open Aeneas Aeneas.Std Result ControlFlow WP

namespace Lemma.Proofs

/-! ### Modulo -/

theorem floored_spec (same : Bool) {r d : math.naturals.Natural} {k : ℕ} (hr : LimbsWithin k r)
    (hd : LimbsWithin k d) (hlt : Natural.value r < Natural.value d) :
    math.rationals.floored same r d ⦃ x => LimbsWithin k x ∧ Natural.value x =
      if same = true ∨ Natural.value r = 0 then Natural.value r
        else Natural.value d - Natural.value r ⦄ := by
  unfold math.rationals.floored
  split_ifs with h1 h2 h2
  · simp only [spec_ok, and_true]; exact hr
  · exact absurd (.inl h1) h2
  · step with is_zero_spec hr.wf as ⟨z, hz⟩
    have hz' : z = true := hz.mpr (by tauto)
    rw [hz']
    simp only [ite_true, spec_ok, and_true]
    exact hr
  · step with is_zero_spec hr.wf as ⟨z, hz⟩
    have hz' : ¬ z = true := fun hx => h2 (.inr (hz.mp hx))
    simp only [hz']
    exact subtract_sized hd hr.wf (by omega)

theorem floored_wide_spec (same : Bool) (r d : math.wide.Wide)
    (hlt : Wide.value r < Wide.value d) :
    math.rationals.floored_wide same r d ⦃ x => Wide.value x =
      if same = true ∨ Wide.value r = 0 then Wide.value r else Wide.value d - Wide.value r ⦄ := by
  unfold math.rationals.floored_wide
  split_ifs with h1 h2 h2
  · simp only [spec_ok]
  · exact absurd (.inl h1) h2
  · step as ⟨z, hz⟩
    have hz' : z = true := hz.mpr (by tauto)
    rw [hz']
    simp only [ite_true, spec_ok]
  · step as ⟨z, hz⟩
    have hz' : ¬ z = true := fun hx => h2 (.inr (hz.mp hx))
    simp only [hz']
    exact wide_subtract_spec d r (by omega)

/-- The remainder that goes with a quotient rounded down, from the remainder of the magnitudes. -/
theorem modulo_value (sa sb : Bool) {N D C X : ℕ} (hd0 : 0 < D) (hc0 : 0 < C)
    (hxv : X = if sa = sb ∨ N % D = 0 then N % D else D - N % D) :
    signed sb ((X : ℚ) / C) = signed sa ((N : ℚ) / C) - signed sb ((D : ℚ) / C) *
      ⌊signed sa ((N : ℚ) / C) / signed sb ((D : ℚ) / C)⌋ := by
  have hcq : (C : ℚ) ≠ 0 := by exact_mod_cast hc0.ne'
  have hdq : (D : ℚ) ≠ 0 := by exact_mod_cast hd0.ne'
  have hab : signed sa ((N : ℚ) / C) / signed sb ((D : ℚ) / C) =
      signed (sa != sb) ((N : ℚ) / D) := by
    cases sa <;> cases sb <;> simp only [bne_self_eq_false, Bool.bne_false,
      Bool.bne_true, Bool.not_false, signed_true, signed_false] <;> field_simp
  have hnd : (N : ℚ) = D * (N / D : ℕ) + (N % D : ℕ) := by
    exact_mod_cast (Nat.div_add_mod _ _).symm
  have hmod := Nat.mod_lt N hd0
  rw [hab]
  by_cases hs : sa = sb
  · have hb : (sa != sb) = false := by simp [hs]
    rw [ite_eq_left (Or.inl hs)] at hxv
    have hr := round_quotient .Down false (a := N) (k := N / D) hd0 (.inr ⟨by simp [Away], rfl⟩)
    simp only [roundBy, signed_false] at hr
    rw [hb, signed_false, ← hr, hs, hnd, hxv]
    cases sb <;> simp only [signed_true, signed_false] <;> field_simp <;> ring
  · have hb : (sa != sb) = true := by simp [hs]
    have ha : sa = !sb := by
      cases hx : sa <;> cases hy : sb <;> simp [hx, hy] at hs ⊢
    by_cases h0 : N % D = 0
    · rw [ite_eq_left (Or.inr h0)] at hxv
      have hr := round_quotient .Down true (a := N) (k := N / D) hd0
        (.inr ⟨by simp [Away, h0], rfl⟩)
      simp only [roundBy, signed_true] at hr
      rw [hb, signed_true, ← hr, ha, hnd, hxv, h0]
      cases sb <;> simp only [Bool.not_true, Bool.not_false, signed_true, signed_false,
        Nat.cast_zero] <;> field_simp <;> ring
    · rw [ite_eq_right (by tauto)] at hxv
      have hr := round_quotient .Down true (a := N) (k := N / D + 1) hd0
        (.inl ⟨by simp [Away, h0], rfl⟩)
      simp only [roundBy, signed_true] at hr
      rw [hb, signed_true, ← hr, ha, hnd, hxv, Nat.cast_sub (by omega)]
      cases sb <;> simp only [Bool.not_true, Bool.not_false, signed_true, signed_false,
        Nat.cast_add, Nat.cast_one] <;> field_simp <;> ring

theorem modulo_parts_spec {a b : math.rationals.Parts} (ha : Parts.Operand a)
    (hb : Parts.Operand b) (hz : Parts.value b ≠ 0) :
    math.rationals.modulo_parts a b ⦃ e => Exactly
      (Parts.value a - Parts.value b * ⌊Parts.value a / Parts.value b⌋) e ⦄ := by
  unfold math.rationals.modulo_parts
  have hbn : 0 < Natural.value b.numerator :=
    Nat.pos_of_ne_zero fun h => hz (hb.wf.zero_iff.mpr h)
  step with multiply_sized hb.numerator ha.denominator (by omega) as ⟨d, hd, hdv⟩
  have hd0 : 0 < Natural.value d := by rw [hdv]; exact Nat.mul_pos hbn ha.wf.pos
  step with multiply_sized ha.numerator hb.denominator (by omega) as ⟨n, hn, hnv⟩
  step with divide_sized hn hd.wf hd0 (by omega) as ⟨q, _, hr, _, hrv⟩
  have hlt : Natural.value q.remainder < Natural.value d := by
    rw [hrv]; exact Nat.mod_lt _ hd0
  step with floored_spec (decide (a.negative = b.negative)) hr hd hlt as ⟨x, hx, hxv⟩
  step with multiply_sized ha.denominator hb.denominator (by omega) as ⟨c, hc, hcv⟩
  have hc0 : 0 < Natural.value c := by rw [hcv]; exact Nat.mul_pos ha.wf.pos hb.wf.pos
  step with ratio_spec b.negative hx hc hc0 (by omega) as ⟨r, hrw, hrvv⟩
  apply within_exactly hrw
  have hav : Parts.value a = signed a.negative ((Natural.value n : ℚ) / Natural.value c) := by
    have h2 : (Natural.value b.denominator : ℚ) ≠ 0 := by exact_mod_cast hb.wf.pos.ne'
    rw [Parts.value, hnv, hcv]
    push_cast
    rw [mul_div_mul_right _ _ h2]
  have hbv : Parts.value b = signed b.negative ((Natural.value d : ℚ) / Natural.value c) := by
    have h2 : (Natural.value a.denominator : ℚ) ≠ 0 := by exact_mod_cast ha.wf.pos.ne'
    rw [Parts.value, hdv, hcv]
    push_cast
    rw [mul_comm (Natural.value a.denominator : ℚ), mul_div_mul_right _ _ h2]
  rw [hrv] at hxv
  rw [hrvv, hav, hbv]
  exact modulo_value a.negative b.negative hd0 hc0 (by simpa using hxv)

theorem i128_same (x y : I128) :
    decide ((x < 0#i128) = (y < 0#i128)) = decide (decide (x.val < 0) = decide (y.val < 0)) := by
  have hx : (x < 0#i128) = (x.val < 0) := propext ⟨fun _ => by scalar_tac, fun _ => by scalar_tac⟩
  have hy : (y < 0#i128) = (y.val < 0) := propext ⟨fun _ => by scalar_tac, fun _ => by scalar_tac⟩
  simp only [hx, hy]
  by_cases a : x.val < 0 <;> by_cases b : y.val < 0 <;> simp [a, b]

/-- `modulo` gives exactly `a - b * ⌊a / b⌋`, or that it is beyond the limit. -/
@[step]
theorem modulo_spec {a b : math.rationals.Rational} (ha : Operand a) (hb : Operand b)
    (hz : Rational.value b ≠ 0) : math.rationals.modulo a b ⦃ e => Exactly
      (Rational.value a - Rational.value b * ⌊Rational.value a / Rational.value b⌋) e ⦄ := by
  have general : (do
      let p ← math.rationals.parts a
      let p1 ← math.rationals.parts b
      math.rationals.modulo_parts p p1) ⦃ e => Exactly
        (Rational.value a - Rational.value b * ⌊Rational.value a / Rational.value b⌋) e ⦄ := by
    step with parts_operand ha as ⟨p, hp, hpo, hpv⟩
    step with parts_operand hb as ⟨q, hq, hqo, hqv⟩
    rw [← hpv, ← hqv]
    rw [← hqv] at hz
    exact modulo_parts_spec hp hq hz
  unfold math.rationals.modulo
  cases a with
  | Small x =>
    cases b with
    | Small y =>
      have hx : Small.Wf x := ha.wf
      have hy : Small.Wf y := hb.wf
      have hyn : 0 < Small.num y := by
        have := hb.wf.zero_iff
        simp only [Rational.numeratorOf] at this
        exact Nat.pos_of_ne_zero fun h => hz (this.mpr h)
      simp only
      step with cross_spec hy hx as ⟨dv, hdv⟩
      step with cross_spec hx hy as ⟨w, hw⟩
      have hd0 : 0 < Wide.value dv := by rw [hdv]; exact Nat.mul_pos hyn hx.den_pos
      have hdl : Wide.value dv < 2 ^ 255 := by
        have := lt_254 hy.num_lt hx.den_lt; rw [hdv]; omega
      step with wide_divide_spec w dv hd0 hdl as ⟨q, _, hrv⟩
      have hlt : Wide.value q.remainder < Wide.value dv := by
        rw [hrv]; exact Nat.mod_lt _ hd0
      step with floored_wide_spec _ q.remainder dv hlt as ⟨x1, hx1⟩
      step with denominators_spec hx hy as ⟨w2, hw2⟩
      have hc0 : 0 < Wide.value w2 := by rw [hw2]; exact Nat.mul_pos hx.den_pos hy.den_pos
      have hcl : Wide.value w2 < 2 ^ 255 := by
        have := lt_254 hx.den_lt hy.den_lt; rw [hw2]; omega
      step with ratio_wide_spec _ x1 w2 hc0 hcl as ⟨r, hr, hrvv⟩
      apply within_exactly hr
      have hdx : (Small.den x : ℚ) ≠ 0 := by exact_mod_cast hx.den_pos.ne'
      have hdy : (Small.den y : ℚ) ≠ 0 := by exact_mod_cast hy.den_pos.ne'
      have hav : Small.value x = signed (Small.sign x)
          ((Wide.value w : ℚ) / Wide.value w2) := by
        rw [hx.value, hw, hw2]
        push_cast
        rw [mul_div_mul_right _ _ hdy]
      have hbv : Small.value y = signed (Small.sign y)
          ((Wide.value dv : ℚ) / Wide.value w2) := by
        rw [hy.value, hdv, hw2]
        push_cast
        rw [mul_comm (Small.den x : ℚ), mul_div_mul_right _ _ hdx]
      rw [hrv, i128_same] at hx1
      have hrv' : Rational.value r = signed (Small.sign y)
          ((Wide.value x1 : ℚ) / Wide.value w2) := by
        unfold Small.sign; rw [← i128_negative]; exact hrvv
      rw [hrv', Rational.value, Rational.value, hav, hbv]
      exact modulo_value (Small.sign x) (Small.sign y) hd0 hc0 (by simpa [Small.sign] using hx1)
    | Large y => exact general
  | Large x => exact general

/-! ### Power -/

theorem signed_pow (s : Bool) (x : ℚ) (k : ℕ) :
    signed s x ^ k = signed (s && decide (k % 2 = 1)) (x ^ k) := by
  cases s with
  | false => simp
  | true =>
    simp only [signed_true, Bool.true_and]
    rcases Nat.even_or_odd k with h | h
    · rw [h.neg_pow, decide_eq_false (by rw [Nat.even_iff.mp h]; decide), signed_false]
    · rw [h.neg_pow, decide_eq_true (Nat.odd_iff.mp h), signed_true]

theorem power_is_negative_spec (a e : math.rationals.Parts) :
    math.rationals.power_is_negative a e ⦃ r =>
      r = (a.negative && decide (Natural.value e.numerator % 2 = 1)) ⦄ := by
  unfold math.rationals.power_is_negative
  split_ifs with h
  · step as ⟨b, hb⟩
    have hb : b = true ↔ Natural.value e.numerator % 2 = 1 := by simpa using hb
    rw [h, Bool.true_and, Bool.eq_iff_iff, hb, decide_eq_true_eq]
  · simp [h]

theorem power_of_spec (s : Bool) {n d : ℕ} {a b : Option math.naturals.Natural} (ha : Limited n a)
    (hb : Limited d b) (hd : 0 < d) (h : Nat.Coprime n d) :
    math.rationals.power_of s a b ⦃ e => Exactly (signed s ((n : ℚ) / d)) e ⦄ := by
  unfold math.rationals.power_of
  have hf := fits_signed s hd h
  cases a with
  | none =>
    simp only [spec_ok, Exactly, hf]
    simp only [Limited] at ha
    omega
  | some x =>
    obtain ⟨hx, hxv, hxl⟩ := ha
    cases b with
    | none =>
      simp only [spec_ok, Exactly, hf]
      simp only [Limited] at hb
      omega
    | some y =>
      obtain ⟨hy, hyv, hyl⟩ := hb
      simp only
      step with lowest_spec s hx hy (by rw [hyv]; exact hd) (by rw [hxv, hyv]; exact h)
        as ⟨r, hr, hrv⟩
      rw [hxv, hyv] at hrv
      exact ⟨hr, hrv, hf.mpr ⟨hxl, hyl⟩⟩

/-- The power of parts to parts that are an integer. -/
theorem power_parts_spec {a e : math.rationals.Parts} (ha : Parts.Operand a)
    (he : Parts.Operand e) {k : ℤ} (hk : Parts.value e = k) (hz : Parts.value a ≠ 0 ∨ 0 ≤ k) :
    math.rationals.power_parts a e ⦃ x => Exactly (Parts.value a ^ k) x ⦄ := by
  unfold math.rationals.power_parts
  have haf := ha.wf.fits_iff.mp ha.fits
  have hef := he.wf.fits_iff.mp he.fits
  step with power_natural_spec ha.wf.numerator he.wf.numerator haf.1 hef.1 as ⟨u, hu⟩
  step with power_natural_spec ha.wf.denominator he.wf.numerator haf.2 hef.1 as ⟨v, hv⟩
  step with power_is_negative_spec a e as ⟨s, hs⟩
  have hkn : k = if e.negative then -(Natural.value e.numerator : ℤ)
      else Natural.value e.numerator := by
    rw [← he.wf.num, hk, Rat.num_intCast]
  have hcop : Nat.Coprime (Natural.value a.numerator ^ Natural.value e.numerator)
      (Natural.value a.denominator ^ Natural.value e.numerator) :=
    Nat.Coprime.pow _ _ ha.wf.coprime
  have hpow : Parts.value a ^ Natural.value e.numerator = signed s
      (((Natural.value a.numerator ^ Natural.value e.numerator : ℕ) : ℚ) /
        ((Natural.value a.denominator ^ Natural.value e.numerator : ℕ) : ℚ)) := by
    rw [Parts.value, signed_pow, ← hs, div_pow]
    push_cast
    rfl
  split_ifs with h
  · rw [h, ite_eq_left rfl] at hkn
    have hez := he.wf.sign h
    have hna : 0 < Natural.value a.numerator := by
      refine Nat.pos_of_ne_zero fun h0 => ?_
      rcases hz with hz | hz
      · exact hz (ha.wf.zero_iff.mpr h0)
      · omega
    have hval : Parts.value a ^ k = signed s
        (((Natural.value a.denominator ^ Natural.value e.numerator : ℕ) : ℚ) /
          ((Natural.value a.numerator ^ Natural.value e.numerator : ℕ) : ℚ)) := by
      rw [hkn, zpow_neg, zpow_natCast, hpow]
      cases s
      · rw [signed_false, signed_false, inv_div]
      · rw [signed_true, signed_true, inv_neg, inv_div]
    rw [hval]
    exact power_of_spec s hv hu (Nat.pow_pos hna) hcop.symm
  · rw [ite_eq_right h] at hkn
    rw [hkn, zpow_natCast, hpow]
    exact power_of_spec s hu hv (Nat.pow_pos ha.wf.pos) hcop

theorem times_spec (a b : Option U128) :
    math.rationals.times a b ⦃ o => ∀ v, o = some v →
      ∃ x y, a = some x ∧ b = some y ∧ v.val = x.val * y.val ⦄ := by
  unfold math.rationals.times
  cases a with
  | none => simp
  | some x =>
    cases b with
    | none => simp
    | some y =>
      simp only [spec_ok]
      intro v hv
      have h := U128.checked_mul_bv_spec x y
      rw [hv] at h
      exact ⟨x, y, rfl, rfl, h.2.1⟩

/-- A power of machine numbers, when it is below `2^128`. -/
theorem power_u128_spec (b e : U128) :
    math.rationals.power_u128 b e ⦃ o => ∀ v, o = some v → v.val = b.val ^ e.val ⦄ := by
  unfold math.rationals.power_u128 math.rationals.power_u128_loop
  apply loop.spec_decr_nat
    (measure := fun (p : Option U128 × Option U128 × U128) => p.2.2.val)
    (inv := fun p => ∃ i : ℕ, p.2.2.val = e.val / 2 ^ i ∧
      (∀ r, p.1 = some r → r.val = b.val ^ (e.val % 2 ^ i)) ∧
      (0 < p.2.2.val → ∀ s, p.2.1 = some s → s.val = b.val ^ (2 ^ i)))
  · rintro ⟨res, sq, rest⟩ ⟨i, hrest, hres, hsq⟩
    simp only at hrest hres hsq ⊢
    unfold math.rationals.power_u128_loop.body
    split_ifs with hpos
    · have hp : 0 < rest.val := by scalar_tac
      step as ⟨bit, hbit⟩
      have hmod : e.val % 2 ^ (i + 1) = e.val % 2 ^ i + 2 ^ i * (rest.val % 2) := by
        rw [Nat.mod_pow_succ, hrest]
      have hres1 : (if bit = 1#u128 then math.rationals.times res sq else ok res) ⦃ r1 =>
          ∀ r, r1 = some r → r.val = b.val ^ (e.val % 2 ^ (i + 1)) ⦄ := by
        split_ifs with hb
        · have hb1 : rest.val % 2 = 1 := by rw [← hbit, hb]; rfl
          refine spec_mono (times_spec res sq) fun o ho r hr => ?_
          obtain ⟨x, y, hx, hy, hv⟩ := ho r hr
          rw [hv, hres x hx, hsq hp y hy, hmod, hb1, mul_one, pow_add]
        · have hb0 : rest.val % 2 = 0 := by
            have : bit.val ≠ 1 := fun h1 => hb (UScalar.eq_of_val_eq (by rw [h1]; rfl))
            omega
          simp only [spec_ok]
          intro r hr
          rw [hres r hr, hmod, hb0, mul_zero, add_zero]
      step with hres1 as ⟨res1, hres1'⟩
      step as ⟨rest1, hrest1⟩
      have hr1 : rest1.val = e.val / 2 ^ (i + 1) := by
        rw [hrest1, hrest, pow_succ, Nat.div_div_eq_div_mul]
      have hlt : rest1.val < rest.val := by rw [hrest1]; omega
      split_ifs with hpos1
      · step with times_spec sq sq as ⟨sq1, hsq1⟩
        refine ⟨⟨i + 1, hr1, hres1', fun _ s hs => ?_⟩, hlt⟩
        obtain ⟨x, y, hx, hy, hv⟩ := hsq1 s hs
        rw [hv, hsq hp x hx, hsq hp y hy, ← pow_add, pow_succ, mul_two]
      · simp only [spec_ok]
        exact ⟨⟨i + 1, hr1, hres1', fun h => absurd h (by scalar_tac)⟩, hlt⟩
    · have h0 : rest.val = 0 := by scalar_tac
      simp only [spec_ok]
      intro r hr
      rw [hres r hr]
      congr 1
      rw [h0] at hrest
      refine Nat.mod_eq_of_lt ?_
      by_contra hc
      have := Nat.div_pos (Nat.le_of_not_lt hc) (Nat.pow_pos (n := i) (by norm_num : 0 < 2))
      omega
  · refine ⟨0, by simp, ?_, ?_⟩
    · intro r hr
      simp only [Option.some.injEq] at hr
      rw [← hr, pow_zero, Nat.mod_one, pow_zero]
      rfl
    · intro _ s hs
      simp only [Option.some.injEq] at hs
      rw [← hs]
      simp

/-- The power of a number in the small form to an integer in the small form, when its numerator
and its denominator are below `2^128`. -/
theorem power_small_spec {x y : math.rationals.Small} (hx : Small.Wf x) (hy : Small.Wf y) {k : ℤ}
    (hk : Small.value y = k) (hz : Small.value x ≠ 0 ∨ 0 ≤ k) :
    math.rationals.power_small x y ⦃ o => ∀ r, o = some r → Rational.Wf r ∧
      Rational.value r = Small.value x ^ k ⦄ := by
  unfold math.rationals.power_small
  step with magnitude_of_spec y.numerator hy.numerator as ⟨K, hK⟩
  step with magnitude_of_spec x.numerator hx.numerator as ⟨i, hi⟩
  step with power_u128_spec i K as ⟨o, ho⟩
  cases o with
  | none => simp
  | some above =>
    have hab := ho above rfl
    have hd := hcast_u128 x.denominator (by have := hx.pos; omega)
    have hdv : (IScalar.hcast .U128 x.denominator).val = Small.den x := by
      unfold Small.den; omega
    simp only [lift, bind_ok]
    step with power_u128_spec _ K as ⟨o1, ho1⟩
    cases o1 with
    | none => simp
    | some below =>
      have hbe := ho1 below rfl
      rw [hdv] at hbe
      rw [hi] at hab
      change above.val = Small.num x ^ K.val at hab
      have hneg : (if x.numerator < 0#i128 then (do
            let i2 ← K % 2#u128
            ok (decide (i2 = 1#u128)))
          else ok false) ⦃ s => s = (Small.sign x && decide (K.val % 2 = 1)) ⦄ := by
        split_ifs with hn
        · have hs : Small.sign x = true := by
            unfold Small.sign; simp only [decide_eq_true_eq]; scalar_tac
          step as ⟨i2, hi2⟩
          rw [hs, Bool.true_and]
          apply decide_eq_decide.mpr
          constructor
          · intro h; rw [h] at hi2; simp at hi2; omega
          · intro h; exact UScalar.eq_of_val_eq (by rw [hi2, h]; rfl)
        · have hs : Small.sign x = false := by
            unfold Small.sign; simp only [decide_eq_false_iff_not]; scalar_tac
          simp only [spec_ok, hs, Bool.false_and]
      step with hneg as ⟨s, hs⟩
      have hkn : k = if Small.sign y then -(K.val : ℤ) else K.val := by
        have hn := (show Rational.Wf (.Small y) from hy).num
        rw [show Rational.value (.Small y) = Small.value y from rfl, hk, Rat.num_intCast] at hn
        rw [hn, hK]
        rfl
      have hcop : Nat.Coprime (Small.num x ^ K.val) (Small.den x ^ K.val) :=
        Nat.Coprime.pow _ _ hx.coprime
      have hpow : Small.value x ^ K.val = signed s
          (((Small.num x ^ K.val : ℕ) : ℚ) / ((Small.den x ^ K.val : ℕ) : ℚ)) := by
        rw [hx.value, signed_pow, ← hs, div_pow]
        push_cast
        rfl
      split_ifs with he
      · have hsy : Small.sign y = true := by
          unfold Small.sign; simp only [decide_eq_true_eq]; scalar_tac
        rw [hsy, ite_eq_left rfl] at hkn
        have hK0 : 0 < K.val := by rw [hK]; unfold Small.sign at hsy; simp at hsy; omega
        have hna : 0 < Small.num x := by
          refine Nat.pos_of_ne_zero fun h0 => ?_
          rcases hz with hz | hz
          · apply hz
            rw [hx.value, h0]
            simp
          · omega
        step as ⟨w, hw⟩
        step as ⟨w1, hw1⟩
        rw [hbe] at hw
        rw [hab] at hw1
        have hw1p : 0 < Wide.value w1 := by rw [hw1]; exact Nat.pow_pos hna
        step with lowest_wide_spec s w w1 hw1p (by rw [hw, hw1]; exact hcop.symm) as ⟨r, hr, hrv⟩
        rintro r' hr'
        simp only [Option.some.injEq] at hr'
        subst hr'
        refine ⟨hr, ?_⟩
        rw [hrv, hw, hw1, hkn, zpow_neg, zpow_natCast, hpow]
        cases s
        · rw [signed_false, signed_false, inv_div]
        · rw [signed_true, signed_true, inv_neg, inv_div]
      · have hsy : Small.sign y = false := by
          unfold Small.sign; simp only [decide_eq_false_iff_not]; scalar_tac
        rw [hsy] at hkn
        simp only [Bool.false_eq_true, ite_false] at hkn
        step as ⟨w, hw⟩
        step as ⟨w1, hw1⟩
        rw [hab] at hw
        rw [hbe] at hw1
        have hw1p : 0 < Wide.value w1 := by rw [hw1]; exact Nat.pow_pos hx.den_pos
        step with lowest_wide_spec s w w1 hw1p (by rw [hw, hw1]; exact hcop) as ⟨r, hr, hrv⟩
        rintro r' hr'
        simp only [Option.some.injEq] at hr'
        subst hr'
        refine ⟨hr, ?_⟩
        rw [hrv, hw, hw1, hkn, zpow_natCast, hpow]

/-- `power` gives the exact power, or that it is beyond the limit. -/
@[step]
theorem power_spec {a e : math.rationals.Rational} (ha : Operand a) (he : Operand e) {k : ℤ}
    (hk : Rational.value e = k) (hz : Rational.value a ≠ 0 ∨ 0 ≤ k) :
    math.rationals.power a e ⦃ x => Exactly (Rational.value a ^ k) x ⦄ := by
  have general : (do
      let p ← math.rationals.parts a
      let p1 ← math.rationals.parts e
      math.rationals.power_parts p p1) ⦃ x => Exactly (Rational.value a ^ k) x ⦄ := by
    step with parts_operand ha as ⟨p, hp, hpo, hpv⟩
    step with parts_operand he as ⟨q, hq, hqo, hqv⟩
    rw [← hpv]
    rw [← hpv] at hz
    rw [← hqv] at hk
    exact power_parts_spec hp hq hk hz
  unfold math.rationals.power
  cases a with
  | Small x =>
    cases e with
    | Small y =>
      simp only
      step with power_small_spec (show Small.Wf x from ha.wf) (show Small.Wf y from he.wf) hk hz
        as ⟨o, ho⟩
      cases o with
      | none => exact general
      | some r =>
        obtain ⟨hr, hrv⟩ := ho r rfl
        exact within_exactly hr hrv
    | Large y => exact general
  | Large x => exact general

end Lemma.Proofs
