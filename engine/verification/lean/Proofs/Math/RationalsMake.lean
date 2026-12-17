module
public import Proofs.Math.RationalsForms

/-! Rational numbers (`engine/src/core/math/rationals.rs`): the functions that make a number in its one
representation (`small_of`, `lowest`, `lowest_wide`, `ratio`, `ratio_wide`, `whole`, `zero`, `one`,
`from_i64`), its parts (`parts`), and the functions of one number (`fits`, `within`, `is_zero`,
`is_negative`, `is_integer`, `negate`, `absolute`). -/

@[expose] public section

open Aeneas Aeneas.Std Result ControlFlow WP

namespace Lemma.Proofs

/-! ### Machine numbers -/

theorem smallBound_eq : smallBound = 2 ^ 127 := rfl

/-- A number below `2^127` as a signed machine number. -/
theorem hcast_i128 (x : U128) (h : x.val < smallBound) : (UScalar.hcast .I128 x).val = x.val := by
  rw [UScalar.hcast_val_eq, smallBound_eq] at *
  have hx : (x.val : ℤ) < 2 ^ 127 := by exact_mod_cast h
  simp only [IScalarTy.numBits, Int.bmod]
  split_ifs <;> omega

/-- A number that is not below zero as an unsigned machine number. -/
theorem hcast_u128 (x : I128) (h : 0 ≤ x.val) : ((IScalar.hcast .U128 x).val : ℤ) = x.val := by
  rw [IScalar.hcast_val_eq]
  have := x.hmax
  simp only [UScalarTy.numBits, IScalarTy.numBits] at *
  omega

@[step]
theorem magnitude_of_spec (n : I128) (h : n.val.natAbs < smallBound) :
    math.rationals.magnitude_of n ⦃ r => r.val = n.val.natAbs ⦄ := by
  unfold math.rationals.magnitude_of
  rw [smallBound_eq] at h
  split_ifs with hn
  · have hn' : n.val < 0 := by scalar_tac
    step as ⟨i, hi⟩
    have h1 := hcast_u128 i (by omega)
    omega
  · have hn' : 0 ≤ n.val := by scalar_tac
    have h1 := hcast_u128 n hn'
    simp only [spec_ok]
    omega

/-! ### Making a number -/

theorem small_of_spec (s : Bool) (n d : U128) (hn : n.val < smallBound) (hd : d.val < smallBound)
    (h0 : 0 < d.val) (hc : Nat.Coprime n.val d.val) :
    math.rationals.small_of s n d ⦃ r => Rational.Wf r ∧
      Rational.value r = signed s ((n.val : ℚ) / d.val) ⦄ := by
  unfold math.rationals.small_of
  have hn' := hcast_i128 n hn
  have hd' := hcast_i128 d hd
  simp only [lift, bind_ok]
  rw [smallBound_eq] at hn hd
  cases s with
  | true =>
    simp only [ite_true]
    step as ⟨i, hi⟩
    refine ⟨⟨by simp only; omega, by simp only [smallBound_eq]; omega,
      by simp only [smallBound_eq]; omega, ?_⟩, ?_⟩
    · simp only [hi, hn', hd']
      simpa using hc
    · simp only [Rational.value, Small.value, hi, hn', hd', signed_true]
      push_cast
      ring
  | false =>
    simp only [Bool.false_eq_true, ite_false, bind_ok, spec_ok]
    refine ⟨⟨by simp only; omega, by simp only [smallBound_eq]; omega,
      by simp only [smallBound_eq]; omega, ?_⟩, ?_⟩
    · simp only [hn', hd']
      simpa using hc
    · simp only [Rational.value, Small.value, hn', hd', signed_false]
      push_cast
      rfl

theorem length_of_small {n : math.naturals.Natural} (hn : Natural.Wf n)
    (h : Natural.value n < smallBound) : n.limbs.val.length ≤ 4 := by
  rw [Natural.length_iff hn, base_eq]
  rw [smallBound_eq] at h
  omega

/-- Parts that do not fit the small form, in lowest terms, are a number in the large form. -/
theorem large_wf (s : Bool) {n d : math.naturals.Natural} (hn : Natural.Wf n) (hd : Natural.Wf d)
    (h0 : 0 < Natural.value d) (hc : Nat.Coprime (Natural.value n) (Natural.value d))
    (hl : ¬ (Natural.value n < smallBound ∧ Natural.value d < smallBound)) :
    Rational.Wf (.Large { negative := s, numerator := n, denominator := d }) := by
  refine ⟨⟨hn, hd, h0, hc, fun _ hz => hl ?_⟩, hl⟩
  rw [hz] at hc ⊢
  rw [Nat.coprime_zero_left] at hc
  rw [hc, smallBound_eq]
  norm_num

theorem lowest_spec (s : Bool) {n d : math.naturals.Natural} (hn : Natural.Wf n) (hd : Natural.Wf d)
    (h0 : 0 < Natural.value d) (hc : Nat.Coprime (Natural.value n) (Natural.value d)) :
    math.rationals.lowest s n d ⦃ r => Rational.Wf r ∧
      Rational.value r = signed s ((Natural.value n : ℚ) / Natural.value d) ⦄ := by
  unfold math.rationals.lowest
  step with below_top_spec hn as ⟨b, hb⟩
  split_ifs with h
  · step with below_top_spec hd as ⟨b1, hb1⟩
    split_ifs with h1
    · have hl : Natural.value n < smallBound := hb.mp h
      have hl1 : Natural.value d < smallBound := hb1.mp h1
      step with to_u128_spec n (length_of_small hn hl) as ⟨x, hx⟩
      step with to_u128_spec d (length_of_small hd hl1) as ⟨y, hy⟩
      rw [← hx] at hc hl
      rw [← hy] at hc h0 hl1
      rw [← hx, ← hy]
      exact small_of_spec s x y hl hl1 h0 hc
    · simp only [spec_ok]
      exact ⟨large_wf s hn hd h0 hc fun hx => h1 (hb1.mpr hx.2), rfl⟩
  · simp only [spec_ok]
    exact ⟨large_wf s hn hd h0 hc fun hx => h (hb.mpr hx.1), rfl⟩

@[step]
theorem natural_of_spec (a : math.wide.Wide) :
    math.rationals.natural_of a ⦃ r => Natural.Wf r ∧ Natural.value r = Wide.value a ⦄ := by
  unfold math.rationals.natural_of
  have := usize_large
  have hl := u128_lt a.low
  have hh := u128_lt a.high
  step with from_u128_spec as ⟨n, hn, hnv⟩
  step with from_u128_spec as ⟨n1, hn1, hn1v⟩
  step with unit_spec 4#usize (by simp) as ⟨u, hu, huv⟩
  have hb4 : base ^ 4 = 2 ^ 128 := by rw [base_eq]; norm_num
  have hl1 : n1.limbs.val.length ≤ 4 := by
    rw [Natural.length_iff hn1, hb4, hn1v]; exact hh
  have hlu : u.limbs.val.length ≤ 5 := by
    rw [Natural.length_iff hu, huv]; exact Nat.pow_lt_pow_right (by decide) (by simp)
  step with multiply_natural_spec n1 u (by omega) as ⟨m, hm, hmv⟩
  have hln : n.limbs.val.length ≤ 4 := by
    rw [Natural.length_iff hn, hb4, hnv]; exact hl
  have hlm : m.limbs.val.length ≤ 8 := by
    rw [Natural.length_iff hm, hmv, hn1v, huv, show (8 : ℕ) = 4 + 4 by rfl, pow_add]
    exact Nat.mul_lt_mul_of_pos_right (by rw [hb4]; exact hh) (pow_base_pos 4)
  step with add_natural_spec n m (by omega) (by omega) as ⟨r, hr, hrv⟩
  refine ⟨hr, ?_⟩
  rw [hrv, hmv, hnv, hn1v, huv, hb4, Wide.value]
  ring

theorem wide_low {a : math.wide.Wide} (h : Wide.value a < 2 ^ 128) : a.low.val = Wide.value a := by
  unfold Wide.value at *
  have : a.high.val = 0 := by
    by_contra hc
    have : 2 ^ 128 ≤ a.high.val * 2 ^ 128 := Nat.le_mul_of_pos_left _ (by omega)
    omega
  rw [this]
  simp

theorem lowest_wide_spec (s : Bool) (n d : math.wide.Wide) (h0 : 0 < Wide.value d)
    (hc : Nat.Coprime (Wide.value n) (Wide.value d)) :
    math.rationals.lowest_wide s n d ⦃ r => Rational.Wf r ∧
      Rational.value r = signed s ((Wide.value n : ℚ) / Wide.value d) ⦄ := by
  unfold math.rationals.lowest_wide
  have large : ¬ (Wide.value n < smallBound ∧ Wide.value d < smallBound) →
      (do
        let x ← math.rationals.natural_of n
        let y ← math.rationals.natural_of d
        ok (math.rationals.Rational.Large { negative := s, numerator := x, denominator := y }))
        ⦃ r => Rational.Wf r ∧ Rational.value r = signed s ((Wide.value n : ℚ) / Wide.value d) ⦄ := by
    intro hl
    step as ⟨x, hx, hxv⟩
    step as ⟨y, hy, hyv⟩
    rw [← hxv] at hc hl
    rw [← hyv] at hc h0 hl
    rw [← hxv, ← hyv]
    exact ⟨large_wf s hx hy h0 hc hl, rfl⟩
  step as ⟨b, hb⟩
  split_ifs with h
  · step as ⟨b1, hb1⟩
    split_ifs with h1
    · have hl : Wide.value n < 2 ^ 127 := hb.mp h
      have hl1 : Wide.value d < 2 ^ 127 := hb1.mp h1
      have e1 := wide_low (a := n) (by omega)
      have e2 := wide_low (a := d) (by omega)
      rw [← e1] at hc hl
      rw [← e2] at hc h0 hl1
      rw [← e1, ← e2]
      exact small_of_spec s n.low d.low hl hl1 h0 hc
    · exact large fun hx => h1 (hb1.mpr hx.2)
  · exact large fun hx => h (hb.mpr hx.1)

theorem ratio_spec (s : Bool) {n d : math.naturals.Natural} {k : ℕ} (hn : LimbsWithin k n) (hd : LimbsWithin k d)
    (h0 : 0 < Natural.value d) (hk : k ≤ 50000001) :
    math.rationals.ratio s n d ⦃ r => Rational.Wf r ∧
      Rational.value r = signed s ((Natural.value n : ℚ) / Natural.value d) ⦄ := by
  unfold math.rationals.ratio
  have : 50000002 < Usize.max := by scalar_tac
  have h1 := hn.length
  have h2 := hd.length
  step with gcd_spec hn.wf hd.wf (by omega) (by omega) as ⟨g, hg, hgv⟩
  step with is_one_spec hg as ⟨b, hb⟩
  split_ifs with h
  · exact lowest_spec s hn.wf hd.wf h0 (by rw [Nat.Coprime, ← hgv]; exact hb.mp h)
  · have hg0 : 0 < Natural.value g := by rw [hgv]; exact Nat.gcd_pos_of_pos_right _ h0
    step with divide_sized hn hg hg0 hk as ⟨q, hq, _, hqv, _⟩
    step with divide_sized hd hg hg0 hk as ⟨q', hq', _, hqv', _⟩
    have hdn : Natural.value g ∣ Natural.value n := by rw [hgv]; exact Nat.gcd_dvd_left _ _
    have hdd : Natural.value g ∣ Natural.value d := by rw [hgv]; exact Nat.gcd_dvd_right _ _
    have hp : 0 < Natural.value q'.quotient := by
      rw [hqv']; exact Nat.div_pos (Nat.le_of_dvd h0 hdd) hg0
    have hc : Nat.Coprime (Natural.value q.quotient) (Natural.value q'.quotient) := by
      rw [hqv, hqv', hgv]
      exact Nat.coprime_div_gcd_div_gcd (by rw [← hgv]; exact hg0)
    have hl := lowest_spec s hq.wf hq'.wf hp hc
    have hgq : (Natural.value g : ℚ) ≠ 0 := by exact_mod_cast hg0.ne'
    have he : (Natural.value q.quotient : ℚ) / Natural.value q'.quotient =
        (Natural.value n : ℚ) / Natural.value d := by
      rw [hqv, hqv', Nat.cast_div hdn hgq, Nat.cast_div hdd hgq, div_div_div_cancel_right₀ hgq]
    rw [he] at hl
    exact hl

theorem ratio_wide_spec (s : Bool) (n d : math.wide.Wide) (h0 : 0 < Wide.value d)
    (hd : Wide.value d < 2 ^ 255) :
    math.rationals.ratio_wide s n d ⦃ r => Rational.Wf r ∧
      Rational.value r = signed s ((Wide.value n : ℚ) / Wide.value d) ⦄ := by
  unfold math.rationals.ratio_wide
  step as ⟨one, hone⟩
  split_ifs with h
  · exact lowest_wide_spec s n d h0 (by rw [hone.mp h]; exact Nat.coprime_one_right _)
  step as ⟨g, hgv⟩
  step as ⟨b, hb⟩
  split_ifs with h
  · exact lowest_wide_spec s n d h0 (by rw [Nat.Coprime, ← hgv]; exact hb.mp h)
  · have hg0 : 0 < Wide.value g := by rw [hgv]; exact Nat.gcd_pos_of_pos_right _ h0
    have hdd : Wide.value g ∣ Wide.value d := by rw [hgv]; exact Nat.gcd_dvd_right _ _
    have hdn : Wide.value g ∣ Wide.value n := by rw [hgv]; exact Nat.gcd_dvd_left _ _
    have hg255 : Wide.value g < 2 ^ 255 := lt_of_le_of_lt (Nat.le_of_dvd h0 hdd) hd
    step with wide_divide_spec n g hg0 hg255 as ⟨q, hqv, _⟩
    step with wide_divide_spec d g hg0 hg255 as ⟨q', hqv', _⟩
    have hp : 0 < Wide.value q'.quotient := by
      rw [hqv']; exact Nat.div_pos (Nat.le_of_dvd h0 hdd) hg0
    have hc : Nat.Coprime (Wide.value q.quotient) (Wide.value q'.quotient) := by
      rw [hqv, hqv', hgv]
      exact Nat.coprime_div_gcd_div_gcd (by rw [← hgv]; exact hg0)
    have hl := lowest_wide_spec s q.quotient q'.quotient hp hc
    have hgq : (Wide.value g : ℚ) ≠ 0 := by exact_mod_cast hg0.ne'
    have he : (Wide.value q.quotient : ℚ) / Wide.value q'.quotient =
        (Wide.value n : ℚ) / Wide.value d := by
      rw [hqv, hqv', Nat.cast_div hdn hgq, Nat.cast_div hdd hgq, div_div_div_cancel_right₀ hgq]
    rw [he] at hl
    exact hl

@[step]
theorem whole_spec (s : Bool) {n : math.naturals.Natural} (hn : Natural.Wf n) :
    math.rationals.whole s n ⦃ r => Rational.Wf r ∧
      Rational.value r = signed s (Natural.value n : ℚ) ⦄ := by
  unfold math.rationals.whole
  step as ⟨o, ho, hov⟩
  have hl := lowest_spec s hn ho (by omega) (by rw [hov]; exact Nat.coprime_one_right _)
  rw [hov] at hl
  simpa using hl

theorem whole_operand (s : Bool) {n : math.naturals.Natural} (hn : Natural.Wf n)
    (hl : Natural.value n < limit) : math.rationals.whole s n ⦃ r => Operand r ∧
      Rational.value r = signed s (Natural.value n : ℚ) ⦄ := by
  step with whole_spec s hn as ⟨r, hr, hrv⟩
  have hf := fits_signed s Nat.one_pos (Nat.coprime_one_right (Natural.value n))
  rw [Nat.cast_one, div_one] at hf
  exact ⟨⟨hr, by rw [hrv, hf]; exact ⟨hl, one_lt_limit⟩⟩, hrv⟩

theorem smallBound_lt_limit : smallBound < limit := by
  rw [smallBound_eq, limit]
  exact Nat.pow_lt_pow_right (by norm_num) (by unfold limitBits; norm_num)

/-- A number of the small form made by `small_of` is within the limit. -/
theorem small_of_operand (s : Bool) (n d : U128) (hn : n.val < smallBound) (hd : d.val < smallBound)
    (h0 : 0 < d.val) (hc : Nat.Coprime n.val d.val) :
    math.rationals.small_of s n d ⦃ r => Operand r ∧
      Rational.value r = signed s ((n.val : ℚ) / d.val) ⦄ := by
  step with small_of_spec s n d hn hd h0 hc as ⟨r, hr, hrv⟩
  have := smallBound_lt_limit
  exact ⟨⟨hr, by rw [hrv, fits_signed s h0 hc]; omega⟩, hrv⟩

@[step]
theorem zero_rational_spec : math.rationals.zero ⦃ r => Operand r ∧ Rational.value r = 0 ⦄ := by
  unfold math.rationals.zero
  step with small_of_operand false 0#u128 1#u128 (by simp [smallBound_eq])
    (by simp [smallBound_eq]) (by simp) (by simp) as ⟨r, hr, hrv⟩
  exact ⟨hr, by rw [hrv]; simp⟩

@[step]
theorem one_rational_spec : math.rationals.one ⦃ r => Operand r ∧ Rational.value r = 1 ⦄ := by
  unfold math.rationals.one
  step with small_of_operand false 1#u128 1#u128 (by simp [smallBound_eq])
    (by simp [smallBound_eq]) (by simp) (by simp) as ⟨r, hr, hrv⟩
  exact ⟨hr, by rw [hrv]; simp⟩

@[step]
theorem magnitude_spec (x : I64) : math.rationals.magnitude x ⦃ r => r.val = x.val.natAbs ⦄ := by
  unfold math.rationals.magnitude
  split_ifs with h
  · step as ⟨y, hy⟩
    step as ⟨z, hz⟩
    step as ⟨w, hw⟩
    have hwv : w.val = z.val.toNat := by
      rw [hw, IScalar.hcast_val_eq]
      congr 1
      apply Int.emod_eq_of_lt <;> scalar_tac
    step as ⟨v, hv⟩
    · rw [hwv]; scalar_tac
    rw [hv, hwv]
    scalar_tac
  · simp only [spec_ok]
    rw [IScalar.hcast_val_eq, Int.emod_eq_of_lt] <;> scalar_tac

@[step]
theorem from_i64_spec (x : I64) : math.rationals.from_i64 x ⦃ r => Operand r ∧
    Rational.value r = x.val ⦄ := by
  unfold math.rationals.from_i64
  step as ⟨m, hm⟩
  step as ⟨n, hn⟩
  have hnv : n.val = m.val := by
    rw [hn, UScalar.cast_val_eq]
    exact Nat.mod_eq_of_lt (by scalar_tac)
  have hb : n.val < smallBound := by rw [hnv, hm, smallBound_eq]; scalar_tac
  step with small_of_operand (decide (x < 0#i64)) n 1#u128 hb (by simp [smallBound_eq])
    (by simp) (by simp) as ⟨r, hr, hrv⟩
  refine ⟨hr, ?_⟩
  rw [hrv, hnv, hm]
  simp only [Nat.cast_one, div_one]
  by_cases h : x < 0#i64
  · have hx : x.val < 0 := by scalar_tac
    rw [decide_eq_true h, signed_true, Nat.cast_natAbs, abs_of_neg hx]
    push_cast
    ring
  · have hx : 0 ≤ x.val := by scalar_tac
    rw [decide_eq_false h, signed_false, Nat.cast_natAbs, abs_of_nonneg hx]

/-! ### Parts -/

@[step]
theorem parts_clone_spec (a : math.rationals.Parts) :
    math.rationals.Parts.Insts.CoreCloneClone.clone a ⦃ r => r = a ⦄ := by
  rw [parts_clone_eq]
  simp

/-- The parts of a well formed number: its sign, its numerator and its denominator. -/
@[step]
theorem parts_spec {a : math.rationals.Rational} (ha : Rational.Wf a) :
    math.rationals.parts a ⦃ p => PartsOf a p ⦄ := by
  unfold math.rationals.parts
  cases a with
  | Small x =>
    have hw : Small.Wf x := ha
    simp only
    step with magnitude_of_spec x.numerator hw.numerator as ⟨i, hi⟩
    step as ⟨n, hn, hnv⟩
    have hd0 := hw.pos
    have hd := hcast_u128 x.denominator (by omega)
    simp only [lift, bind_ok]
    step as ⟨n1, hn1, hn1v⟩
    have hn1v' : Natural.value n1 = x.denominator.val.natAbs := by
      rw [hn1v]; omega
    have hp : 0 < Natural.value n1 := by omega
    refine ⟨⟨hn, hn1, hp, by rw [hnv, hi, hn1v']; exact hw.coprime, ?_⟩, ?_, ?_, hn1v'⟩
    · intro hs; simp only [decide_eq_true_eq] at hs; rw [hnv, hi]; scalar_tac
    · simp only [Rational.negativeOf]; scalar_tac
    · rw [hnv, hi]; rfl
  | Large x =>
    simp only
    step as ⟨p, hp⟩
    rw [hp]
    exact ⟨ha.1, rfl, rfl, rfl⟩

theorem parts_operand {a : math.rationals.Rational} (ha : Operand a) :
    math.rationals.parts a ⦃ p => Parts.Operand p ∧ PartsOf a p ∧
      Parts.value p = Rational.value a ⦄ := by
  step with parts_spec ha.wf as ⟨p, hp⟩
  exact ⟨hp.operand ha, hp, hp.value ha.wf⟩

/-! ### The limit -/

@[step]
theorem fits_spec {a : math.rationals.Rational} (ha : Rational.Wf a) :
    math.rationals.fits a ⦃ r => r = true ↔ InLimit (Rational.value a) ⦄ := by
  unfold math.rationals.fits
  rw [ha.fits_iff]
  have := smallBound_lt_limit
  cases a with
  | Small x =>
    have hw : Small.Wf x := ha
    have h1 := hw.numerator
    have h2 := hw.denominator
    simp only [spec_ok, true_iff, Rational.numeratorOf, Rational.denominatorOf]
    omega
  | Large x =>
    simp only [Rational.numeratorOf, Rational.denominatorOf]
    step with within_natural_spec ha.1.numerator as ⟨b, hb⟩
    split_ifs with h
    · step with within_natural_spec ha.1.denominator as ⟨b', hb'⟩
      rw [hb']
      simp [hb.mp h]
    · simp only [spec_ok, Bool.false_eq_true, false_iff]
      exact fun hf => h (hb.mpr hf.1)

/-- `within` gives a number exactly when its numerator and its denominator, in lowest terms,
have at most 32768 bits. -/
theorem within_spec {a : math.rationals.Rational} (ha : Rational.Wf a) :
    math.rationals.within a ⦃ e => (e = .Value a ↔ InLimit (Rational.value a)) ∧
      (e = .TooLarge ↔ ¬ InLimit (Rational.value a)) ⦄ := by
  unfold math.rationals.within
  step with fits_spec ha as ⟨b, hb⟩
  split_ifs with h
  · simp [hb.mp h]
  · have : ¬ InLimit (Rational.value a) := fun hf => h (hb.mpr hf)
    simp [this]

theorem within_exactly {a : math.rationals.Rational} (ha : Rational.Wf a) {q : ℚ}
    (hq : Rational.value a = q) : math.rationals.within a ⦃ e => Exactly q e ⦄ := by
  unfold math.rationals.within
  step with fits_spec ha as ⟨b, hb⟩
  rw [hq] at hb
  split_ifs with h
  · simp only [spec_ok]
    exact ⟨ha, hq, hb.mp h⟩
  · simp only [spec_ok]
    exact fun hf => h (hb.mpr hf)

/-! ### Signs -/

@[step]
theorem is_zero_rational_spec {a : math.rationals.Rational} (ha : Rational.Wf a) :
    math.rationals.is_zero a ⦃ r => r = true ↔ Rational.value a = 0 ⦄ := by
  unfold math.rationals.is_zero
  rw [ha.zero_iff]
  cases a with
  | Small x =>
    simp only [spec_ok, decide_eq_true_eq, Rational.numeratorOf, Int.natAbs_eq_zero]
    constructor
    · intro h; rw [h]; rfl
    · intro h; exact IScalar.eq_of_val_eq (by rw [h]; rfl)
  | Large x => exact is_zero_spec ha.1.numerator

@[step]
theorem is_negative_spec {a : math.rationals.Rational} (ha : Rational.Wf a) :
    math.rationals.is_negative a ⦃ r => r = true ↔ Rational.value a < 0 ⦄ := by
  unfold math.rationals.is_negative
  rw [← ha.negative_iff]
  cases a with
  | Small x =>
    simp only [spec_ok, Rational.negativeOf, decide_eq_true_eq]
    constructor <;> intro h <;> scalar_tac
  | Large x => simp [Rational.negativeOf]

@[step]
theorem is_integer_spec {a : math.rationals.Rational} (ha : Rational.Wf a) :
    math.rationals.is_integer a ⦃ r => r = true ↔ ∃ n : ℤ, Rational.value a = n ⦄ := by
  unfold math.rationals.is_integer
  rw [← ha.integer_iff]
  cases a with
  | Small x =>
    have h0 := (show Small.Wf x from ha).pos
    simp only [spec_ok, decide_eq_true_eq, Rational.denominatorOf]
    constructor
    · intro h; rw [h]; rfl
    · intro h; exact IScalar.eq_of_val_eq (by scalar_tac)
  | Large x => exact is_one_spec ha.1.denominator

@[step]
theorem negate_spec {a : math.rationals.Rational} (ha : Rational.Wf a) :
    math.rationals.negate a ⦃ r => Rational.Wf r ∧ Rational.value r = -Rational.value a ⦄ := by
  unfold math.rationals.negate
  cases a with
  | Small x =>
    have hw : Small.Wf x := ha
    have h1 := hw.numerator
    rw [smallBound_eq] at h1
    simp only
    step as ⟨i, hi⟩
    · intro he
      scalar_tac
    refine ⟨⟨hw.pos, by simp only [hi, smallBound_eq]; omega, hw.denominator, ?_⟩, ?_⟩
    · simp only [hi, Int.natAbs_neg]; exact hw.coprime
    · simp only [Rational.value, Small.value, hi]
      push_cast
      ring
  | Large x =>
    simp only
    step as ⟨n, hn⟩
    step as ⟨d, hd⟩
    subst hn hd
    refine ⟨⟨⟨ha.1.numerator, ha.1.denominator, ha.1.pos, ha.1.coprime, ?_⟩, ha.2⟩, ?_⟩
    · intro h hz
      have : x.negative = false := by simpa using h
      exact ha.2 ⟨by rw [hz, smallBound_eq]; norm_num,
        by have := ha.1.coprime; rw [hz, Nat.coprime_zero_left] at this; rw [this, smallBound_eq]; norm_num⟩
    · simp only [Rational.value, Parts.value]
      cases x.negative <;> simp

@[step]
theorem absolute_spec {a : math.rationals.Rational} (ha : Rational.Wf a) :
    math.rationals.absolute a ⦃ r => Rational.Wf r ∧ Rational.value r = |Rational.value a| ⦄ := by
  unfold math.rationals.absolute
  cases a with
  | Small x =>
    have hw : Small.Wf x := ha
    simp only
    step with magnitude_of_spec x.numerator hw.numerator as ⟨i, hi⟩
    have hb : i.val < smallBound := by rw [hi]; exact hw.numerator
    have hc := hcast_i128 i hb
    simp only [lift, bind_ok, spec_ok]
    refine ⟨⟨hw.pos, by rw [hc, hi, Int.natAbs_natCast]; exact hw.numerator, hw.denominator, ?_⟩, ?_⟩
    · simp only [hc, hi, Int.natAbs_natCast]; exact hw.coprime
    · simp only [Rational.value, Small.value, hc, hi]
      have h0 : (0 : ℚ) < x.denominator.val := by exact_mod_cast hw.pos
      rw [abs_div, abs_of_pos h0, Nat.cast_natAbs]
      push_cast
      rfl
  | Large x =>
    simp only
    step as ⟨n, hn⟩
    step as ⟨d, hd⟩
    subst hn hd
    refine ⟨⟨⟨ha.1.numerator, ha.1.denominator, ha.1.pos, ha.1.coprime, by simp⟩, ha.2⟩, ?_⟩
    simp only [Rational.value, Parts.value, signed_false]
    have h : (0 : ℚ) ≤ (Natural.value x.numerator : ℚ) / Natural.value x.denominator := by
      positivity
    cases x.negative
    · rw [signed_false, abs_of_nonneg h]
    · rw [signed_true, abs_neg, abs_of_nonneg h]

/-- The other sign, and the distance to zero, are within the limit when the number is. -/
theorem fits_neg {q : ℚ} : InLimit (-q) ↔ InLimit q := by simp [InLimit]

theorem fits_abs {q : ℚ} : InLimit |q| ↔ InLimit q := by
  rcases abs_choice q with h | h <;> rw [h]
  exact fits_neg

theorem negate_operand {a : math.rationals.Rational} (ha : Operand a) :
    math.rationals.negate a ⦃ r => Operand r ∧ Rational.value r = -Rational.value a ⦄ := by
  step with negate_spec ha.wf as ⟨r, hr, hrv⟩
  exact ⟨⟨hr, by rw [hrv, fits_neg]; exact ha.fits⟩, hrv⟩

theorem absolute_operand {a : math.rationals.Rational} (ha : Operand a) :
    math.rationals.absolute a ⦃ r => Operand r ∧ Rational.value r = |Rational.value a| ⦄ := by
  step with absolute_spec ha.wf as ⟨r, hr, hrv⟩
  exact ⟨⟨hr, by rw [hrv, fits_abs]; exact ha.fits⟩, hrv⟩

/-- An integer below `2^127` in magnitude as a signed machine number, and none outside that
range. -/
theorem rationals_small_integer_spec {a : math.rationals.Rational} (ha : Rational.Wf a) {m : ℤ}
    (hm : Rational.value a = m) :
    math.rationals.small_integer a ⦃ r =>
      (∃ x, r = some x ∧ x.val = m) ∨ (r = none ∧ (m ≤ -2 ^ 127 ∨ 2 ^ 127 ≤ m)) ⦄ := by
  have hd1 : Rational.denominatorOf a = 1 := ha.integer_iff.mpr ⟨m, hm⟩
  have hnum := ha.num
  rw [hm, Rat.num_intCast] at hnum
  unfold math.rationals.small_integer
  cases a with
  | Small x =>
    simp only [Rational.denominatorOf] at hd1
    have hx : x.denominator.val = 1 := by
      have := Small.Wf.pos (show Small.Wf x from ha)
      omega
    have h1 : x.denominator = 1#i128 := IScalar.eq_of_val_eq (by simpa using hx)
    simp only [h1, ↓reduceIte, spec_ok]
    left
    refine ⟨x.numerator, rfl, ?_⟩
    have hv : Rational.value (.Small x) = (x.numerator.val : ℚ) := by
      simp only [Rational.value, Small.value, hx]
      simp
    rw [hv] at hm
    exact_mod_cast hm
  | Large p =>
    simp only [spec_ok]
    right
    refine ⟨by simp, ?_⟩
    have hs := (show Rational.Wf (.Large p) from ha).2
    simp only [Rational.denominatorOf] at hd1
    simp only [Rational.numeratorOf, Rational.negativeOf] at hnum
    rw [hd1, smallBound_eq] at hs
    have : 2 ^ 127 ≤ Natural.value p.numerator := by omega
    split_ifs at hnum <;> omega

end Lemma.Proofs
