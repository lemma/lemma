import Proofs.Naturals

/-! Rational numbers (`core/src/math/rationals.rs`), the exact arithmetic of `CORE.md` 8.2. -/

open Aeneas Aeneas.Std Result ControlFlow WP

namespace Lemma.Proofs

/-! ### The numbers -/

/-- A number with a sign. -/
def signed (negative : Bool) (x : ℚ) : ℚ := if negative then -x else x

@[simp] theorem signed_true (x : ℚ) : signed true x = -x := rfl

@[simp] theorem signed_false (x : ℚ) : signed false x = x := rfl

@[simp] theorem signed_zero (s : Bool) : signed s 0 = 0 := by cases s <;> simp

/-- The rational number that a representation stands for. -/
def Rational.value (a : math.rationals.Rational) : ℚ :=
  signed a.negative ((Natural.value a.numerator : ℚ) / Natural.value a.denominator)

/-- Well formed: in lowest terms, with a denominator that is not zero, and zero not negative. -/
structure Rational.Wf (a : math.rationals.Rational) : Prop where
  numerator : Natural.Wf a.numerator
  denominator : Natural.Wf a.denominator
  pos : 0 < Natural.value a.denominator
  coprime : Nat.Coprime (Natural.value a.numerator) (Natural.value a.denominator)
  sign : a.negative = true → Natural.value a.numerator ≠ 0

/-- Within the limit (`CORE.md` 8.2): the numerator and the denominator, in lowest terms, have
at most 32768 bits. -/
def InLimit (q : ℚ) : Prop := Nat.size q.num.natAbs ≤ 32768 ∧ Nat.size q.den ≤ 32768

/-- A result of exact arithmetic (`CORE.md` 8.2): the number, within the limit, or that it is
beyond the limit. -/
def Exactly (q : ℚ) : math.rationals.Exact → Prop
  | .Value r => Rational.Wf r ∧ Rational.value r = q ∧ InLimit q
  | .TooLarge => ¬ InLimit q

/-- An operand: a well formed number within the limit. -/
structure Operand (a : math.rationals.Rational) : Prop where
  wf : Rational.Wf a
  fits : InLimit (Rational.value a)

/-- A result within the limit is the exact number, and an operand again. -/
theorem Exactly.value {q : ℚ} {e : math.rationals.Exact} (h : Exactly q e) (hq : InLimit q) :
    ∃ r, e = .Value r ∧ Operand r ∧ Rational.value r = q := by
  cases e with
  | Value r =>
    obtain ⟨h1, h2, h3⟩ := h
    exact ⟨r, rfl, ⟨h1, by rw [h2]; exact h3⟩, h2⟩
  | TooLarge => exact absurd hq h

/-- A result beyond the limit is refused. -/
theorem Exactly.tooLarge {q : ℚ} {e : math.rationals.Exact} (h : Exactly q e) (hq : ¬ InLimit q) :
    e = .TooLarge := by
  cases e with
  | Value r => exact absurd h.2.2 hq
  | TooLarge => rfl

/-- A result that is given is an operand again. -/
theorem Exactly.operand {q : ℚ} {r : math.rationals.Rational} (h : Exactly q (.Value r)) :
    Operand r ∧ Rational.value r = q := by
  obtain ⟨h1, h2, h3⟩ := h
  exact ⟨⟨h1, by rw [h2]; exact h3⟩, h2⟩

theorem signed_num_den {n d : ℕ} (s : Bool) (hd : 0 < d) (h : Nat.Coprime n d) :
    (signed s ((n : ℚ) / d)).num = (if s then -(n : ℤ) else n) ∧
      (signed s ((n : ℚ) / d)).den = d := by
  have hdz : (0 : ℤ) < (d : ℤ) := by exact_mod_cast hd
  cases s with
  | true =>
    have he : signed true ((n : ℚ) / d) = ((-(n : ℤ) : ℤ) : ℚ) / ((d : ℤ) : ℚ) := by
      rw [signed_true]; push_cast; ring
    have hc : Nat.Coprime (-(n : ℤ)).natAbs (d : ℤ).natAbs := by simpa using h
    rw [he]
    exact ⟨Rat.num_div_eq_of_coprime hdz hc, by
      have := Rat.den_div_eq_of_coprime hdz hc; exact_mod_cast this⟩
  | false =>
    have he : signed false ((n : ℚ) / d) = ((n : ℤ) : ℚ) / ((d : ℤ) : ℚ) := by
      rw [signed_false]; push_cast; ring
    have hc : Nat.Coprime (n : ℤ).natAbs (d : ℤ).natAbs := by simpa using h
    rw [he]
    exact ⟨Rat.num_div_eq_of_coprime hdz hc, by
      have := Rat.den_div_eq_of_coprime hdz hc; exact_mod_cast this⟩

theorem fits_signed {n d : ℕ} (s : Bool) (hd : 0 < d) (h : Nat.Coprime n d) :
    InLimit (signed s ((n : ℚ) / d)) ↔ n < limit ∧ d < limit := by
  obtain ⟨h1, h2⟩ := signed_num_den s hd h
  unfold InLimit
  rw [h1, h2, lt_limit_iff, lt_limit_iff]
  have : (if s then -(n : ℤ) else (n : ℤ)).natAbs = n := by cases s <;> simp
  rw [this]
  rfl

theorem Rational.Wf.num {a : math.rationals.Rational} (h : Rational.Wf a) :
    (Rational.value a).num = if a.negative then -(Natural.value a.numerator : ℤ)
      else Natural.value a.numerator := (signed_num_den _ h.pos h.coprime).1

theorem Rational.Wf.den {a : math.rationals.Rational} (h : Rational.Wf a) :
    (Rational.value a).den = Natural.value a.denominator :=
  (signed_num_den _ h.pos h.coprime).2

/-- Two well formed numbers are equal exactly when their values are. -/
theorem Rational.eq_iff {a b : math.rationals.Rational} (ha : Rational.Wf a) (hb : Rational.Wf b) :
    a = b ↔ Rational.value a = Rational.value b := by
  constructor
  · rintro rfl; rfl
  · intro h
    have hn := congrArg Rat.num h
    have hd := congrArg Rat.den h
    rw [ha.num, hb.num] at hn
    rw [ha.den, hb.den] at hd
    have h1 := ha.sign
    have h2 := hb.sign
    have hs : a.negative = b.negative ∧
        Natural.value a.numerator = Natural.value b.numerator := by
      cases hx : a.negative <;> cases hy : b.negative <;> simp [hx, hy] at hn h1 h2 ⊢ <;> omega
    obtain ⟨s, n, d⟩ := a
    obtain ⟨s', n', d'⟩ := b
    simp only at hs hd
    rw [math.rationals.Rational.mk.injEq]
    exact ⟨hs.1, (Natural.eq_iff ha.numerator hb.numerator).mpr hs.2,
      (Natural.eq_iff ha.denominator hb.denominator).mpr hd⟩

theorem Rational.Wf.fits_iff {a : math.rationals.Rational} (h : Rational.Wf a) :
    InLimit (Rational.value a) ↔ Natural.value a.numerator < limit ∧
      Natural.value a.denominator < limit := fits_signed _ h.pos h.coprime

theorem Rational.Wf.zero_iff {a : math.rationals.Rational} (h : Rational.Wf a) :
    Rational.value a = 0 ↔ Natural.value a.numerator = 0 := by
  have hd := h.pos
  unfold Rational.value
  cases a.negative <;> simp <;> omega

theorem Rational.Wf.nonneg {a : math.rationals.Rational} (h : a.negative = false) :
    0 ≤ Rational.value a := by
  unfold Rational.value
  rw [h, signed_false]
  positivity

theorem Rational.Wf.neg_of {a : math.rationals.Rational} (h : Rational.Wf a)
    (hn : a.negative = true) : Rational.value a < 0 := by
  have h1 : (0 : ℚ) < Natural.value a.numerator := by
    exact_mod_cast Nat.pos_of_ne_zero (h.sign hn)
  have h2 : (0 : ℚ) < Natural.value a.denominator := by exact_mod_cast h.pos
  unfold Rational.value
  rw [hn, signed_true, neg_lt_zero]
  positivity

/-! ### Sizes -/

/-- A well formed natural number of at most a number of limbs. -/
structure LimbsWithin (k : ℕ) (a : math.naturals.Natural) : Prop where
  wf : Natural.Wf a
  length : a.limbs.val.length ≤ k

theorem LimbsWithin.of_lt {k : ℕ} {a : math.naturals.Natural} (h : Natural.Wf a)
    (hv : Natural.value a < base ^ k) : LimbsWithin k a := ⟨h, (Natural.length_iff h).mpr hv⟩

theorem LimbsWithin.lt {k : ℕ} {a : math.naturals.Natural} (h : LimbsWithin k a) :
    Natural.value a < base ^ k := (Natural.length_iff h.wf).mp h.length

theorem usize_large : 65536 < Usize.max := by scalar_tac

theorem multiply_sized {a b : math.naturals.Natural} {k l : ℕ} (ha : LimbsWithin k a) (hb : LimbsWithin l b)
    (h : k + l ≤ 65536) : math.naturals.multiply a b ⦃ r => LimbsWithin (k + l) r ∧
      Natural.value r = Natural.value a * Natural.value b ⦄ := by
  have := usize_large
  have h1 := ha.length
  have h2 := hb.length
  step as ⟨r, hr, hv⟩
  refine ⟨LimbsWithin.of_lt hr ?_, hv⟩
  rw [hv, Nat.pow_add]
  exact Nat.mul_lt_mul'' ha.lt hb.lt

theorem add_sized {a b : math.naturals.Natural} {k : ℕ} (ha : LimbsWithin k a) (hb : LimbsWithin k b)
    (h : k + 1 ≤ 65536) : math.naturals.add a b ⦃ r => LimbsWithin (k + 1) r ∧
      Natural.value r = Natural.value a + Natural.value b ⦄ := by
  have := usize_large
  have h1 := ha.length
  have h2 := hb.length
  step as ⟨r, hr, hv⟩
  refine ⟨LimbsWithin.of_lt hr ?_, hv⟩
  have h3 := ha.lt
  have h4 := hb.lt
  rw [hv, Nat.pow_succ, base_eq] at *
  omega

theorem subtract_sized {a b : math.naturals.Natural} {k : ℕ} (ha : LimbsWithin k a) (hb : Natural.Wf b)
    (h : Natural.value b ≤ Natural.value a) : math.naturals.subtract a b ⦃ r => LimbsWithin k r ∧
      Natural.value r = Natural.value a - Natural.value b ⦄ := by
  step as ⟨r, hr, hv⟩
  refine ⟨LimbsWithin.of_lt hr ?_, hv⟩
  have := ha.lt
  omega

theorem divide_sized {a b : math.naturals.Natural} {k : ℕ} (ha : LimbsWithin k a) (hb : Natural.Wf b)
    (h0 : 0 < Natural.value b) (h : k ≤ 65000) : math.naturals.divide a b ⦃ d =>
      LimbsWithin k d.quotient ∧ LimbsWithin k d.remainder ∧
      Natural.value d.quotient = Natural.value a / Natural.value b ∧
      Natural.value d.remainder = Natural.value a % Natural.value b ⦄ := by
  have := usize_large
  have h1 := ha.length
  have h2 := ha.lt
  step with divide_natural_spec ha.wf hb h0 (by omega) as ⟨d, hq, hr, hqv, hrv⟩
  refine ⟨LimbsWithin.of_lt hq ?_, LimbsWithin.of_lt hr ?_, hqv, hrv⟩
  · rw [hqv]; exact lt_of_le_of_lt (Nat.div_le_self _ _) h2
  · rw [hrv]; exact lt_of_le_of_lt (Nat.mod_le _ _) h2

theorem Operand.numerator {a : math.rationals.Rational} (h : Operand a) : LimbsWithin 1024 a.numerator :=
  ⟨h.wf.numerator, (Natural.lt_limit h.wf.numerator).mpr (h.wf.fits_iff.mp h.fits).1⟩

theorem Operand.denominator {a : math.rationals.Rational} (h : Operand a) :
    LimbsWithin 1024 a.denominator :=
  ⟨h.wf.denominator, (Natural.lt_limit h.wf.denominator).mpr (h.wf.fits_iff.mp h.fits).2⟩

/-! ### Construction -/

@[step]
theorem rational_clone (a : math.rationals.Rational) :
    math.rationals.Rational.Insts.CoreCloneClone.clone a ⦃ r => r = a ⦄ := by
  unfold math.rationals.Rational.Insts.CoreCloneClone.clone
  simp only [core.clone.impls.CloneBool.clone, lift]
  step as ⟨n, hn⟩
  step as ⟨d, hd⟩
  rw [hn, hd]

theorem lowest_spec (s : Bool) {n d : math.naturals.Natural} (hn : Natural.Wf n) (hd : Natural.Wf d)
    (h0 : 0 < Natural.value d) (hc : Nat.Coprime (Natural.value n) (Natural.value d)) :
    math.rationals.lowest s n d ⦃ r => Rational.Wf r ∧
      Rational.value r = signed s ((Natural.value n : ℚ) / Natural.value d) ⦄ := by
  unfold math.rationals.lowest
  step as ⟨b, hb⟩
  split_ifs with h
  · have hz := hb.mp h
    simp only [spec_ok]
    refine ⟨⟨hn, hd, h0, hc, by simp⟩, ?_⟩
    simp [Rational.value, hz]
  · simp only [spec_ok]
    exact ⟨⟨hn, hd, h0, hc, fun _ hz => h (hb.mpr hz)⟩, rfl⟩

theorem ratio_spec (s : Bool) {n d : math.naturals.Natural} {k : ℕ} (hn : LimbsWithin k n) (hd : LimbsWithin k d)
    (h0 : 0 < Natural.value d) (hk : k ≤ 65000) :
    math.rationals.ratio s n d ⦃ r => Rational.Wf r ∧
      Rational.value r = signed s ((Natural.value n : ℚ) / Natural.value d) ⦄ := by
  unfold math.rationals.ratio
  have := usize_large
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

@[step]
theorem zero_rational_spec : math.rationals.zero ⦃ r => Operand r ∧ Rational.value r = 0 ⦄ := by
  unfold math.rationals.zero
  step as ⟨z, hz, hzv⟩
  step with whole_operand false hz (by rw [hzv]; exact Nat.zero_lt_of_lt one_lt_limit)
    as ⟨r, hr, hrv⟩
  exact ⟨hr, by rw [hrv, hzv]; simp⟩

@[step]
theorem one_rational_spec : math.rationals.one ⦃ r => Operand r ∧ Rational.value r = 1 ⦄ := by
  unfold math.rationals.one
  step as ⟨z, hz, hzv⟩
  step with whole_operand false hz (by rw [hzv]; exact one_lt_limit) as ⟨r, hr, hrv⟩
  exact ⟨hr, by rw [hrv, hzv]; simp⟩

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
  step as ⟨n, hn, hnv⟩
  have hl : Natural.value n < limit := by
    have h1 : Natural.value n < base ^ 2 := by
      rw [hnv, show base ^ 2 = 18446744073709551616 by decide]
      scalar_tac
    have h2 := (Natural.length_iff hn).mpr h1
    rw [← Natural.lt_limit hn]
    omega
  step with whole_operand (decide (x < 0#i64)) hn hl as ⟨r, hr, hrv⟩
  refine ⟨hr, ?_⟩
  rw [hrv, hnv, hm]
  by_cases h : x < 0#i64
  · have hx : x.val < 0 := by scalar_tac
    rw [decide_eq_true h, signed_true, Nat.cast_natAbs, abs_of_neg hx]
    push_cast
    ring
  · have hx : 0 ≤ x.val := by scalar_tac
    rw [decide_eq_false h, signed_false, Nat.cast_natAbs, abs_of_nonneg hx]

/-! ### The limit -/

@[step]
theorem fits_spec {a : math.rationals.Rational} (ha : Rational.Wf a) :
    math.rationals.fits a ⦃ r => r = true ↔ InLimit (Rational.value a) ⦄ := by
  unfold math.rationals.fits
  rw [ha.fits_iff]
  step with within_natural_spec ha.numerator as ⟨b, hb⟩
  split_ifs with h
  · step with within_natural_spec ha.denominator as ⟨b', hb'⟩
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

/-! ### Signs and order -/

@[step]
theorem is_zero_rational_spec {a : math.rationals.Rational} (ha : Rational.Wf a) :
    math.rationals.is_zero a ⦃ r => r = true ↔ Rational.value a = 0 ⦄ := by
  unfold math.rationals.is_zero
  rw [ha.zero_iff]
  exact is_zero_spec ha.numerator

@[step]
theorem is_negative_spec {a : math.rationals.Rational} (ha : Rational.Wf a) :
    math.rationals.is_negative a ⦃ r => r = true ↔ Rational.value a < 0 ⦄ := by
  unfold math.rationals.is_negative
  simp only [spec_ok]
  constructor
  · exact ha.neg_of
  · intro h
    by_contra hn
    have := Rational.Wf.nonneg (a := a) (by simpa using hn)
    linarith

theorem Rational.Wf.integer_iff {a : math.rationals.Rational} (ha : Rational.Wf a) :
    Natural.value a.denominator = 1 ↔ ∃ n : ℤ, Rational.value a = n := by
  rw [← ha.den]
  constructor
  · intro h
    exact ⟨_, (Rat.den_eq_one_iff _).mp h |>.symm⟩
  · rintro ⟨n, hn⟩
    rw [hn]
    exact Rat.den_intCast n

@[step]
theorem is_integer_spec {a : math.rationals.Rational} (ha : Rational.Wf a) :
    math.rationals.is_integer a ⦃ r => r = true ↔ ∃ n : ℤ, Rational.value a = n ⦄ := by
  unfold math.rationals.is_integer
  rw [← ha.integer_iff]
  exact is_one_spec ha.denominator

@[step]
theorem negate_spec {a : math.rationals.Rational} (ha : Rational.Wf a) :
    math.rationals.negate a ⦃ r => Rational.Wf r ∧ Rational.value r = -Rational.value a ⦄ := by
  unfold math.rationals.negate
  step as ⟨n, hn⟩
  step as ⟨d, hd⟩
  subst hn hd
  step with lowest_spec (decide (¬ a.negative = true)) ha.numerator ha.denominator ha.pos
    ha.coprime as ⟨r, hr, hrv⟩
  refine ⟨hr, ?_⟩
  rw [hrv, Rational.value]
  cases a.negative <;> simp

@[step]
theorem absolute_spec {a : math.rationals.Rational} (ha : Rational.Wf a) :
    math.rationals.absolute a ⦃ r => Rational.Wf r ∧ Rational.value r = |Rational.value a| ⦄ := by
  unfold math.rationals.absolute
  step as ⟨n, hn⟩
  step as ⟨d, hd⟩
  subst hn hd
  refine ⟨⟨ha.numerator, ha.denominator, ha.pos, ha.coprime, by simp⟩, ?_⟩
  simp only [Rational.value, signed_false]
  have h : (0 : ℚ) ≤ (Natural.value a.numerator : ℚ) / Natural.value a.denominator := by
    positivity
  cases a.negative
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

theorem compare_magnitudes_spec {a b : math.rationals.Rational} (ha : Operand a) (hb : Operand b) :
    math.rationals.compare_magnitudes a b ⦃ r => OrderOf
      ((Natural.value a.numerator : ℚ) / Natural.value a.denominator)
      ((Natural.value b.numerator : ℚ) / Natural.value b.denominator) r ⦄ := by
  unfold math.rationals.compare_magnitudes
  step with multiply_sized ha.numerator hb.denominator (by omega) as ⟨n, hn, hnv⟩
  step with multiply_sized hb.numerator ha.denominator (by omega) as ⟨m, hm, hmv⟩
  step with compare_natural_spec hn.wf hm.wf as ⟨o, ho⟩
  have h1 : (0 : ℚ) < Natural.value a.denominator := by exact_mod_cast ha.wf.pos
  have h2 : (0 : ℚ) < Natural.value b.denominator := by exact_mod_cast hb.wf.pos
  rw [hnv, hmv] at ho
  cases o with
  | Less =>
    simp only [OrderOf] at ho ⊢
    rw [div_lt_div_iff₀ h1 h2]
    exact_mod_cast ho
  | Equal =>
    simp only [OrderOf] at ho ⊢
    rw [div_eq_div_iff h1.ne' h2.ne']
    exact_mod_cast ho
  | Greater =>
    simp only [OrderOf] at ho ⊢
    rw [div_lt_div_iff₀ h2 h1]
    exact_mod_cast ho

/-- `compare` agrees with the order of the rational numbers. -/
@[step]
theorem compare_spec {a b : math.rationals.Rational} (ha : Operand a) (hb : Operand b) :
    math.rationals.compare a b ⦃ r => OrderOf (Rational.value a) (Rational.value b) r ⦄ := by
  unfold math.rationals.compare
  split_ifs with h1 h2 h2
  · step with compare_magnitudes_spec hb ha as ⟨o, ho⟩
    rw [Rational.value, Rational.value, h1, h2, signed_true, signed_true]
    cases o with
    | Less => exact neg_lt_neg ho
    | Equal => exact congrArg Neg.neg ho.symm
    | Greater => exact neg_lt_neg ho
  · simp only [spec_ok, OrderOf]
    exact (ha.wf.neg_of h1).trans_le (Rational.Wf.nonneg (by simpa using h2))
  · simp only [spec_ok, OrderOf]
    exact (hb.wf.neg_of h2).trans_le (Rational.Wf.nonneg (by simpa using h1))
  · have h1 : a.negative = false := by simpa using h1
    have h2 : b.negative = false := by simpa using h2
    rw [Rational.value, Rational.value, h1, h2, signed_false, signed_false]
    exact compare_magnitudes_spec ha hb

/-! ### Sum, difference, product and quotient -/

theorem sum_spec (s t : Bool) {a b d : math.naturals.Natural} {k : ℕ} (ha : LimbsWithin k a)
    (hb : LimbsWithin k b) (hd : LimbsWithin k d) (h0 : 0 < Natural.value d) (hk : k ≤ 64000) :
    math.rationals.sum s a t b d ⦃ r => Rational.Wf r ∧ Rational.value r =
      (signed s (Natural.value a) + signed t (Natural.value b)) / Natural.value d ⦄ := by
  unfold math.rationals.sum
  have hdk : LimbsWithin (k + 1) d := ⟨hd.wf, by have := hd.length; omega⟩
  split_ifs with h
  · subst h
    step with add_sized ha hb (by omega) as ⟨n, hn, hnv⟩
    step with ratio_spec s hn hdk h0 (by omega) as ⟨r, hr, hrv⟩
    refine ⟨hr, ?_⟩
    rw [hrv, hnv]
    cases s
    · simp
    · simp only [signed_true]; push_cast; ring
  · have hts : t = !s := by cases s <;> cases t <;> simp at h ⊢
    subst hts
    step with compare_natural_spec ha.wf hb.wf as ⟨o, ho⟩
    cases o with
    | Less =>
      simp only [OrderOf] at ho ⊢
      step with subtract_sized hb ha.wf (by omega) as ⟨n, hn, hnv⟩
      step with ratio_spec (!s) hn hd h0 (by omega) as ⟨r, hr, hrv⟩
      refine ⟨hr, ?_⟩
      rw [hrv, hnv, Nat.cast_sub (by omega)]
      cases s <;> simp only [Bool.not_true, Bool.not_false, signed_true, signed_false] <;> ring
    | Equal =>
      simp only [OrderOf] at ho ⊢
      step as ⟨r, hr, hrv⟩
      refine ⟨hr.wf, ?_⟩
      rw [hrv, ho]
      cases s <;> simp
    | Greater =>
      simp only [OrderOf] at ho ⊢
      step with subtract_sized ha hb.wf (by omega) as ⟨n, hn, hnv⟩
      step with ratio_spec s hn hd h0 (by omega) as ⟨r, hr, hrv⟩
      refine ⟨hr, ?_⟩
      rw [hrv, hnv, Nat.cast_sub (by omega)]
      cases s <;> simp only [Bool.not_true, Bool.not_false, signed_true, signed_false] <;> ring

theorem signed_div (s : Bool) (x y : ℚ) : signed s (x / y) = signed s x / y := by
  cases s
  · rfl
  · simp only [signed_true]; ring

theorem signed_mul_signed (s t : Bool) (x y : ℚ) :
    signed s x * signed t y = signed (s != t) (x * y) := by
  cases s <;> cases t <;> simp

theorem sum_signed_spec {a b : math.rationals.Rational} (ha : Operand a) (hb : Operand b) (t : Bool) :
    math.rationals.sum_signed a b t ⦃ e => Exactly (Rational.value a +
      signed t ((Natural.value b.numerator : ℚ) / Natural.value b.denominator)) e ⦄ := by
  unfold math.rationals.sum_signed
  step with multiply_sized ha.numerator hb.denominator (by omega) as ⟨n, hn, hnv⟩
  step with multiply_sized hb.numerator ha.denominator (by omega) as ⟨m, hm, hmv⟩
  step with multiply_sized ha.denominator hb.denominator (by omega) as ⟨d, hd, hdv⟩
  have h0 : 0 < Natural.value d := by rw [hdv]; exact Nat.mul_pos ha.wf.pos hb.wf.pos
  step with sum_spec a.negative t hn hm hd h0 (by omega) as ⟨r, hr, hrv⟩
  apply within_exactly hr
  have h1 : (Natural.value a.denominator : ℚ) ≠ 0 := by exact_mod_cast ha.wf.pos.ne'
  have h2 : (Natural.value b.denominator : ℚ) ≠ 0 := by exact_mod_cast hb.wf.pos.ne'
  rw [hrv, hnv, hmv, hdv, Rational.value]
  push_cast
  cases a.negative <;> cases t <;> simp only [signed_true, signed_false] <;> field_simp

/-- `add` gives the exact sum, or that it is beyond the limit. -/
@[step]
theorem add_spec {a b : math.rationals.Rational} (ha : Operand a) (hb : Operand b) :
    math.rationals.add a b ⦃ e => Exactly (Rational.value a + Rational.value b) e ⦄ :=
  sum_signed_spec ha hb b.negative

/-- `subtract` gives the exact difference, or that it is beyond the limit. -/
@[step]
theorem subtract_spec {a b : math.rationals.Rational} (ha : Operand a) (hb : Operand b) :
    math.rationals.subtract a b ⦃ e => Exactly (Rational.value a - Rational.value b) e ⦄ := by
  unfold math.rationals.subtract
  have h := sum_signed_spec ha hb (decide (¬ b.negative = true))
  have he : signed (decide (¬ b.negative = true))
      ((Natural.value b.numerator : ℚ) / Natural.value b.denominator) = -Rational.value b := by
    rw [Rational.value]
    cases b.negative <;> simp
  rw [he, ← sub_eq_add_neg] at h
  exact h

/-- `multiply` gives the exact product, or that it is beyond the limit. -/
@[step]
theorem multiply_spec {a b : math.rationals.Rational} (ha : Operand a) (hb : Operand b) :
    math.rationals.multiply a b ⦃ e => Exactly (Rational.value a * Rational.value b) e ⦄ := by
  unfold math.rationals.multiply
  step with multiply_sized ha.numerator hb.numerator (by omega) as ⟨n, hn, hnv⟩
  step with multiply_sized ha.denominator hb.denominator (by omega) as ⟨d, hd, hdv⟩
  have h0 : 0 < Natural.value d := by rw [hdv]; exact Nat.mul_pos ha.wf.pos hb.wf.pos
  step with ratio_spec _ hn hd h0 (by omega) as ⟨r, hr, hrv⟩
  apply within_exactly hr
  rw [hrv, hnv, hdv, Rational.value, Rational.value, signed_mul_signed, div_mul_div_comm]
  push_cast
  rfl

/-- `divide` gives the exact quotient, or that it is beyond the limit. -/
@[step]
theorem divide_spec {a b : math.rationals.Rational} (ha : Operand a) (hb : Operand b)
    (hz : Rational.value b ≠ 0) :
    math.rationals.divide a b ⦃ e => Exactly (Rational.value a / Rational.value b) e ⦄ := by
  unfold math.rationals.divide
  have hbn : 0 < Natural.value b.numerator :=
    Nat.pos_of_ne_zero fun h => hz (hb.wf.zero_iff.mpr h)
  step with multiply_sized ha.numerator hb.denominator (by omega) as ⟨n, hn, hnv⟩
  step with multiply_sized ha.denominator hb.numerator (by omega) as ⟨d, hd, hdv⟩
  have h0 : 0 < Natural.value d := by rw [hdv]; exact Nat.mul_pos ha.wf.pos hbn
  step with ratio_spec _ hn hd h0 (by omega) as ⟨r, hr, hrv⟩
  apply within_exactly hr
  rw [hrv, hnv, hdv, Rational.value, Rational.value]
  push_cast
  rw [← div_div_div_eq]
  cases a.negative <;> cases b.negative <;> simp [neg_div, div_neg]

/-! ### Rounding -/

/-- A number rounded to an integer, an exact half away from zero (`CORE.md` 8.2). -/
def roundAway (q : ℚ) : ℤ := if 0 ≤ q then ⌊q + 1 / 2⌋ else ⌈q - 1 / 2⌉

theorem roundAway_nonneg {q : ℚ} (h : 0 ≤ q) : roundAway q = ⌊q + 1 / 2⌋ := ite_eq_left h

theorem roundAway_neg {q : ℚ} (h : ¬ 0 ≤ q) : roundAway q = ⌈q - 1 / 2⌉ := ite_eq_right h

/-- A number rounded to an integer. -/
def roundBy : math.rationals.Rounding → ℚ → ℤ
  | .Down, q => ⌊q⌋
  | .Up, q => ⌈q⌉
  | .Nearest, q => roundAway q

/-- Whether a quotient of natural numbers with a sign is rounded away from zero. -/
def Away (r : math.rationals.Rounding) (s : Bool) (rest b : ℕ) : Prop :=
  match r with
  | .Down => s = true ∧ rest ≠ 0
  | .Up => s = false ∧ rest ≠ 0
  | .Nearest => b ≤ 2 * rest

/-- Rounding a quotient of natural numbers by its remainder. -/
theorem round_quotient (r : math.rationals.Rounding) (s : Bool) {a b k : ℕ} (hb : 0 < b)
    (hk : (Away r s (a % b) b ∧ k = a / b + 1) ∨ (¬ Away r s (a % b) b ∧ k = a / b)) :
    signed s k = roundBy r (signed s ((a : ℚ) / b)) := by
  have hbq : (0 : ℚ) < b := by exact_mod_cast hb
  have hm := Nat.mod_lt a hb
  have he : (a : ℚ) / b = (a / b : ℕ) + ((a % b : ℕ) : ℚ) / b := by
    have h : ((b * (a / b) + a % b : ℕ) : ℚ) = a := by rw [Nat.div_add_mod]
    push_cast at h
    rw [← h]
    field_simp
  generalize a / b = q at *
  generalize a % b = m at *
  have hf0 : 0 ≤ (m : ℚ) / b := by positivity
  have hf1 : (m : ℚ) / b < 1 := by rw [div_lt_one hbq]; exact_mod_cast hm
  have hfz : (m : ℚ) / b = 0 ↔ m = 0 := by
    rw [div_eq_zero_iff]
    simp [hb.ne']
  have hfh : 1 / 2 ≤ (m : ℚ) / b ↔ b ≤ 2 * m := by
    rw [le_div_iff₀ hbq]
    constructor
    · intro h
      have : (b : ℚ) ≤ 2 * m := by linarith
      exact_mod_cast this
    · intro h
      have : (b : ℚ) ≤ 2 * m := by exact_mod_cast h
      linarith
  rw [he]
  generalize (m : ℚ) / b = f at *
  have hq0 : (0 : ℚ) ≤ q := by positivity
  have key : ∃ z : ℤ, signed s (k : ℚ) = z ∧ roundBy r (signed s (q + f)) = z := by
    refine ⟨if s then -(k : ℤ) else k, by cases s <;> simp, ?_⟩
    cases r with
    | Down =>
      cases s with
      | false =>
        simp only [Away, Bool.false_eq_true, false_and, false_or, not_false_eq_true, true_and] at hk
        simp only [roundBy, signed_false, Bool.false_eq_true, ite_false, hk]
        rw [Int.floor_eq_iff]
        push_cast
        constructor <;> linarith
      | true =>
        simp only [Away, true_and] at hk
        simp only [roundBy, signed_true, ite_true]
        rw [Int.floor_eq_iff]
        rcases hk with ⟨hm0, rfl⟩ | ⟨hm0, rfl⟩
        · have : f ≠ 0 := fun h => hm0 (hfz.mp h)
          have : 0 < f := lt_of_le_of_ne hf0 this.symm
          push_cast
          constructor <;> linarith
        · have : f = 0 := hfz.mpr (not_not.mp hm0)
          push_cast
          constructor <;> linarith
    | Up =>
      cases s with
      | true =>
        simp only [Away, Bool.true_eq_false, false_and, false_or, not_false_eq_true, true_and] at hk
        simp only [roundBy, signed_true, ite_true, hk]
        rw [Int.ceil_eq_iff]
        push_cast
        constructor <;> linarith
      | false =>
        simp only [Away, true_and] at hk
        simp only [roundBy, signed_false, Bool.false_eq_true, ite_false]
        rw [Int.ceil_eq_iff]
        rcases hk with ⟨hm0, rfl⟩ | ⟨hm0, rfl⟩
        · have : f ≠ 0 := fun h => hm0 (hfz.mp h)
          have : 0 < f := lt_of_le_of_ne hf0 this.symm
          push_cast
          constructor <;> linarith
        · have : f = 0 := hfz.mpr (not_not.mp hm0)
          push_cast
          constructor <;> linarith
    | Nearest =>
      simp only [Away, ← hfh] at hk
      simp only [roundBy]
      cases s with
      | false =>
        have h0 : (0 : ℚ) ≤ q + f := by linarith
        rw [signed_false, roundAway_nonneg h0]
        simp only [Bool.false_eq_true, ite_false]
        rw [Int.floor_eq_iff]
        rcases hk with ⟨hh, rfl⟩ | ⟨hh, rfl⟩ <;> push_cast at hh ⊢ <;>
          constructor <;> linarith
      | true =>
        simp only [signed_true, ite_true]
        by_cases h0 : 0 ≤ -((q : ℚ) + f)
        · have hq : (q : ℚ) = 0 := by linarith
          have hf : f = 0 := by linarith
          have hqn : q = 0 := by exact_mod_cast hq
          rcases hk with ⟨hh, rfl⟩ | ⟨hh, rfl⟩
          · linarith
          · rw [roundAway_nonneg h0, hq, hf, hqn]
            norm_num
        · rw [roundAway_neg h0, Int.ceil_eq_iff]
          rcases hk with ⟨hh, rfl⟩ | ⟨hh, rfl⟩ <;> push_cast at hh ⊢ <;>
            constructor <;> linarith
  obtain ⟨z, h1, h2⟩ := key
  rw [h1, h2]

theorem at_least_half_spec {r b : math.naturals.Natural} {k : ℕ} (hr : LimbsWithin k r) (hb : Natural.Wf b)
    (hk : k ≤ 65000) : math.rationals.at_least_half r b ⦃ c => c = true ↔
      Natural.value b ≤ 2 * Natural.value r ⦄ := by
  unfold math.rationals.at_least_half
  have := usize_large
  have := hr.length
  step as ⟨d, hd, hdv⟩
  step with compare_natural_spec hd hb as ⟨o, ho⟩
  rw [hdv] at ho
  cases o with
  | Less => simp only [OrderOf] at ho; simp; omega
  | Equal => simp only [OrderOf] at ho; simp; omega
  | Greater => simp only [OrderOf] at ho; simp; omega

theorem goes_away_spec (m : math.rationals.Rounding) (s : Bool) {r b : math.naturals.Natural} {k : ℕ}
    (hr : LimbsWithin k r) (hb : Natural.Wf b) (hk : k ≤ 65000) :
    math.rationals.goes_away m s r b ⦃ c => c = true ↔
      Away m s (Natural.value r) (Natural.value b) ⦄ := by
  unfold math.rationals.goes_away
  cases m with
  | Down =>
    simp only
    cases s with
    | true =>
      simp only [ite_true]
      step with is_zero_spec hr.wf as ⟨z, hz⟩
      simp [Away, ← hz]
    | false => simp [Away]
  | Up =>
    simp only
    cases s with
    | true => simp [Away]
    | false =>
      simp only [Bool.false_eq_true, ite_false]
      step with is_zero_spec hr.wf as ⟨z, hz⟩
      simp [Away, ← hz]
  | Nearest => exact at_least_half_spec hr hb hk

theorem rounded_spec (m : math.rationals.Rounding) (s : Bool) {a b : math.naturals.Natural} {k : ℕ}
    (ha : LimbsWithin k a) (hb : Natural.Wf b) (h0 : 0 < Natural.value b) (hk : k ≤ 64000) :
    math.rationals.rounded m s a b ⦃ r => LimbsWithin (k + 1) r ∧
      signed s (Natural.value r) =
        roundBy m (signed s ((Natural.value a : ℚ) / Natural.value b)) ∧
      Natural.value r ≤ Natural.value a ⦄ := by
  unfold math.rationals.rounded math.rationals.away
  have hu := usize_large
  step with divide_sized ha hb h0 (by omega) as ⟨d, hq, hr, hqv, hrv⟩
  step with goes_away_spec m s hr hb (by omega) as ⟨c, hc⟩
  rw [hrv] at hc
  have hdiv : Natural.value a / Natural.value b ≤ Natural.value a := Nat.div_le_self _ _
  split_ifs with h
  · step as ⟨o, ho, hov⟩
    have ho1 : LimbsWithin k o ∨ k = 0 := by
      rcases Nat.eq_zero_or_pos k with hk0 | hk0
      · exact .inr hk0
      · left
        refine LimbsWithin.of_lt ho ?_
        rw [hov]
        exact Nat.one_lt_pow (by omega) (by decide)
    have hne : Natural.value a % Natural.value b ≠ 0 := by
      intro hz
      have := hc.mp h
      rw [hz] at this
      cases m <;> simp [Away] at this
      omega
    have hle : Natural.value a / Natural.value b + 1 ≤ Natural.value a := by
      have h2 : 2 ≤ Natural.value b := by
        by_contra hn
        rw [show Natural.value b = 1 by omega, Nat.mod_one] at hne
        exact hne rfl
      have h3 : Natural.value a / Natural.value b ≤ Natural.value a / 2 :=
        Nat.div_le_div_left h2 (by omega)
      have h4 : Natural.value a ≠ 0 := by
        intro hz
        rw [hz, Nat.zero_mod] at hne
        exact hne rfl
      have h5 : Natural.value a = 1 → Natural.value a / Natural.value b = 0 := by
        intro h1
        rw [h1]
        exact Nat.div_eq_of_lt (by omega)
      omega
    have ho1 : LimbsWithin k o := by
      rcases ho1 with ho1 | hk0
      · exact ho1
      · have := ha.lt
        rw [hk0] at this
        simp at this
        omega
    step with add_sized hq ho1 (by omega) as ⟨r, hrs, hrv'⟩
    rw [hqv, hov] at hrv'
    refine ⟨hrs, round_quotient m s h0 (.inl ⟨hc.mp h, hrv'⟩), by omega⟩
  · simp only [spec_ok]
    refine ⟨⟨hq.wf, by have := hq.length; omega⟩,
      round_quotient m s h0 (.inr ⟨fun hx => h (hc.mpr hx), hqv⟩), by omega⟩

theorem round_to_spec (m : math.rationals.Rounding) {a s : math.rationals.Rational} (ha : Operand a)
    (hs : Operand s) (h0 : 0 < Rational.value s) :
    math.rationals.round_to m a s ⦃ e => Exactly
      (roundBy m (Rational.value a / Rational.value s) * Rational.value s) e ⦄ := by
  unfold math.rationals.round_to
  have hsn : 0 < Natural.value s.numerator :=
    Nat.pos_of_ne_zero fun h => h0.ne' (hs.wf.zero_iff.mpr h)
  have hneg : s.negative = false := by
    by_contra hn
    have := hs.wf.neg_of (by simpa using hn)
    linarith
  step with multiply_sized ha.numerator hs.denominator (by omega) as ⟨n, hn, hnv⟩
  step with multiply_sized ha.denominator hs.numerator (by omega) as ⟨d, hd, hdv⟩
  have hd0 : 0 < Natural.value d := by rw [hdv]; exact Nat.mul_pos ha.wf.pos hsn
  step with rounded_spec m a.negative hn hd.wf hd0 (by omega) as ⟨q, hq, hqv, _⟩
  step with multiply_sized hq hs.numerator (by omega) as ⟨p, hp, hpv⟩
  step as ⟨c, hc⟩
  subst hc
  have hsd : LimbsWithin (1024 + 1024 + 1 + 1024) s.denominator :=
    ⟨hs.wf.denominator, by have := hs.denominator.length; omega⟩
  step with ratio_spec a.negative hp hsd hs.wf.pos (by omega) as ⟨r, hr, hrv⟩
  apply within_exactly hr
  have hsv : Rational.value s = (Natural.value s.numerator : ℚ) / Natural.value s.denominator := by
    rw [Rational.value, hneg, signed_false]
  have hav : Rational.value a / Rational.value s =
      signed a.negative ((Natural.value n : ℚ) / Natural.value d) := by
    rw [hsv, Rational.value, ← signed_div, div_div_div_eq, hnv, hdv]
    push_cast
    rfl
  rw [hrv, hpv, hav, ← hqv, hsv]
  push_cast
  cases a.negative <;> simp only [signed_true, signed_false] <;> ring

/-- `round` gives the exact multiple of the step, an exact half away from zero, or that it is
beyond the limit. -/
@[step]
theorem round_spec {a s : math.rationals.Rational} (ha : Operand a) (hs : Operand s)
    (h0 : 0 < Rational.value s) : math.rationals.round a s ⦃ e => Exactly
      (roundAway (Rational.value a / Rational.value s) * Rational.value s) e ⦄ :=
  round_to_spec .Nearest ha hs h0

/-- `floor` gives the exact multiple of the step, or that it is beyond the limit. -/
@[step]
theorem floor_spec {a s : math.rationals.Rational} (ha : Operand a) (hs : Operand s)
    (h0 : 0 < Rational.value s) : math.rationals.floor a s ⦃ e => Exactly
      (⌊Rational.value a / Rational.value s⌋ * Rational.value s) e ⦄ :=
  round_to_spec .Down ha hs h0

/-- `ceiling` gives the exact multiple of the step, or that it is beyond the limit. -/
@[step]
theorem ceiling_spec {a s : math.rationals.Rational} (ha : Operand a) (hs : Operand s)
    (h0 : 0 < Rational.value s) : math.rationals.ceiling a s ⦃ e => Exactly
      (⌈Rational.value a / Rational.value s⌉ * Rational.value s) e ⦄ :=
  round_to_spec .Up ha hs h0

/-- `floor_integer` gives the exact floor, which is within the limit. -/
@[step]
theorem floor_integer_spec {a : math.rationals.Rational} (ha : Operand a) :
    math.rationals.floor_integer a ⦃ r => Operand r ∧ Rational.value r = ⌊Rational.value a⌋ ⦄ := by
  unfold math.rationals.floor_integer
  step with rounded_spec .Down a.negative ha.numerator ha.wf.denominator ha.wf.pos (by omega)
    as ⟨q, hq, hqv, hle⟩
  have h1 := (ha.wf.fits_iff.mp ha.fits).1
  step with whole_operand a.negative hq.wf (by omega) as ⟨r, hr, hrv⟩
  exact ⟨hr, by rw [hrv, hqv]; rfl⟩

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

/-- `modulo` gives exactly `a - b * ⌊a / b⌋`, or that it is beyond the limit. -/
@[step]
theorem modulo_spec {a b : math.rationals.Rational} (ha : Operand a) (hb : Operand b)
    (hz : Rational.value b ≠ 0) : math.rationals.modulo a b ⦃ e => Exactly
      (Rational.value a - Rational.value b * ⌊Rational.value a / Rational.value b⌋) e ⦄ := by
  unfold math.rationals.modulo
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
  have hav : Rational.value a = signed a.negative ((Natural.value n : ℚ) / Natural.value c) := by
    have h2 : (Natural.value b.denominator : ℚ) ≠ 0 := by exact_mod_cast hb.wf.pos.ne'
    rw [Rational.value, hnv, hcv]
    push_cast
    rw [mul_div_mul_right _ _ h2]
  have hbv : Rational.value b = signed b.negative ((Natural.value d : ℚ) / Natural.value c) := by
    have h2 : (Natural.value a.denominator : ℚ) ≠ 0 := by exact_mod_cast ha.wf.pos.ne'
    rw [Rational.value, hdv, hcv]
    push_cast
    rw [mul_comm (Natural.value a.denominator : ℚ), mul_div_mul_right _ _ h2]
  have hcq : (Natural.value c : ℚ) ≠ 0 := by exact_mod_cast hc0.ne'
  have hdq : (Natural.value d : ℚ) ≠ 0 := by exact_mod_cast hd0.ne'
  have hab : Rational.value a / Rational.value b =
      signed (a.negative != b.negative) ((Natural.value n : ℚ) / Natural.value d) := by
    rw [hav, hbv]
    cases a.negative <;> cases b.negative <;> simp only [bne_self_eq_false, Bool.bne_false,
      Bool.bne_true, Bool.not_false, signed_true, signed_false] <;> field_simp
  have hnd : (Natural.value n : ℚ) = Natural.value d * (Natural.value n / Natural.value d : ℕ) +
      Natural.value q.remainder := by
    rw [hrv]
    exact_mod_cast (Nat.div_add_mod _ _).symm
  rw [hab, hrvv, hav, hbv]
  generalize Natural.value n = N at *
  generalize Natural.value d = D at *
  generalize Natural.value c = C at *
  generalize Natural.value x = X at *
  have hmod := Nat.mod_lt N hd0
  rw [hrv] at hnd hxv
  by_cases hs : a.negative = b.negative
  · have hb : (a.negative != b.negative) = false := by simp [hs]
    simp only [hs, decide_true, true_or, ite_true] at hxv
    have hr := round_quotient .Down false (a := N) (k := N / D) hd0 (.inr ⟨by simp [Away], rfl⟩)
    simp only [roundBy, signed_false] at hr
    rw [hb, signed_false, ← hr, hs, hnd, hxv]
    cases b.negative <;> simp only [signed_true, signed_false] <;> field_simp <;> ring
  · have hb : (a.negative != b.negative) = true := by simp [hs]
    have ha : a.negative = !b.negative := by
      cases hx : a.negative <;> cases hy : b.negative <;> simp [hx, hy] at hs ⊢
    simp only [hs, decide_false, Bool.false_eq_true, false_or] at hxv
    by_cases h0 : N % D = 0
    · rw [ite_eq_left h0] at hxv
      have hr := round_quotient .Down true (a := N) (k := N / D) hd0
        (.inr ⟨by simp [Away, h0], rfl⟩)
      simp only [roundBy, signed_true] at hr
      rw [hb, signed_true, ← hr, ha, hnd, hxv, h0]
      cases b.negative <;> simp only [Bool.not_true, Bool.not_false, signed_true, signed_false,
        Nat.cast_zero] <;> field_simp <;> ring
    · rw [ite_eq_right h0] at hxv
      have hr := round_quotient .Down true (a := N) (k := N / D + 1) hd0
        (.inl ⟨by simp [Away, h0], rfl⟩)
      simp only [roundBy, signed_true] at hr
      rw [hb, signed_true, ← hr, ha, hnd, hxv, Nat.cast_sub (by omega)]
      cases b.negative <;> simp only [Bool.not_true, Bool.not_false, signed_true, signed_false,
        Nat.cast_add, Nat.cast_one] <;> field_simp <;> ring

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

theorem power_is_negative_spec {a : math.rationals.Rational} (e : math.rationals.Rational) :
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

/-- `power` gives the exact power, or that it is beyond the limit. -/
@[step]
theorem power_spec {a e : math.rationals.Rational} (ha : Operand a) (he : Operand e) {k : ℤ}
    (hk : Rational.value e = k) (hz : Rational.value a ≠ 0 ∨ 0 ≤ k) :
    math.rationals.power a e ⦃ x => Exactly (Rational.value a ^ k) x ⦄ := by
  unfold math.rationals.power
  have haf := ha.wf.fits_iff.mp ha.fits
  have hef := he.wf.fits_iff.mp he.fits
  step with power_natural_spec ha.wf.numerator he.wf.numerator haf.1 hef.1 as ⟨u, hu⟩
  step with power_natural_spec ha.wf.denominator he.wf.numerator haf.2 hef.1 as ⟨v, hv⟩
  step with power_is_negative_spec (a := a) e as ⟨s, hs⟩
  have hkn : k = if e.negative then -(Natural.value e.numerator : ℤ)
      else Natural.value e.numerator := by
    rw [← he.wf.num, hk, Rat.num_intCast]
  have hcop : Nat.Coprime (Natural.value a.numerator ^ Natural.value e.numerator)
      (Natural.value a.denominator ^ Natural.value e.numerator) :=
    Nat.Coprime.pow _ _ ha.wf.coprime
  have hpow : Rational.value a ^ Natural.value e.numerator = signed s
      (((Natural.value a.numerator ^ Natural.value e.numerator : ℕ) : ℚ) /
        ((Natural.value a.denominator ^ Natural.value e.numerator : ℕ) : ℚ)) := by
    rw [Rational.value, signed_pow, ← hs, div_pow]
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
    have hval : Rational.value a ^ k = signed s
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

end Lemma.Proofs
