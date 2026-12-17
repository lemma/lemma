module
public import Proofs.Math.WideGcd

/-! Rational numbers (`engine/src/core/math/rationals.rs`) in their two forms: the sign, the numerator and
the denominator of a representation, whichever its form, what is true of them when it is well
formed, and that a number has one well formed representation. -/

@[expose] public section

open Aeneas Aeneas.Std Result ControlFlow WP

namespace Lemma.Proofs

/-! ### Signs -/

@[simp] theorem signed_true (x : ℚ) : signed true x = -x := rfl

@[simp] theorem signed_false (x : ℚ) : signed false x = x := rfl

@[simp] theorem signed_zero (s : Bool) : signed s 0 = 0 := by cases s <;> simp

theorem signed_div (s : Bool) (x y : ℚ) : signed s (x / y) = signed s x / y := by
  cases s
  · rfl
  · simp only [signed_true]; ring

theorem signed_mul_signed (s t : Bool) (x y : ℚ) :
    signed s x * signed t y = signed (s != t) (x * y) := by
  cases s <;> cases t <;> simp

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

/-- Two numbers in lowest terms with signs, zero without one, are equal exactly when their signs,
numerators and denominators are. -/
theorem signed_eq {s t : Bool} {n d m e : ℕ} (hd : 0 < d) (hc : Nat.Coprime n d)
    (hs : s = true → n ≠ 0) (he : 0 < e) (hc' : Nat.Coprime m e) (ht : t = true → m ≠ 0)
    (h : signed s ((n : ℚ) / d) = signed t ((m : ℚ) / e)) : s = t ∧ n = m ∧ d = e := by
  have hn := congrArg Rat.num h
  have hd' := congrArg Rat.den h
  rw [(signed_num_den s hd hc).1, (signed_num_den t he hc').1] at hn
  rw [(signed_num_den s hd hc).2, (signed_num_den t he hc').2] at hd'
  refine ⟨?_, ?_, hd'⟩ <;>
    cases s <;> cases t <;> simp at hn hs ht ⊢ <;> omega

/-! ### Results of exact arithmetic -/

/-- A result of exact arithmetic (`exact`): the number, within the limit, or that it is
beyond the limit. -/
def Exactly (q : ℚ) : math.rationals.Exact → Prop
  | .Value r => Rational.Wf r ∧ Rational.value r = q ∧ InLimit q
  | .TooLarge => ¬ InLimit q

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

/-! ### The sign, the numerator and the denominator of either form -/

/-- Whether a representation is of a number below zero, by its sign. -/
def Rational.negativeOf : math.rationals.Rational → Bool
  | .Small a => decide (a.numerator.val < 0)
  | .Large a => a.negative

/-- The magnitude of the numerator of a representation. -/
def Rational.numeratorOf : math.rationals.Rational → ℕ
  | .Small a => a.numerator.val.natAbs
  | .Large a => Natural.value a.numerator

/-- The magnitude of the denominator of a representation. -/
def Rational.denominatorOf : math.rationals.Rational → ℕ
  | .Small a => a.denominator.val.natAbs
  | .Large a => Natural.value a.denominator

theorem Small.value_eq {a : math.rationals.Small} (h : 0 < a.denominator.val) :
    Small.value a = signed (decide (a.numerator.val < 0))
      ((a.numerator.val.natAbs : ℚ) / a.denominator.val.natAbs) := by
  unfold Small.value
  have hd : ((a.denominator.val.natAbs : ℕ) : ℚ) = (a.denominator.val : ℚ) := by
    rw [Nat.cast_natAbs, abs_of_pos h]
  rw [hd, Nat.cast_natAbs]
  by_cases hn : a.numerator.val < 0
  · rw [decide_eq_true hn, signed_true, abs_of_neg hn]
    push_cast
    ring
  · rw [decide_eq_false hn, signed_false, abs_of_nonneg (by omega)]

theorem Rational.Wf.value_eq {a : math.rationals.Rational} (h : Rational.Wf a) :
    Rational.value a = signed (Rational.negativeOf a)
      ((Rational.numeratorOf a : ℚ) / Rational.denominatorOf a) := by
  cases a with
  | Small x => exact Small.value_eq (Small.Wf.pos h)
  | Large x => rfl

theorem Rational.Wf.pos {a : math.rationals.Rational} (h : Rational.Wf a) :
    0 < Rational.denominatorOf a := by
  cases a with
  | Small x => have := Small.Wf.pos h; simp only [Rational.denominatorOf]; omega
  | Large x => exact h.1.pos

theorem Rational.Wf.coprime {a : math.rationals.Rational} (h : Rational.Wf a) :
    Nat.Coprime (Rational.numeratorOf a) (Rational.denominatorOf a) := by
  cases a with
  | Small x => exact Small.Wf.coprime h
  | Large x => exact h.1.coprime

theorem Rational.Wf.sign {a : math.rationals.Rational} (h : Rational.Wf a) :
    Rational.negativeOf a = true → Rational.numeratorOf a ≠ 0 := by
  cases a with
  | Small x =>
    simp only [Rational.negativeOf, Rational.numeratorOf, decide_eq_true_eq]
    omega
  | Large x => exact h.1.sign

/-- The small form is the form of exactly the numbers whose numerator and denominator are below
`2^127`. -/
theorem Rational.Wf.small_iff {a : math.rationals.Rational} (h : Rational.Wf a) :
    (∃ x, a = .Small x) ↔
      Rational.numeratorOf a < smallBound ∧ Rational.denominatorOf a < smallBound := by
  cases a with
  | Small x => exact ⟨fun _ => ⟨Small.Wf.numerator h, Small.Wf.denominator h⟩, fun _ => ⟨x, rfl⟩⟩
  | Large x =>
    constructor
    · rintro ⟨y, hy⟩; cases hy
    · intro hb; exact absurd hb h.2

theorem Rational.Wf.num {a : math.rationals.Rational} (h : Rational.Wf a) :
    (Rational.value a).num = if Rational.negativeOf a then -(Rational.numeratorOf a : ℤ)
      else Rational.numeratorOf a := by
  rw [h.value_eq]; exact (signed_num_den _ h.pos h.coprime).1

theorem Rational.Wf.den {a : math.rationals.Rational} (h : Rational.Wf a) :
    (Rational.value a).den = Rational.denominatorOf a := by
  rw [h.value_eq]; exact (signed_num_den _ h.pos h.coprime).2

/-- The sign, the numerator and the denominator of well formed representations of a number are
the same. -/
theorem Rational.Wf.same {a b : math.rationals.Rational} (ha : Rational.Wf a)
    (hb : Rational.Wf b) (h : Rational.value a = Rational.value b) :
    Rational.negativeOf a = Rational.negativeOf b ∧
      Rational.numeratorOf a = Rational.numeratorOf b ∧
      Rational.denominatorOf a = Rational.denominatorOf b := by
  rw [ha.value_eq, hb.value_eq] at h
  exact signed_eq ha.pos ha.coprime ha.sign hb.pos hb.coprime hb.sign h

/-- Two well formed numbers are equal exactly when their values are: a number has one well formed
representation. -/
theorem Rational.eq_iff {a b : math.rationals.Rational} (ha : Rational.Wf a) (hb : Rational.Wf b) :
    a = b ↔ Rational.value a = Rational.value b := by
  constructor
  · rintro rfl; rfl
  · intro h
    obtain ⟨hs, hn, hd⟩ := ha.same hb h
    have hsa := ha.small_iff
    have hsb := hb.small_iff
    rw [hn, hd, ← hsb] at hsa
    cases a with
    | Small x =>
      cases b with
      | Small y =>
        simp only [Rational.negativeOf, Rational.numeratorOf, Rational.denominatorOf,
          decide_eq_decide] at hs hn hd
        have hx := Small.Wf.pos ha
        have hy := Small.Wf.pos hb
        have h1 : x.numerator = y.numerator := IScalar.eq_of_val_eq (by omega)
        have h2 : x.denominator = y.denominator := IScalar.eq_of_val_eq (by omega)
        obtain ⟨n, d⟩ := x
        obtain ⟨n', d'⟩ := y
        simp only at h1 h2
        rw [h1, h2]
      | Large y => exact absurd (hsa.mp ⟨x, rfl⟩) (by rintro ⟨z, hz⟩; cases hz)
    | Large x =>
      cases b with
      | Small y => exact absurd (hsa.mpr ⟨y, rfl⟩) (by rintro ⟨z, hz⟩; cases hz)
      | Large y =>
        simp only [Rational.negativeOf, Rational.numeratorOf, Rational.denominatorOf] at hs hn hd
        obtain ⟨s, n, d⟩ := x
        obtain ⟨s', n', d'⟩ := y
        simp only at hs hn hd
        have e1 : n = n' := (Natural.eq_iff ha.1.numerator hb.1.numerator).mpr hn
        have e2 : d = d' := (Natural.eq_iff ha.1.denominator hb.1.denominator).mpr hd
        rw [e1, e2, hs]

theorem Rational.Wf.fits_iff {a : math.rationals.Rational} (h : Rational.Wf a) :
    InLimit (Rational.value a) ↔ Rational.numeratorOf a < limit ∧
      Rational.denominatorOf a < limit := by
  rw [h.value_eq]; exact fits_signed _ h.pos h.coprime

theorem Rational.Wf.zero_iff {a : math.rationals.Rational} (h : Rational.Wf a) :
    Rational.value a = 0 ↔ Rational.numeratorOf a = 0 := by
  have hd := h.pos
  rw [h.value_eq]
  cases Rational.negativeOf a <;> simp <;> omega

theorem Rational.Wf.nonneg {a : math.rationals.Rational} (h : Rational.Wf a)
    (hn : Rational.negativeOf a = false) : 0 ≤ Rational.value a := by
  rw [h.value_eq, hn, signed_false]
  positivity

theorem Rational.Wf.neg_of {a : math.rationals.Rational} (h : Rational.Wf a)
    (hn : Rational.negativeOf a = true) : Rational.value a < 0 := by
  have h1 : (0 : ℚ) < Rational.numeratorOf a := by
    exact_mod_cast Nat.pos_of_ne_zero (h.sign hn)
  have h2 : (0 : ℚ) < Rational.denominatorOf a := by exact_mod_cast h.pos
  rw [h.value_eq, hn, signed_true, neg_lt_zero]
  positivity

theorem Rational.Wf.negative_iff {a : math.rationals.Rational} (h : Rational.Wf a) :
    Rational.negativeOf a = true ↔ Rational.value a < 0 := by
  constructor
  · exact h.neg_of
  · intro hl
    by_contra hn
    have := h.nonneg (by simpa using hn)
    linarith

theorem Rational.Wf.integer_iff {a : math.rationals.Rational} (ha : Rational.Wf a) :
    Rational.denominatorOf a = 1 ↔ ∃ n : ℤ, Rational.value a = n := by
  rw [← ha.den]
  constructor
  · intro h
    exact ⟨_, (Rat.den_eq_one_iff _).mp h |>.symm⟩
  · rintro ⟨n, hn⟩
    rw [hn]
    exact Rat.den_intCast n

/-! ### Parts -/

theorem Parts.Wf.num {a : math.rationals.Parts} (h : Parts.Wf a) :
    (Parts.value a).num = if a.negative then -(Natural.value a.numerator : ℤ)
      else Natural.value a.numerator := (signed_num_den _ h.pos h.coprime).1

theorem Parts.Wf.den {a : math.rationals.Parts} (h : Parts.Wf a) :
    (Parts.value a).den = Natural.value a.denominator := (signed_num_den _ h.pos h.coprime).2

theorem Parts.Wf.fits_iff {a : math.rationals.Parts} (h : Parts.Wf a) :
    InLimit (Parts.value a) ↔ Natural.value a.numerator < limit ∧
      Natural.value a.denominator < limit := fits_signed _ h.pos h.coprime

theorem Parts.Wf.zero_iff {a : math.rationals.Parts} (h : Parts.Wf a) :
    Parts.value a = 0 ↔ Natural.value a.numerator = 0 := by
  have hd := h.pos
  unfold Parts.value
  cases a.negative <;> simp <;> omega

theorem Parts.nonneg {a : math.rationals.Parts} (h : a.negative = false) :
    0 ≤ Parts.value a := by
  unfold Parts.value
  rw [h, signed_false]
  positivity

theorem Parts.Wf.neg_of {a : math.rationals.Parts} (h : Parts.Wf a)
    (hn : a.negative = true) : Parts.value a < 0 := by
  have h1 : (0 : ℚ) < Natural.value a.numerator := by
    exact_mod_cast Nat.pos_of_ne_zero (h.sign hn)
  have h2 : (0 : ℚ) < Natural.value a.denominator := by exact_mod_cast h.pos
  unfold Parts.value
  rw [hn, signed_true, neg_lt_zero]
  positivity

/-- Parts that are the sign, the numerator and the denominator of a representation stand for its
number. -/
structure PartsOf (a : math.rationals.Rational) (p : math.rationals.Parts) : Prop where
  wf : Parts.Wf p
  negative : p.negative = Rational.negativeOf a
  numerator : Natural.value p.numerator = Rational.numeratorOf a
  denominator : Natural.value p.denominator = Rational.denominatorOf a

theorem PartsOf.value {a : math.rationals.Rational} {p : math.rationals.Parts}
    (ha : Rational.Wf a) (h : PartsOf a p) : Parts.value p = Rational.value a := by
  rw [ha.value_eq, Parts.value, h.negative, h.numerator, h.denominator]

/-! ### Sizes -/

/-- A well formed natural number of at most a number of limbs. -/
structure LimbsWithin (k : ℕ) (a : math.naturals.Natural) : Prop where
  wf : Natural.Wf a
  length : a.limbs.val.length ≤ k

theorem LimbsWithin.of_lt {k : ℕ} {a : math.naturals.Natural} (h : Natural.Wf a)
    (hv : Natural.value a < base ^ k) : LimbsWithin k a := ⟨h, (Natural.length_iff h).mpr hv⟩

theorem LimbsWithin.lt {k : ℕ} {a : math.naturals.Natural} (h : LimbsWithin k a) :
    Natural.value a < base ^ k := (Natural.length_iff h.wf).mp h.length

theorem LimbsWithin.mono {k l : ℕ} {a : math.naturals.Natural} (h : LimbsWithin k a)
    (hl : k ≤ l) : LimbsWithin l a := ⟨h.wf, le_trans h.length hl⟩

theorem usize_large : 65536 < Usize.max := by scalar_tac

theorem multiply_sized {a b : math.naturals.Natural} {k l : ℕ} (ha : LimbsWithin k a) (hb : LimbsWithin l b)
    (h : k + l ≤ 50000002) : math.naturals.multiply a b ⦃ r => LimbsWithin (k + l) r ∧
      Natural.value r = Natural.value a * Natural.value b ⦄ := by
  have : 50000002 < Usize.max := by scalar_tac
  have h1 := ha.length
  have h2 := hb.length
  step as ⟨r, hr, hv⟩
  refine ⟨LimbsWithin.of_lt hr ?_, hv⟩
  rw [hv, Nat.pow_add]
  exact Nat.mul_lt_mul'' ha.lt hb.lt

theorem add_sized {a b : math.naturals.Natural} {k : ℕ} (ha : LimbsWithin k a) (hb : LimbsWithin k b)
    (h : k + 1 ≤ 50000002) : math.naturals.add a b ⦃ r => LimbsWithin (k + 1) r ∧
      Natural.value r = Natural.value a + Natural.value b ⦄ := by
  have : 50000002 < Usize.max := by scalar_tac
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
    (h0 : 0 < Natural.value b) (h : k ≤ 50000001) : math.naturals.divide a b ⦃ d =>
      LimbsWithin k d.quotient ∧ LimbsWithin k d.remainder ∧
      Natural.value d.quotient = Natural.value a / Natural.value b ∧
      Natural.value d.remainder = Natural.value a % Natural.value b ⦄ := by
  have : 50000002 < Usize.max := by scalar_tac
  have h1 := ha.length
  have h2 := ha.lt
  step with divide_natural_spec ha.wf hb h0 (by omega) as ⟨d, hq, hr, hqv, hrv⟩
  refine ⟨LimbsWithin.of_lt hq ?_, LimbsWithin.of_lt hr ?_, hqv, hrv⟩
  · rw [hqv]; exact lt_of_le_of_lt (Nat.div_le_self _ _) h2
  · rw [hrv]; exact lt_of_le_of_lt (Nat.mod_le _ _) h2

/-- Parts of an operand: well formed and within the limit. -/
structure Parts.Operand (a : math.rationals.Parts) : Prop where
  wf : Parts.Wf a
  fits : InLimit (Parts.value a)

theorem Parts.Operand.numerator {a : math.rationals.Parts} (h : Parts.Operand a) :
    LimbsWithin 1024 a.numerator :=
  ⟨h.wf.numerator, (Natural.lt_limit h.wf.numerator).mpr (h.wf.fits_iff.mp h.fits).1⟩

theorem Parts.Operand.denominator {a : math.rationals.Parts} (h : Parts.Operand a) :
    LimbsWithin 1024 a.denominator :=
  ⟨h.wf.denominator, (Natural.lt_limit h.wf.denominator).mpr (h.wf.fits_iff.mp h.fits).2⟩

theorem PartsOf.operand {a : math.rationals.Rational} {p : math.rationals.Parts}
    (ha : Operand a) (h : PartsOf a p) : Parts.Operand p :=
  ⟨h.wf, by rw [h.value ha.wf]; exact ha.fits⟩

end Lemma.Proofs
