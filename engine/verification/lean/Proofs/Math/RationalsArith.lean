module
public import Proofs.Math.RationalsMake

/-! Rational numbers (`engine/src/core/math/rationals.rs`): order, sum, difference, product and quotient,
of two numbers in the small form on machine numbers below `2^256`, and otherwise on parts. -/

@[expose] public section

open Aeneas Aeneas.Std Result ControlFlow WP

namespace Lemma.Proofs

/-! ### Numbers in the small form -/

/-- The sign of a number in the small form. -/
def Small.sign (x : math.rationals.Small) : Bool := decide (x.numerator.val < 0)

/-- The magnitude of the numerator of a number in the small form. -/
def Small.num (x : math.rationals.Small) : ℕ := x.numerator.val.natAbs

/-- The denominator of a number in the small form. -/
def Small.den (x : math.rationals.Small) : ℕ := x.denominator.val.natAbs

theorem Small.Wf.value {x : math.rationals.Small} (h : Small.Wf x) :
    Small.value x = signed (Small.sign x) ((Small.num x : ℚ) / Small.den x) := Small.value_eq h.pos

theorem Small.Wf.num_lt {x : math.rationals.Small} (h : Small.Wf x) : Small.num x < 2 ^ 127 :=
  h.numerator

theorem Small.Wf.den_lt {x : math.rationals.Small} (h : Small.Wf x) : Small.den x < 2 ^ 127 :=
  h.denominator

theorem Small.Wf.den_pos {x : math.rationals.Small} (h : Small.Wf x) : 0 < Small.den x := by
  have := h.pos; unfold Small.den; omega

theorem Small.sign_nonzero (x : math.rationals.Small) :
    Small.sign x = true → Small.num x ≠ 0 := by
  unfold Small.sign Small.num; simp only [decide_eq_true_eq]; omega

theorem i128_negative (x : I128) : decide (x < 0#i128) = decide (x.val < 0) := by
  apply decide_eq_decide.mpr
  constructor <;> intro h <;> scalar_tac

/-- A product of two numbers below `2^127`. -/
theorem lt_254 {a b : ℕ} (ha : a < 2 ^ 127) (hb : b < 2 ^ 127) : a * b < 2 ^ 254 := by
  have := Nat.mul_lt_mul'' ha hb
  rw [← pow_add] at this
  exact this

@[step]
theorem cross_spec {x y : math.rationals.Small} (hx : Small.Wf x) (hy : Small.Wf y) :
    math.rationals.cross x y ⦃ w => Wide.value w = Small.num x * Small.den y ⦄ := by
  unfold math.rationals.cross
  step with magnitude_of_spec x.numerator hx.numerator as ⟨i, hi⟩
  have hd := hcast_u128 y.denominator (by have := hy.pos; omega)
  simp only [lift, bind_ok]
  step as ⟨w, hw⟩
  rw [hw, hi]
  unfold Small.num Small.den
  congr 1
  omega

@[step]
theorem denominators_spec {x y : math.rationals.Small} (hx : Small.Wf x) (hy : Small.Wf y) :
    math.rationals.denominators x y ⦃ w => Wide.value w = Small.den x * Small.den y ⦄ := by
  unfold math.rationals.denominators
  have hd := hcast_u128 x.denominator (by have := hx.pos; omega)
  have hd' := hcast_u128 y.denominator (by have := hy.pos; omega)
  simp only [lift, bind_ok]
  step as ⟨w, hw⟩
  rw [hw]
  unfold Small.den
  congr 1 <;> omega

/-! ### Algebra of signed quotients -/

theorem signed_add_div (s t : Bool) {n d m e : ℕ} (hd : d ≠ 0) (he : e ≠ 0) :
    signed s ((n : ℚ) / d) + signed t ((m : ℚ) / e) =
      (signed s ((n * e : ℕ) : ℚ) + signed t ((m * d : ℕ) : ℚ)) / ((d * e : ℕ) : ℚ) := by
  have h1 : (d : ℚ) ≠ 0 := by exact_mod_cast hd
  have h2 : (e : ℚ) ≠ 0 := by exact_mod_cast he
  push_cast
  cases s <;> cases t <;> simp only [signed_true, signed_false] <;> field_simp

theorem signed_mul_div (s t : Bool) (n d m e : ℕ) :
    signed s ((n : ℚ) / d) * signed t ((m : ℚ) / e) =
      signed (s != t) (((n * m : ℕ) : ℚ) / ((d * e : ℕ) : ℚ)) := by
  rw [signed_mul_signed, div_mul_div_comm]
  push_cast
  rfl

theorem signed_div_div (s t : Bool) (n d m e : ℕ) :
    signed s ((n : ℚ) / d) / signed t ((m : ℚ) / e) =
      signed (s != t) (((n * e : ℕ) : ℚ) / ((d * m : ℕ) : ℚ)) := by
  push_cast
  rw [← div_div_div_eq]
  cases s <;> cases t <;> simp [neg_div, div_neg]

/-! ### Order -/

theorem compare_small_spec {x y : math.rationals.Small} (hx : Small.Wf x) (hy : Small.Wf y) :
    math.rationals.compare_small x y ⦃ o => OrderOf (Small.value x) (Small.value y) o ⦄ := by
  unfold math.rationals.compare_small
  have h1 : (0 : ℚ) < Small.den x := by exact_mod_cast hx.den_pos
  have h2 : (0 : ℚ) < Small.den y := by exact_mod_cast hy.den_pos
  rw [hx.value, hy.value]
  have hsx : x.numerator < 0#i128 ↔ Small.sign x = true := by
    unfold Small.sign; simp only [decide_eq_true_eq]; constructor <;> intro h <;> scalar_tac
  have hsy : y.numerator < 0#i128 ↔ Small.sign y = true := by
    unfold Small.sign; simp only [decide_eq_true_eq]; constructor <;> intro h <;> scalar_tac
  have hnx : (0 : ℚ) ≤ (Small.num x : ℚ) / Small.den x := by positivity
  have hny : (0 : ℚ) ≤ (Small.num y : ℚ) / Small.den y := by positivity
  split_ifs with ha hb hb
  · rw [hsx] at ha
    rw [hsy] at hb
    rw [ha, hb, signed_true, signed_true]
    step with cross_spec hy hx as ⟨w, hw⟩
    step with cross_spec hx hy as ⟨w1, hw1⟩
    step as ⟨o, ho⟩
    rw [hw, hw1] at ho
    cases o with
    | Less =>
      simp only [OrderOf] at ho ⊢
      rw [neg_lt_neg_iff, div_lt_div_iff₀ h2 h1]
      exact_mod_cast ho
    | Equal =>
      simp only [OrderOf] at ho ⊢
      rw [neg_inj, div_eq_div_iff h1.ne' h2.ne']
      exact_mod_cast ho.symm
    | Greater =>
      simp only [OrderOf] at ho ⊢
      rw [neg_lt_neg_iff, div_lt_div_iff₀ h1 h2]
      exact_mod_cast ho
  · rw [hsx] at ha
    have hb : Small.sign y = false := by simpa [hsy] using hb
    simp only [spec_ok, OrderOf]
    rw [ha, hb, signed_true, signed_false]
    have := Small.sign_nonzero x ha
    have : (0 : ℚ) < (Small.num x : ℚ) / Small.den x := by
      have : (0 : ℚ) < Small.num x := by exact_mod_cast Nat.pos_of_ne_zero this
      positivity
    linarith
  · have ha : Small.sign x = false := by simpa [hsx] using ha
    rw [hsy] at hb
    simp only [spec_ok, OrderOf]
    rw [ha, hb, signed_true, signed_false]
    have := Small.sign_nonzero y hb
    have : (0 : ℚ) < (Small.num y : ℚ) / Small.den y := by
      have : (0 : ℚ) < Small.num y := by exact_mod_cast Nat.pos_of_ne_zero this
      positivity
    linarith
  · have ha : Small.sign x = false := by simpa [hsx] using ha
    have hb : Small.sign y = false := by simpa [hsy] using hb
    rw [ha, hb, signed_false, signed_false]
    step with cross_spec hx hy as ⟨w, hw⟩
    step with cross_spec hy hx as ⟨w1, hw1⟩
    step as ⟨o, ho⟩
    rw [hw, hw1] at ho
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

/-- Comparison intermediates are bounded by the arithmetic workspace,
independently of the size limit for a stored result. -/
def WithinLimbs (k : ℕ) (q : ℚ) : Prop :=
  q.num.natAbs < base ^ k ∧ q.den < base ^ k

structure WorkNumber (k : ℕ) (a : math.rationals.Rational) : Prop where
  wf : Rational.Wf a
  size : WithinLimbs k (Rational.value a)

structure WorkParts (k : ℕ) (a : math.rationals.Parts) : Prop where
  wf : Parts.Wf a
  numerator : LimbsWithin k a.numerator
  denominator : LimbsWithin k a.denominator

theorem Operand.work {a : math.rationals.Rational} (ha : Operand a) : WorkNumber 1024 a := by
  refine ⟨ha.wf, ?_⟩
  have pow : base ^ 1024 = 2 ^ 32768 := by
    rw [show base = (2 : ℕ) ^ 32 by rfl]
    rw [← pow_mul]
  unfold WithinLimbs
  rw [pow, ← Nat.size_le, ← Nat.size_le]
  exact ha.fits

theorem work_parts {a : math.rationals.Rational} {k : ℕ} (ha : WorkNumber k a) :
    math.rationals.parts a ⦃ p => WorkParts k p ∧ PartsOf a p ∧
      Parts.value p = Rational.value a ⦄ := by
  step with parts_spec ha.wf as ⟨p,hp⟩
  have bounds := ha.size
  rw [← hp.value ha.wf, WithinLimbs, hp.wf.num, hp.wf.den] at bounds
  refine ⟨⟨hp.wf,LimbsWithin.of_lt hp.wf.numerator ?_,
    LimbsWithin.of_lt hp.wf.denominator bounds.2⟩,hp,hp.value ha.wf⟩
  split at bounds <;> simpa using bounds.1

theorem work_compare_magnitudes_spec {a b : math.rationals.Parts} {k l : ℕ} (ha : WorkParts k a)
    (hb : WorkParts l b) (room : k + l ≤ 50000000) :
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

theorem work_compare_parts_spec {a b : math.rationals.Parts} {k l : ℕ} (ha : WorkParts k a)
    (hb : WorkParts l b) (room : k + l ≤ 50000000) :
    math.rationals.compare_parts a b ⦃ r => OrderOf (Parts.value a) (Parts.value b) r ⦄ := by
  unfold math.rationals.compare_parts
  split_ifs with h1 h2 h2
  · step with work_compare_magnitudes_spec hb ha (by omega) as ⟨o, ho⟩
    rw [Parts.value, Parts.value, h1, h2, signed_true, signed_true]
    cases o with
    | Less => exact neg_lt_neg ho
    | Equal => exact congrArg Neg.neg ho.symm
    | Greater => exact neg_lt_neg ho
  · simp only [spec_ok, OrderOf]
    exact (ha.wf.neg_of h1).trans_le (Parts.nonneg (by simpa using h2))
  · simp only [spec_ok, OrderOf]
    exact (hb.wf.neg_of h2).trans_le (Parts.nonneg (by simpa using h1))
  · have h1 : a.negative = false := by simpa using h1
    have h2 : b.negative = false := by simpa using h2
    rw [Parts.value, Parts.value, h1, h2, signed_false, signed_false]
    exact work_compare_magnitudes_spec ha hb room

theorem work_compare_spec {a b : math.rationals.Rational} {k l : ℕ} (ha : WorkNumber k a) (hb : WorkNumber l b) (room : k + l ≤ 50000000) :
    math.rationals.compare a b ⦃ r => OrderOf (Rational.value a) (Rational.value b) r ⦄ := by
  have general : (do
      let p ← math.rationals.parts a
      let p1 ← math.rationals.parts b
      math.rationals.compare_parts p p1) ⦃ r =>
        OrderOf (Rational.value a) (Rational.value b) r ⦄ := by
    step with work_parts ha as ⟨p, hp, hpo, hpv⟩
    step with work_parts hb as ⟨q, hq, hqo, hqv⟩
    rw [← hpv, ← hqv]
    exact work_compare_parts_spec hp hq room
  unfold math.rationals.compare
  cases a with
  | Small x =>
    cases b with
    | Small y => exact compare_small_spec ha.wf hb.wf
    | Large y => exact general
  | Large x => exact general

/-- `compare` agrees with the order of the rational numbers. -/
@[step]
theorem compare_spec {a b : math.rationals.Rational} (ha : Operand a) (hb : Operand b) :
    math.rationals.compare a b ⦃ r => OrderOf (Rational.value a) (Rational.value b) r ⦄ :=
  work_compare_spec ha.work hb.work (by decide)

/-! ### Sum and difference -/

theorem sum_spec (s t : Bool) {a b d : math.naturals.Natural} {k : ℕ} (ha : LimbsWithin k a)
    (hb : LimbsWithin k b) (hd : LimbsWithin k d) (h0 : 0 < Natural.value d) (hk : k ≤ 50000000) :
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

theorem sum_wide_spec (s t : Bool) (a b d : math.wide.Wide) (ha : Wide.value a < 2 ^ 254)
    (hb : Wide.value b < 2 ^ 254) (h0 : 0 < Wide.value d) (hd : Wide.value d < 2 ^ 255) :
    math.rationals.sum_wide s a t b d ⦃ r => Rational.Wf r ∧ Rational.value r =
      (signed s (Wide.value a) + signed t (Wide.value b)) / Wide.value d ⦄ := by
  unfold math.rationals.sum_wide
  split_ifs with h
  · subst h
    step with wide_add_spec a b (by omega) as ⟨n, hnv⟩
    step with ratio_wide_spec s n d h0 hd as ⟨r, hr, hrv⟩
    refine ⟨hr, ?_⟩
    rw [hrv, hnv]
    cases s
    · simp
    · simp only [signed_true]; push_cast; ring
  · have hts : t = !s := by cases s <;> cases t <;> simp at h ⊢
    subst hts
    step as ⟨o, ho⟩
    cases o with
    | Less =>
      simp only [OrderOf] at ho ⊢
      step with wide_subtract_spec b a (by omega) as ⟨n, hnv⟩
      step with ratio_wide_spec (!s) n d h0 hd as ⟨r, hr, hrv⟩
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
      step with wide_subtract_spec a b (by omega) as ⟨n, hnv⟩
      step with ratio_wide_spec s n d h0 hd as ⟨r, hr, hrv⟩
      refine ⟨hr, ?_⟩
      rw [hrv, hnv, Nat.cast_sub (by omega)]
      cases s <;> simp only [Bool.not_true, Bool.not_false, signed_true, signed_false] <;> ring

theorem work_sum_for_order_spec {a b : math.rationals.Parts} {k l : ℕ} (ha : WorkParts k a) (hb : WorkParts l b) (room : k + l ≤ 50000000)
    (t : Bool) :
    math.rationals.sum_for_order a b t ⦃ r => Rational.Wf r ∧ Rational.value r = (Parts.value a +
      signed t ((Natural.value b.numerator : ℚ) / Natural.value b.denominator)) ⦄ := by
  unfold math.rationals.sum_for_order
  step with multiply_sized ha.numerator hb.denominator (by omega) as ⟨n, hn, hnv⟩
  step with multiply_sized hb.numerator ha.denominator (by omega) as ⟨m, hm, hmv⟩
  step with multiply_sized ha.denominator hb.denominator (by omega) as ⟨d, hd, hdv⟩
  have h0 : 0 < Natural.value d := by rw [hdv]; exact Nat.mul_pos ha.wf.pos hb.wf.pos
  rw [Nat.add_comm l k] at hm
  step with sum_spec a.negative t hn hm hd h0 (by omega) as ⟨r, hr, hrv⟩
  refine ⟨hr, ?_⟩
  rw [hrv, hnv, hmv, hdv, Parts.value,
    signed_add_div _ _ (Nat.pos_iff_ne_zero.mp ha.wf.pos) (Nat.pos_iff_ne_zero.mp hb.wf.pos)]

theorem sum_for_order_spec {a b : math.rationals.Parts} (ha : Parts.Operand a) (hb : Parts.Operand b)
    (t : Bool) :
    math.rationals.sum_for_order a b t ⦃ r => Rational.Wf r ∧ Rational.value r = (Parts.value a +
      signed t ((Natural.value b.numerator : ℚ) / Natural.value b.denominator)) ⦄ :=
  work_sum_for_order_spec (k := 1024) (l := 1024) ⟨ha.wf,ha.numerator,ha.denominator⟩ ⟨hb.wf,hb.numerator,hb.denominator⟩ (by decide) t

theorem work_sum_parts_spec {a b : math.rationals.Parts} {k l : ℕ} (ha : WorkParts k a)
    (hb : WorkParts l b) (room : k + l ≤ 50000000)
    (t : Bool) :
    math.rationals.sum_parts a b t ⦃ e => Exactly (Parts.value a +
      signed t ((Natural.value b.numerator : ℚ) / Natural.value b.denominator)) e ⦄ := by
  unfold math.rationals.sum_parts
  step with work_sum_for_order_spec ha hb room t as ⟨r, hr, hrv⟩
  rw [← hrv]
  exact within_exactly hr rfl

theorem work_sum_signed_spec {a b : math.rationals.Rational} {k l : ℕ} (ha : WorkNumber k a)
    (hb : WorkNumber l b) (room : k + l ≤ 50000000)
    (flip : Bool) :
    math.rationals.sum_signed a b flip ⦃ e => Exactly (Rational.value a +
      signed (Rational.negativeOf b != flip)
        ((Rational.numeratorOf b : ℚ) / Rational.denominatorOf b)) e ⦄ := by
  have general : (do
      let p ← math.rationals.parts b
      let p1 ← math.rationals.parts a
      math.rationals.sum_parts p1 p (p.negative != flip)) ⦃ e => Exactly (Rational.value a +
        signed (Rational.negativeOf b != flip)
          ((Rational.numeratorOf b : ℚ) / Rational.denominatorOf b)) e ⦄ := by
    step with work_parts hb as ⟨p, hp, hpo, hpv⟩
    step with work_parts ha as ⟨q, hq, hqo, hqv⟩
    refine spec_mono (work_sum_parts_spec hq hp room (p.negative != flip)) fun e he => ?_
    rw [hqv, hpo.negative, hpo.numerator, hpo.denominator] at he
    exact he
  unfold math.rationals.sum_signed
  cases a with
  | Small x =>
    cases b with
    | Small y =>
      have hx : Small.Wf x := ha.wf
      have hy : Small.Wf y := hb.wf
      simp only
      step with cross_spec hx hy as ⟨w, hw⟩
      step with cross_spec hy hx as ⟨w1, hw1⟩
      step with denominators_spec hx hy as ⟨w2, hw2⟩
      have hb1 : Wide.value w < 2 ^ 254 := by rw [hw]; exact lt_254 hx.num_lt hy.den_lt
      have hb2 : Wide.value w1 < 2 ^ 254 := by rw [hw1]; exact lt_254 hy.num_lt hx.den_lt
      have hb3 : Wide.value w2 < 2 ^ 254 := by rw [hw2]; exact lt_254 hx.den_lt hy.den_lt
      have hp : 0 < Wide.value w2 := by rw [hw2]; exact Nat.mul_pos hx.den_pos hy.den_pos
      step with sum_wide_spec _ _ w w1 w2 hb1 hb2 hp (by omega) as ⟨r, hr, hrv⟩
      apply within_exactly hr
      rw [hrv, hw, hw1, hw2, i128_negative, i128_negative, Rational.value, hx.value]
      show _ = signed (Small.sign x) ((Small.num x : ℚ) / Small.den x) +
        signed (Small.sign y != flip) ((Small.num y : ℚ) / Small.den y)
      rw [signed_add_div _ _ (Nat.pos_iff_ne_zero.mp hx.den_pos)
        (Nat.pos_iff_ne_zero.mp hy.den_pos)]
      rfl
    | Large y => exact general
  | Large x => exact general

theorem sum_parts_spec {a b : math.rationals.Parts} (ha : Parts.Operand a) (hb : Parts.Operand b)
    (t : Bool) :
    math.rationals.sum_parts a b t ⦃ e => Exactly (Parts.value a +
      signed t ((Natural.value b.numerator : ℚ) / Natural.value b.denominator)) e ⦄ :=
  work_sum_parts_spec (k := 1024) (l := 1024) ⟨ha.wf,ha.numerator,ha.denominator⟩
    ⟨hb.wf,hb.numerator,hb.denominator⟩ (by decide) t

theorem sum_signed_spec {a b : math.rationals.Rational} (ha : Operand a) (hb : Operand b)
    (flip : Bool) :
    math.rationals.sum_signed a b flip ⦃ e => Exactly (Rational.value a +
      signed (Rational.negativeOf b != flip)
        ((Rational.numeratorOf b : ℚ) / Rational.denominatorOf b)) e ⦄ :=
  work_sum_signed_spec ha.work hb.work (by decide) flip

/-- `add` gives the exact sum, or that it is beyond the limit. -/
@[step]
theorem add_spec {a b : math.rationals.Rational} (ha : Operand a) (hb : Operand b) :
    math.rationals.add a b ⦃ e => Exactly (Rational.value a + Rational.value b) e ⦄ := by
  unfold math.rationals.add
  have h := sum_signed_spec ha hb false
  rw [Bool.bne_false, ← hb.wf.value_eq] at h
  exact h

/-- `subtract` gives the exact difference, or that it is beyond the limit. -/
@[step]
theorem subtract_spec {a b : math.rationals.Rational} (ha : Operand a) (hb : Operand b) :
    math.rationals.subtract a b ⦃ e => Exactly (Rational.value a - Rational.value b) e ⦄ := by
  unfold math.rationals.subtract
  have h := sum_signed_spec ha hb true
  have he : signed (Rational.negativeOf b != true)
      ((Rational.numeratorOf b : ℚ) / Rational.denominatorOf b) = -Rational.value b := by
    rw [hb.wf.value_eq]
    cases Rational.negativeOf b <;> simp
  rw [he, ← sub_eq_add_neg] at h
  exact h

/-! ### Product and quotient -/

theorem work_product_for_order_spec {a b : math.rationals.Parts} {k l : ℕ} (ha : WorkParts k a)
    (hb : WorkParts l b) (room : k + l ≤ 50000000) :
    math.rationals.product_for_order a b ⦃ r => Rational.Wf r ∧ Rational.value r = (Parts.value a * Parts.value b) ⦄ := by
  unfold math.rationals.product_for_order
  step with multiply_sized ha.numerator hb.numerator (by omega) as ⟨n, hn, hnv⟩
  step with multiply_sized ha.denominator hb.denominator (by omega) as ⟨d, hd, hdv⟩
  have h0 : 0 < Natural.value d := by rw [hdv]; exact Nat.mul_pos ha.wf.pos hb.wf.pos
  step with ratio_spec _ hn hd h0 (by omega) as ⟨r, hr, hrv⟩
  refine ⟨hr, ?_⟩
  rw [hrv, hnv, hdv, Parts.value, Parts.value, signed_mul_div]

theorem product_for_order_spec {a b : math.rationals.Parts} (ha : Parts.Operand a)
    (hb : Parts.Operand b) :
    math.rationals.product_for_order a b ⦃ r => Rational.Wf r ∧ Rational.value r = (Parts.value a * Parts.value b) ⦄ :=
  work_product_for_order_spec (k := 1024) (l := 1024) ⟨ha.wf,ha.numerator,ha.denominator⟩ ⟨hb.wf,hb.numerator,hb.denominator⟩ (by decide)

theorem multiply_parts_spec {a b : math.rationals.Parts} (ha : Parts.Operand a)
    (hb : Parts.Operand b) :
    math.rationals.multiply_parts a b ⦃ e => Exactly (Parts.value a * Parts.value b) e ⦄ := by
  unfold math.rationals.multiply_parts
  step with product_for_order_spec ha hb as ⟨r, hr, hrv⟩
  rw [← hrv]
  exact within_exactly hr rfl

theorem divide_parts_spec {a b : math.rationals.Parts} (ha : Parts.Operand a)
    (hb : Parts.Operand b) (hz : Parts.value b ≠ 0) :
    math.rationals.divide_parts a b ⦃ e => Exactly (Parts.value a / Parts.value b) e ⦄ := by
  unfold math.rationals.divide_parts
  have hbn : 0 < Natural.value b.numerator :=
    Nat.pos_of_ne_zero fun h => hz (hb.wf.zero_iff.mpr h)
  step with multiply_sized ha.numerator hb.denominator (by omega) as ⟨n, hn, hnv⟩
  step with multiply_sized ha.denominator hb.numerator (by omega) as ⟨d, hd, hdv⟩
  have h0 : 0 < Natural.value d := by rw [hdv]; exact Nat.mul_pos ha.wf.pos hbn
  step with ratio_spec _ hn hd h0 (by omega) as ⟨r, hr, hrv⟩
  apply within_exactly hr
  rw [hrv, hnv, hdv, Parts.value, Parts.value, signed_div_div]

/-- `multiply` gives the exact product, or that it is beyond the limit. -/
@[step]
theorem multiply_spec {a b : math.rationals.Rational} (ha : Operand a) (hb : Operand b) :
    math.rationals.multiply a b ⦃ e => Exactly (Rational.value a * Rational.value b) e ⦄ := by
  have general : (do
      let p ← math.rationals.parts a
      let p1 ← math.rationals.parts b
      math.rationals.multiply_parts p p1) ⦃ e =>
        Exactly (Rational.value a * Rational.value b) e ⦄ := by
    step with parts_operand ha as ⟨p, hp, hpo, hpv⟩
    step with parts_operand hb as ⟨q, hq, hqo, hqv⟩
    rw [← hpv, ← hqv]
    exact multiply_parts_spec hp hq
  unfold math.rationals.multiply
  cases a with
  | Small x =>
    cases b with
    | Small y =>
      have hx : Small.Wf x := ha.wf
      have hy : Small.Wf y := hb.wf
      simp only
      step with magnitude_of_spec x.numerator hx.numerator as ⟨i, hi⟩
      step with magnitude_of_spec y.numerator hy.numerator as ⟨i1, hi1⟩
      step as ⟨w, hw⟩
      step with denominators_spec hx hy as ⟨w1, hw1⟩
      have hp : 0 < Wide.value w1 := by rw [hw1]; exact Nat.mul_pos hx.den_pos hy.den_pos
      have hb3 : Wide.value w1 < 2 ^ 255 := by
        have := lt_254 hx.den_lt hy.den_lt; rw [hw1]; omega
      step with ratio_wide_spec _ w w1 hp hb3 as ⟨r, hr, hrv⟩
      apply within_exactly hr
      rw [hrv, hw, hw1, hi, hi1, i128_negative, i128_negative, Rational.value, Rational.value,
        hx.value, hy.value, signed_mul_div]
      rfl
    | Large y => exact general
  | Large x => exact general

/-- `divide` gives the exact quotient, or that it is beyond the limit. -/
@[step]
theorem divide_spec {a b : math.rationals.Rational} (ha : Operand a) (hb : Operand b)
    (hz : Rational.value b ≠ 0) :
    math.rationals.divide a b ⦃ e => Exactly (Rational.value a / Rational.value b) e ⦄ := by
  have general : (do
      let p ← math.rationals.parts a
      let p1 ← math.rationals.parts b
      math.rationals.divide_parts p p1) ⦃ e =>
        Exactly (Rational.value a / Rational.value b) e ⦄ := by
    step with parts_operand ha as ⟨p, hp, hpo, hpv⟩
    step with parts_operand hb as ⟨q, hq, hqo, hqv⟩
    rw [← hpv, ← hqv]
    rw [← hqv] at hz
    exact divide_parts_spec hp hq hz
  unfold math.rationals.divide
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
      step with cross_spec hx hy as ⟨w, hw⟩
      step with cross_spec hy hx as ⟨w1, hw1⟩
      have hp : 0 < Wide.value w1 := by rw [hw1]; exact Nat.mul_pos hyn hx.den_pos
      have hb3 : Wide.value w1 < 2 ^ 255 := by
        have := lt_254 hy.num_lt hx.den_lt; rw [hw1]; omega
      step with ratio_wide_spec _ w w1 hp hb3 as ⟨r, hr, hrv⟩
      apply within_exactly hr
      rw [hrv, hw, hw1, i128_negative, i128_negative, Rational.value, Rational.value,
        hx.value, hy.value, signed_div_div, Nat.mul_comm (Small.den x)]
      rfl
    | Large y => exact general
  | Large x => exact general

theorem work_order_add_spec {a b : math.rationals.Rational} {k l : ℕ} (ha : WorkNumber k a) (hb : WorkNumber l b) (room : k + l ≤ 50000000) :
    math.radical_order.base.add a b ⦃ r => Rational.Wf r ∧
      Rational.value r = Rational.value a + Rational.value b ⦄ := by
  unfold math.radical_order.base.add
  step with work_parts hb as ⟨y, hy, hyo, hyv⟩
  step with work_parts ha as ⟨x, hx, hxo, hxv⟩
  have h := work_sum_for_order_spec hx hy room y.negative
  rw [hxv, hyo.negative, hyo.numerator, hyo.denominator] at h
  rw [← hb.wf.value_eq] at h
  rw [hyo.negative]
  exact h

theorem order_add_spec {a b : math.rationals.Rational} (ha : Operand a) (hb : Operand b) :
    math.radical_order.base.add a b ⦃ r => Rational.Wf r ∧
      Rational.value r = Rational.value a + Rational.value b ⦄ :=
  work_order_add_spec ha.work hb.work (by decide)

theorem work_order_sub_spec {a b : math.rationals.Rational} {k l : ℕ} (ha : WorkNumber k a) (hb : WorkNumber l b) (room : k + l ≤ 50000000) :
    math.radical_order.base.sub a b ⦃ r => Rational.Wf r ∧
      Rational.value r = Rational.value a - Rational.value b ⦄ := by
  unfold math.radical_order.base.sub
  step with work_parts hb as ⟨y, hy, hyo, hyv⟩
  step with work_parts ha as ⟨x, hx, hxo, hxv⟩
  have h := work_sum_for_order_spec hx hy room (!y.negative)
  rw [hxv, hyo.negative, hyo.numerator, hyo.denominator] at h
  have he : signed (!Rational.negativeOf b)
      ((Rational.numeratorOf b : ℚ) / Rational.denominatorOf b) = -Rational.value b := by
    rw [hb.wf.value_eq]
    cases Rational.negativeOf b <;> simp
  rw [he, ← sub_eq_add_neg] at h
  simpa [hyo.negative] using h

theorem order_sub_spec {a b : math.rationals.Rational} (ha : Operand a) (hb : Operand b) :
    math.radical_order.base.sub a b ⦃ r => Rational.Wf r ∧
      Rational.value r = Rational.value a - Rational.value b ⦄ :=
  work_order_sub_spec ha.work hb.work (by decide)

theorem work_order_mul_spec {a b : math.rationals.Rational} {k l : ℕ} (ha : WorkNumber k a) (hb : WorkNumber l b) (room : k + l ≤ 50000000) :
    math.radical_order.base.mul a b ⦃ r => Rational.Wf r ∧
      Rational.value r = Rational.value a * Rational.value b ⦄ := by
  unfold math.radical_order.base.mul
  step with work_parts ha as ⟨x, hx, hxo, hxv⟩
  step with work_parts hb as ⟨y, hy, hyo, hyv⟩
  have h := work_product_for_order_spec hx hy room
  rw [hxv, hyv] at h
  exact h

theorem order_mul_spec {a b : math.rationals.Rational} (ha : Operand a) (hb : Operand b) :
    math.radical_order.base.mul a b ⦃ r => Rational.Wf r ∧
      Rational.value r = Rational.value a * Rational.value b ⦄ :=
  work_order_mul_spec ha.work hb.work (by decide)

end Lemma.Proofs
