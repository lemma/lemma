module
public import Proofs.Math.ApproximateElementary

/-! The exponential function of `approximate` (`engine/src/core/math/approximate.rs`), and what powers share
with it. -/

@[expose] public section

open Aeneas Aeneas.Std Result ControlFlow WP

namespace Lemma.Proofs.Approximate

open Lemma.Proofs.Notions

/-! ### Results beyond the limit, and results next to zero -/

theorem limit_real : ((limit : ℕ) : ℝ) = (2 : ℝ) ^ limitBits := by
  unfold limit
  push_cast
  rfl

theorem _root_.Lemma.Proofs.InLimit.lt {q : ℚ} (h : InLimit q) : |q| < limit := by
  have h1 : q.num.natAbs < limit := lt_limit_iff.mpr h.1
  have h2 : (q.num.natAbs : ℚ) < (limit : ℕ) := by exact_mod_cast h1
  refine lt_of_le_of_lt ?_ h2
  have hd : (1 : ℚ) ≤ q.den := by exact_mod_cast q.pos
  conv_lhs => rw [← Rat.num_div_den q]
  rw [abs_div, Nat.abs_cast, Nat.cast_natAbs, Int.cast_abs]
  exact div_le_self (abs_nonneg _) hd

/-- The nearest multiple of a value of at least the limit is beyond the limit. -/
theorem rounded_beyond {f : ℝ} (h : (limit : ℝ) ≤ |f|) : ¬ InLimit (Rounded f) := by
  intro hl
  have h1 := hl.lt
  generalize hL : limit = L at h h1
  have hT : (0 : ℚ) < 10 ^ 28 := by positivity
  have hTr : (0 : ℝ) < 10 ^ 28 := by positivity
  unfold Rounded at h1
  rw [abs_div, abs_of_pos hT, div_lt_iff₀ hT, ← Int.cast_abs] at h1
  have h2 : |round (f * 10 ^ 28)| < (L * 10 ^ 28 : ℤ) := by exact_mod_cast h1
  have hM : ((L * 10 ^ 28 : ℤ) : ℝ) = L * 10 ^ 28 := by push_cast; ring
  rw [abs_lt] at h2
  generalize (L * 10 ^ 28 : ℤ) = M at h2 hM
  have h3 : (M : ℝ) ≤ |f * 10 ^ 28| := by
    rw [abs_mul, abs_of_pos hTr, hM]
    gcongr
  generalize f * 10 ^ 28 = y at h2 h3
  rw [round_eq] at h2
  rcases le_abs.mp h3 with h4 | h4
  · have : M ≤ ⌊y + 1 / 2⌋ := by
      rw [Int.le_floor]
      linarith
    omega
  · have : ⌊y + 1 / 2⌋ < -M + 1 := by
      rw [Int.floor_lt]
      push_cast
      linarith
    omega

theorem rounded_tiny {g : ℝ} (h0 : 0 < g) (h : g ≤ 1 / 2 ^ 128) (s : Bool) :
    Rounded (if s then -g else g) = 0 := by
  have hy : g * 10 ^ 28 < 1 / 2 := by
    calc g * 10 ^ 28 ≤ 1 / 2 ^ 128 * 10 ^ 28 := by gcongr
      _ < 1 / 2 := by norm_num
  have hr : round ((if s then -g else g) * 10 ^ 28) = 0 := by
    have hy0 : 0 < g * 10 ^ 28 := by positivity
    cases s with
    | false =>
      simp only [Bool.false_eq_true, ite_false]
      refine round_eq_of ?_ ?_ <;> rw [Int.cast_zero] <;> linarith
    | true =>
      simp only [ite_true, neg_mul]
      refine round_eq_of ?_ ?_ <;> rw [Int.cast_zero] <;> linarith
  unfold Rounded
  rw [hr]
  simp

/-! ### Enclosures of an exponent -/

/-- An exponent and what it is for the computation: a fraction near it, the integer below a
bound of it, and the limbs of its exponential. -/
structure Exponent (x : math.enclosures.Fraction) (size : Usize) (w : ℕ) (t : ℝ) : Prop where
  ok : Fraction.Ok 8000 x
  bits : w < 2 ^ 15
  limbs : size.val = (3 * w + 3) / 64 + 1
  nonneg : 0 ≤ t
  le : t ≤ w + 1
  near : (base : ℝ) ^ (size.val + 18) * |Fraction.value x - t| ≤ 2 ^ 36

theorem Exponent.size_le {x : math.enclosures.Fraction} {size : Usize} {w : ℕ} {t : ℝ}
    (h : Exponent x size w t) : size.val ≤ 1537 := by
  have h1 := h.limbs
  have h2 := h.bits
  omega

/-- The size is large enough for a little more than the exponent. -/
theorem Exponent.exp_le {x : math.enclosures.Fraction} {size : Usize} {w : ℕ} {t y : ℝ}
    (h : Exponent x size w t) (hy : y ≤ w + 1 + 1 / 4) :
    Real.exp y ≤ (base : ℝ) ^ size.val := by
  have e : (base : ℝ) ^ size.val = 2 ^ (32 * size.val) := by
    rw [base_real, ← pow_mul]
  rw [e]
  apply exp_le_two_pow
  have h1 : 3 * w + 4 ≤ 64 * size.val := by
    have := h.limbs
    omega
  have h2 : ((3 * w + 4 : ℕ) : ℝ) ≤ ((64 * size.val : ℕ) : ℝ) := by exact_mod_cast h1
  push_cast at h2 ⊢
  linarith

theorem tiny_exponent {w d : ℝ} {k : ℕ} (hw : w = 2 ^ 32) (hk : 18 ≤ k) (hd : 0 ≤ d)
    (h : w ^ k * d ≤ 2 ^ 36) : d ≤ 1 / 4 := by
  have h1 : w ^ 18 ≤ w ^ k := pow_le_pow_right₀ (by rw [hw]; norm_num) hk
  have h2 : w ^ 18 * d ≤ 2 ^ 36 := (mul_le_mul_of_nonneg_right h1 hd).trans h
  have h3 : 2 ^ 38 * d ≤ w ^ 18 * d := by
    refine mul_le_mul_of_nonneg_right ?_ hd
    rw [hw, ← pow_mul]
    exact pow_le_pow_right₀ one_le_two (by norm_num)
  norm_num at h2 h3 ⊢
  linarith

theorem exponent_error {w B d : ℝ} {n : ℕ} (hw : w = 2 ^ 32) (hB : B = w ^ n)
    (h : w ^ (n + 18) * d ≤ 2 ^ 36) : w ^ 15 * (B * (2 * d)) ≤ 2 ^ 5 := by
  have hw0 : 0 < w := by rw [hw]; positivity
  have e : w ^ (n + 18) * d = w ^ 15 * (B * d) * w ^ 3 := by rw [hB]; ring
  rw [e] at h
  have h3 : w ^ 3 = 2 ^ 96 := by rw [hw]; norm_num
  rw [h3] at h
  norm_num at h ⊢
  linarith

/-- The exponential near an exponent. -/
theorem exponential_near_monitored (watch : Monitor) {x : math.enclosures.Fraction} {size : Usize} {w : ℕ} {t : ℝ}
    (h : Exponent x size w t) :
    Watch.enclosures.exponential watch x size ⦃ r => LimbsWithin (size.val + 16) r ∧
      |(Natural.value r : ℝ) - (base : ℝ) ^ 15 * Real.exp t| ≤ 2 ^ 26 ⦄ := by
  have hd0 := abs_nonneg (Fraction.value x - t)
  have hd := tiny_exponent base_real (by omega) hd0 h.near
  have hd' := abs_le.mp hd
  have hbits : (w : ℝ) + 1 ≤ 2 ^ 15 := by
    have h1 : w + 1 ≤ 2 ^ 15 := h.bits
    have h2 : ((w + 1 : ℕ) : ℝ) ≤ ((2 ^ 15 : ℕ) : ℝ) := by exact_mod_cast h1
    push_cast at h2
    norm_num
    exact h2
  have hxe : Real.exp (Fraction.value x) ≤ (base : ℝ) ^ size.val :=
    h.exp_le (by linarith [h.le, hd'.2])
  have hte : Real.exp t ≤ (base : ℝ) ^ size.val := h.exp_le (by linarith [h.le])
  refine spec_mono (exponential_spec_monitored watch h.ok (by omega) h.size_le
    (by norm_num at hbits ⊢; linarith [h.le, hd'.2]) hxe) fun r hr => ⟨hr.1, ?_⟩
  have hpos := base_pow_pos 15
  have hmove : |Real.exp (Fraction.value x) - Real.exp t| ≤
      (base : ℝ) ^ size.val * (2 * |Fraction.value x - t|) := by
    have key : ∀ y z : ℝ, y ≤ z → z - y ≤ 1 / 4 → Real.exp y ≤ (base : ℝ) ^ size.val →
        Real.exp z - Real.exp y ≤ (base : ℝ) ^ size.val * (2 * (z - y)) ∧
          0 ≤ Real.exp z - Real.exp y := by
      intro y z hyz hdz hye
      have h1 := exp_sub_one_le (t := z - y) (by linarith) (by linarith)
      have e1 : Real.exp z - Real.exp y = Real.exp y * (Real.exp (z - y) - 1) := by
        rw [mul_sub, ← Real.exp_add]
        ring_nf
      have h2 : 0 ≤ Real.exp (z - y) - 1 := by
        have := Real.one_le_exp (x := z - y) (by linarith)
        linarith
      rw [e1]
      exact ⟨mul_le_mul hye h1 h2 (base_pow_pos _).le,
        mul_nonneg (Real.exp_pos y).le h2⟩
    rcases le_total (Fraction.value x) t with hxt | hxt
    · obtain ⟨k1, k2⟩ := key _ _ hxt (by linarith [hd'.1]) hxe
      rw [abs_sub_comm, abs_of_nonneg k2, abs_sub_comm, abs_of_nonneg (by linarith)]
      exact k1
    · obtain ⟨k1, k2⟩ := key _ _ hxt (by linarith [hd'.2]) hte
      rw [abs_of_nonneg k2, abs_of_nonneg (by linarith)]
      exact k1
  have hmove2 : |(base : ℝ) ^ 15 * Real.exp (Fraction.value x) -
      (base : ℝ) ^ 15 * Real.exp t| ≤ 2 ^ 5 := by
    rw [← mul_sub, abs_mul, abs_of_pos hpos]
    exact (mul_le_mul_of_nonneg_left hmove hpos.le).trans
      (exponent_error base_real rfl h.near)
  exact abs_add_three hr.2.abs hmove2 (by norm_num)

theorem exponential_near {x : math.enclosures.Fraction} {size : Usize} {w : ℕ} {t : ℝ}
    (h : Exponent x size w t) :
    math.enclosures.exponential x size ⦃ r => LimbsWithin (size.val + 16) r ∧
      |(Natural.value r : ℝ) - (base : ℝ) ^ 15 * Real.exp t| ≤ 2 ^ 26 ⦄ :=
  @exponential_near_monitored plain x size w t h

theorem growing_spec_monitored (watch : Monitor) {s : Bool} {x : math.enclosures.Fraction} {size : Usize} {w : ℕ} {t : ℝ}
    (h : Exponent x size w t) (hi : Irrational (Real.exp t)) :
    Watch.approximate.growing watch s x size ⦃ r =>
      Approximates (if s then -Real.exp t else Real.exp t) r ⦄ := by
  unfold Watch.approximate.growing
  step with exponential_near_monitored watch h as ⟨m, hm, hmn⟩
  have := h.size_le
  exact decided_spec_monitored watch s hm (by omega) hi (small_error (by norm_num : 26 ≤ 32) hmn)

theorem growing_spec {s : Bool} {x : math.enclosures.Fraction} {size : Usize} {w : ℕ} {t : ℝ}
    (h : Exponent x size w t) (hi : Irrational (Real.exp t)) :
    math.approximate.growing s x size ⦃ r =>
      Approximates (if s then -Real.exp t else Real.exp t) r ⦄ :=
  @growing_spec_monitored plain s x size w t h hi

theorem inverse_error {S r E : ℝ} (hS : 2 ^ 27 ≤ S) (hE : 1 ≤ E) (h : |r - S * E| ≤ 2 ^ 26) :
    0 < r ∧ |S * S / r - S * (1 / E)| ≤ 2 ^ 27 := by
  have hS0 : 0 < S := lt_of_lt_of_le (by norm_num) hS
  rw [abs_le] at h
  have hSE : S ≤ S * E := le_mul_of_one_le_right hS0.le hE
  have hr : S / 2 ≤ r := by
    norm_num at h hS ⊢
    linarith [h.1]
  have hr0 : 0 < r := by linarith
  refine ⟨hr0, ?_⟩
  have hE0 : 0 < E := by linarith
  have e : S * S / r - S * (1 / E) = S * (S * E - r) / (r * E) := by
    field_simp
  rw [e, abs_div, abs_mul, abs_of_pos hS0, abs_of_pos (by positivity : 0 < r * E),
    div_le_iff₀ (by positivity)]
  have h1 : |S * E - r| ≤ 2 ^ 26 := by
    rw [abs_le]
    constructor <;> linarith [h.1, h.2]
  calc S * |S * E - r| ≤ S * 2 ^ 26 := by gcongr
    _ = 2 ^ 27 * (S / 2) := by ring
    _ ≤ 2 ^ 27 * r := by gcongr
    _ ≤ 2 ^ 27 * (r * E) := by
      gcongr
      exact le_mul_of_one_le_right hr0.le hE

theorem shrinking_spec_monitored (watch : Monitor) {s : Bool} {x : math.enclosures.Fraction} {size : Usize} {w : ℕ} {t : ℝ}
    (h : Exponent x size w t) (hi : Irrational (Real.exp (-t))) :
    Watch.approximate.shrinking watch s x size ⦃ r =>
      Approximates (if s then -Real.exp (-t) else Real.exp (-t)) r ⦄ := by
  unfold Watch.approximate.shrinking Watch.approximate.decay
  step with Watch.unit_spec watch 30#usize (by simp) as ⟨u, hu, huv⟩
  have hul : LimbsWithin 31 u := LimbsWithin.unit hu huv
  step with exponential_near_monitored watch h as ⟨m, hm, hmn⟩
  have hS : (2 : ℝ) ^ 27 ≤ (base : ℝ) ^ 15 := by
    rw [base_real, ← pow_mul]
    exact pow_le_pow_right₀ one_le_two (by norm_num)
  have hE : 1 ≤ Real.exp t := Real.one_le_exp h.nonneg
  obtain ⟨hm0, herr⟩ := inverse_error hS hE hmn
  have hm0 : 0 < Natural.value m := by exact_mod_cast hm0
  step with Watch.divide_spec watch hul hm.wf hm0 (by omega) as ⟨d, hd, _, hdv, _⟩
  have hund := under_div (Natural.value u) (Natural.value m) hm0
  rw [← hdv] at hund
  have huv : (Natural.value u : ℝ) = (base : ℝ) ^ 15 * (base : ℝ) ^ 15 := by
    rw [huv, ← pow_add]
    push_cast
    rfl
  rw [huv] at hund
  rw [one_div, ← Real.exp_neg] at herr
  have hres := abs_add_three hund.abs herr (by norm_num : (1 : ℝ) + 2 ^ 27 ≤ 2 ^ 28)
  exact decided_spec_monitored watch s hd (by omega) hi (small_error (by norm_num : 28 ≤ 32) hres)

theorem shrinking_spec {s : Bool} {x : math.enclosures.Fraction} {size : Usize} {w : ℕ} {t : ℝ}
    (h : Exponent x size w t) (hi : Irrational (Real.exp (-t))) :
    math.approximate.shrinking s x size ⦃ r =>
      Approximates (if s then -Real.exp (-t) else Real.exp (-t)) r ⦄ :=
  @shrinking_spec_monitored plain s x size w t h hi

/-! ### The exponential function -/

theorem is_below_spec {a : math.naturals.Natural} {n : Usize} (ha : LimbsWithin 4000 a) :
    math.approximate.is_below a n ⦃ r => r = true ↔ Natural.value a < 2 ^ n.val ⦄ := by
  unfold math.approximate.is_below
  have hu : 4294967295 ≤ Usize.max := by scalar_tac
  have hal := ha.length
  step with bit_length_spec ha.wf (by omega) as ⟨k, hk⟩
  rw [← Nat.size_le, ← hk]
  simp only [decide_eq_true_eq]
  scalar_tac

theorem size_of_spec {a : math.naturals.Natural} (h : Natural.value a < 2 ^ 15) :
    math.approximate.size_of a ⦃ r => r.val = (3 * Natural.value a + 3) / 64 + 1 ⦄ := by
  unfold math.approximate.size_of
  have hu : 4294967295 ≤ Usize.max := by scalar_tac
  have hb : Natural.value a < base := by rw [base_eq]; omega
  step with lowest_limb_value hb as ⟨l, hl⟩
  step as ⟨i, hi⟩
  have hil : i.val = Natural.value a := by
    rw [hi]
    scalar_tac
  step as ⟨j, hj⟩
  step as ⟨k, hk⟩
  step as ⟨n, hn⟩
  step as ⟨r, hr⟩
  omega

/-- A power of two below an exponential. -/
theorem exp_ge_of_whole {t : ℝ} {k : ℕ} (h : (2 * k : ℕ) ≤ t) : (2 : ℝ) ^ k ≤ Real.exp t := by
  apply two_pow_le_exp
  have h1 := Real.log_two_lt_d9
  have h2 : (0 : ℝ) ≤ k := Nat.cast_nonneg _
  push_cast at h
  nlinarith

theorem exp_beyond {t : ℝ} (h : Real.log 2 * limitBits ≤ t) : (limit : ℝ) ≤ Real.exp t := by
  rw [limit_real]
  exact two_pow_le_exp h

theorem exp_tiny {t : ℝ} (h : (256 : ℕ) ≤ t) : Real.exp (-t) ≤ 1 / 2 ^ 128 := by
  rw [Real.exp_neg, ← one_div]
  exact one_div_le_one_div_of_le (by positivity) (exp_ge_of_whole (k := 128) h)

theorem exp_of_spec_monitored (watch : Monitor) {a : math.rationals.Parts} (ha : Parts.Operand a) (hne : Parts.value a ≠ 0) :
    Watch.approximate.exp_of watch a ⦃ r => Approximates (Real.exp (Parts.value a)) r ⦄ := by
  unfold Watch.approximate.exp_of
  have hu : 4294967295 ≤ Usize.max := by scalar_tac
  step with Watch.divide_spec watch ha.numerator ha.wf.denominator ha.wf.pos (by omega)
    as ⟨d, hd, _, hdv, _⟩
  have hi := irrational_exp_rat _ hne
  have hm0 := magnitude_nonneg a
  have hund := under_div (Natural.value a.numerator) (Natural.value a.denominator) ha.wf.pos
  rw [← hdv] at hund
  change Under 1 _ (magnitude a) at hund
  have hexp : ∀ size : Usize, Natural.value d.quotient < 2 ^ 15 →
      size.val = (3 * Natural.value d.quotient + 3) / 64 + 1 → ∀ i : Usize,
      i.val = size.val + 18 → ∀ x : math.enclosures.Fraction,
      Fraction.Ok (1024 + i.val + 1) x → Fraction.value x ≤ magnitude a →
      (base : ℝ) ^ i.val * magnitude a ≤ (base : ℝ) ^ i.val * Fraction.value x + 1 →
      Exponent x size (Natural.value d.quotient) (magnitude a) := by
    intro size hw hs i hip x hx hxle hxn
    refine ⟨⟨hx.above.mono (by omega), hx.below.mono (by omega), hx.pos⟩, hw, hs, hm0,
      hund.near, ?_⟩
    rw [← hip, abs_sub_comm, abs_of_nonneg (by linarith), mul_sub]
    norm_num
    linarith
  split_ifs with hneg
  · have hval : (Parts.value a : ℝ) = -magnitude a := by rw [value_real, ite_eq_left hneg]
    rw [hval] at hi ⊢
    step with is_below_spec (n := 8#usize) (hd.mono (by omega : 1024 ≤ 4000)) as ⟨b, hb⟩
    have hb : b = true ↔ Natural.value d.quotient < 2 ^ 8 := hb
    split_ifs with hw
    · have hw := hb.mp hw
      have hw15 : Natural.value d.quotient < 2 ^ 15 := by omega
      step with size_of_spec hw15 as ⟨size, hsize⟩
      step as ⟨i, hip⟩
      step with shortened_spec_monitored watch (precision := i) ha.numerator ha.denominator ha.wf.pos (by omega)
        as ⟨x, hx, hxle, hxn⟩
      have hs := shrinking_spec_monitored watch (s := false) (hexp size hw15 hsize i hip x hx hxle hxn) hi
      simpa only [Bool.false_eq_true, ite_false] using hs
    · have hw : ¬ Natural.value d.quotient < 2 ^ 8 := fun h => hw (hb.mpr h)
      refine spec_mono nothing_spec fun r hr => hr.irrational hi ?_
      have h256 : ((256 : ℕ) : ℝ) ≤ magnitude a := by
        have h1 : 256 ≤ Natural.value d.quotient := by omega
        have h2 : ((256 : ℕ) : ℝ) ≤ Natural.value d.quotient := by exact_mod_cast h1
        exact h2.trans hund.le
      exact (rounded_tiny (Real.exp_pos _) (exp_tiny h256) false).symm
  · have hval : (Parts.value a : ℝ) = magnitude a := by rw [value_real, ite_eq_right hneg]
    rw [hval] at hi ⊢
    step with is_below_spec (n := 15#usize) (hd.mono (by omega : 1024 ≤ 4000)) as ⟨b, hb⟩
    have hb : b = true ↔ Natural.value d.quotient < 2 ^ 15 := hb
    split_ifs with hw
    · have hw15 := hb.mp hw
      step with size_of_spec hw15 as ⟨size, hsize⟩
      step as ⟨i, hip⟩
      step with shortened_spec_monitored watch (precision := i) ha.numerator ha.denominator ha.wf.pos (by omega)
        as ⟨x, hx, hxle, hxn⟩
      have hs := growing_spec_monitored watch (s := false) (hexp size hw15 hsize i hip x hx hxle hxn) hi
      simpa only [Bool.false_eq_true, ite_false] using hs
    · have hw : ¬ Natural.value d.quotient < 2 ^ 15 := fun h => hw (hb.mpr h)
      simp only [spec_ok]
      refine .inr ⟨hi, rounded_beyond ?_⟩
      rw [abs_of_pos (Real.exp_pos _)]
      apply exp_beyond
      have h1 : 32768 ≤ Natural.value d.quotient := by omega
      have h2 : ((32768 : ℕ) : ℝ) ≤ Natural.value d.quotient := by exact_mod_cast h1
      have h3 := Real.log_two_lt_d9
      have h4 : ((limitBits : ℕ) : ℝ) = 32768 := by unfold limitBits; norm_num
      rw [h4]
      push_cast at h2
      linarith [hund.le]

theorem exp_of_spec {a : math.rationals.Parts} (ha : Parts.Operand a) (hne : Parts.value a ≠ 0) :
    math.approximate.exp_of a ⦃ r => Approximates (Real.exp (Parts.value a)) r ⦄ :=
  @exp_of_spec_monitored plain a ha hne

/-- `exp` (`approximate`). -/
theorem exp_spec_monitored (watch : Monitor) {a : math.rationals.Rational} (ha : Operand a) :
    Watch.approximate.exp watch a ⦃ r => Approximates (Real.exp (Rational.value a)) r ⦄ := by
  unfold Watch.approximate.exp
  step with is_zero_rational_spec ha.wf as ⟨b, hb⟩
  split_ifs with h
  · refine spec_mono unity_spec fun r hr => hr.rational ?_
    rw [hb.mp h]
    simp
  · step with Watch.parts_spec watch ha as ⟨p, hp, hpo, hpv⟩
    rw [← hpv]
    exact exp_of_spec_monitored watch hp fun hz => h (hb.mpr (by rw [← hpv]; exact hz))

theorem exp_spec {a : math.rationals.Rational} (ha : Operand a) :
    math.approximate.exp a ⦃ r => Approximates (Real.exp (Rational.value a)) r ⦄ :=
  @exp_spec_monitored plain a ha

end Lemma.Proofs.Approximate
