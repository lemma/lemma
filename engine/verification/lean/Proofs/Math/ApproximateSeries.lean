module
public import Proofs.Math.ApproximateObserved
public import Proofs.Math.ApproximateReals

/-! The series of `engine/src/core/math/enclosures.rs`: how far their sums are from the real values. -/

@[expose] public section

open Aeneas Aeneas.Std Result ControlFlow WP

namespace Lemma.Proofs.Approximate

/-! ### Rounding down -/

/-- A natural number below a real one, by an error at most. -/
structure Under (e : ℝ) (t : ℕ) (x : ℝ) : Prop where
  le : (t : ℝ) ≤ x
  near : x ≤ t + e

theorem Under.mono {e e' : ℝ} {t : ℕ} {x : ℝ} (h : Under e t x) (he : e ≤ e') : Under e' t x :=
  ⟨h.le, h.near.trans (by linarith)⟩

theorem Under.add {e f : ℝ} {t u : ℕ} {x y : ℝ} (h : Under e t x) (h' : Under f u y) :
    Under (e + f) (t + u) (x + y) := by
  constructor <;> push_cast <;> linarith [h.le, h.near, h'.le, h'.near]

theorem under_zero : Under 0 0 0 := by constructor <;> simp

theorem Under.abs {e : ℝ} {t : ℕ} {x : ℝ} (h : Under e t x) : |(t : ℝ) - x| ≤ e := by
  rw [abs_le]
  constructor <;> linarith [h.le, h.near]

theorem under_div (a b : ℕ) (hb : 0 < b) : Under 1 (a / b) ((a : ℝ) / b) := by
  refine ⟨Nat.cast_div_le, ?_⟩
  have hbr : (0 : ℝ) < b := by exact_mod_cast hb
  rw [div_le_iff₀ hbr]
  have h := (Nat.lt_mul_div_succ a hb).le
  have h' : ((a : ℕ) : ℝ) ≤ ((b * (a / b + 1) : ℕ) : ℝ) := by exact_mod_cast h
  push_cast at h'
  linarith

/-- A multiple by a quotient, rounded down. -/
theorem Under.times {e x : ℝ} {t : ℕ} (h : Under e t x) (p : ℕ) {q : ℕ} (hq : 0 < q) :
    Under (e * ((p : ℝ) / q) + 1) (t * p / q) (x * ((p : ℝ) / q)) := by
  have h1 := under_div (t * p) q hq
  have hr : 0 ≤ (p : ℝ) / q := by positivity
  have he : ((t * p : ℕ) : ℝ) / q = t * ((p : ℝ) / q) := by push_cast; ring
  have h2 := h1.le
  have h3 := h1.near
  rw [he] at h2 h3
  have h4 := mul_le_mul_of_nonneg_right h.le hr
  have h5 := mul_le_mul_of_nonneg_right h.near hr
  constructor <;> linarith

/-- A quotient, rounded down. -/
theorem Under.over {e x : ℝ} {t : ℕ} (h : Under e t x) {n : ℕ} (hn : 0 < n) :
    Under (e / n + 1) (t / n) (x / n) := by
  have := h.times 1 hn
  simpa [div_eq_mul_inv] using this

/-- A multiple by a quotient, over a number, rounded down. -/
theorem Under.term {e x : ℝ} {t : ℕ} (h : Under e t x) (p : ℕ) {q n : ℕ} (hq : 0 < q)
    (hn : 0 < n) : Under (e * ((p : ℝ) / q) / n + 1) (t * p / q / n) (x * ((p : ℝ) / q) / n) := by
  have := h.times p (Nat.mul_pos hq hn)
  rw [← Nat.div_div_eq_div_mul] at this
  push_cast at this
  have e1 : ∀ y : ℝ, y * ((p : ℝ) / (q * n)) = y * ((p : ℝ) / q) / n := by intro y; ring
  rwa [e1, e1] at this

/-! ### Fractions -/

/-- The real number a fraction stands for. -/
noncomputable def Fraction.value (x : math.enclosures.Fraction) : ℝ :=
  (Natural.value x.above : ℝ) / Natural.value x.below

/-- A fraction of two numbers of at most a number of limbs, the second not zero. -/
structure Fraction.Ok (k : ℕ) (x : math.enclosures.Fraction) : Prop where
  above : LimbsWithin k x.above
  below : LimbsWithin k x.below
  pos : 0 < Natural.value x.below

theorem Fraction.nonneg (x : math.enclosures.Fraction) : 0 ≤ Fraction.value x := by
  unfold Fraction.value
  positivity

theorem times_spec_monitored (watch : Monitor) {a : math.naturals.Natural} {x : math.enclosures.Fraction} {k l : ℕ}
    (ha : LimbsWithin k a) (hx : Fraction.Ok l x) (h : k + l ≤ 60000) :
    Watch.enclosures.times watch a x ⦃ r => LimbsWithin (k + l) r ∧ Natural.value r =
      Natural.value a * Natural.value x.above / Natural.value x.below ⦄ := by
  unfold Watch.enclosures.times
  step with Watch.multiply_spec watch ha hx.above (by omega) as ⟨m, hm, hmv⟩
  step with Watch.divide_spec watch hm hx.below.wf hx.pos (by omega) as ⟨d, hd, _, hdv, _⟩
  exact ⟨hd, by rw [hdv, hmv]⟩

theorem times_spec {a : math.naturals.Natural} {x : math.enclosures.Fraction} {k l : ℕ}
    (ha : LimbsWithin k a) (hx : Fraction.Ok l x) (h : k + l ≤ 60000) :
    math.enclosures.times a x ⦃ r => LimbsWithin (k + l) r ∧ Natural.value r =
      Natural.value a * Natural.value x.above / Natural.value x.below ⦄ :=
  @times_spec_monitored plain a x k l ha hx h

theorem over_spec_monitored (watch : Monitor) {a : math.naturals.Natural} {k : ℕ} (ha : LimbsWithin k a) {n : U32}
    (hn : 0 < n.val) (h : k ≤ 60000) :
    Watch.enclosures.over watch a n ⦃ r => LimbsWithin k r ∧
      Natural.value r = Natural.value a / n.val ⦄ := by
  unfold Watch.enclosures.over
  step as ⟨s, hs, hsv⟩
  step with Watch.divide_spec watch ha hs (by omega) (by omega) as ⟨d, hd, _, hdv, _⟩
  exact ⟨hd, by rw [hdv, hsv]⟩

theorem over_spec {a : math.naturals.Natural} {k : ℕ} (ha : LimbsWithin k a) {n : U32}
    (hn : 0 < n.val) (h : k ≤ 60000) :
    math.enclosures.over a n ⦃ r => LimbsWithin k r ∧
      Natural.value r = Natural.value a / n.val ⦄ :=
  @over_spec_monitored plain a k ha n hn h

/-! ### The exponential series -/

/-- What the sums of the exponential series are after a number of rounds. -/
structure TaylorInv (k : ℕ) (x : ℝ) (j : ℕ) (s : math.enclosures.Taylor) : Prop where
  zeroth : Natural.Wf s.zeroth
  first : Natural.Wf s.first
  second : Natural.Wf s.second
  third : Natural.Wf s.third
  term : Natural.Wf s.term
  zeroth_under : Under (3 * j) (Natural.value s.zeroth) ((base : ℝ) ^ k * expSum x 0 j)
  first_under : Under (3 * j) (Natural.value s.first) ((base : ℝ) ^ k * expSum x 1 j)
  second_under : Under (3 * j) (Natural.value s.second) ((base : ℝ) ^ k * expSum x 2 j)
  third_under : Under (3 * j) (Natural.value s.third) ((base : ℝ) ^ k * expSum x 3 j)
  term_under : Under (if j = 0 then 0 else 3) (Natural.value s.term)
    ((base : ℝ) ^ k * expTerm x (4 * j))
  count : s.count.val = 4 * j

theorem base_pow_pos (k : ℕ) : (0 : ℝ) < (base : ℝ) ^ k := by
  have : (0 : ℝ) < base := by exact_mod_cast base_pos
  positivity

/-- A term that is not zero has an early place. -/
theorem place_le {k n t : ℕ} {x e : ℝ} (h0 : 0 ≤ x) (h2 : x ≤ 2)
    (h : Under e t ((base : ℝ) ^ k * expTerm x n)) (ht : 0 < t) : n ≤ 32 * k + 4 := by
  have h1 : (1 : ℝ) ≤ t := by exact_mod_cast ht
  have h3 := expTerm_le h0 h2 n
  have hp := base_pow_pos k
  have h4 : (2 : ℝ) ^ n ≤ (2 : ℝ) ^ (32 * k + 4) := by
    calc (2 : ℝ) ^ n = 1 * 2 ^ n := (one_mul _).symm
      _ ≤ (base : ℝ) ^ k * expTerm x n * 2 ^ n := by gcongr; exact h1.trans h.le
      _ = (base : ℝ) ^ k * (expTerm x n * 2 ^ n) := by ring
      _ ≤ (base : ℝ) ^ k * 16 := by gcongr
      _ = _ := by
        have : ((base ^ k : ℕ) : ℝ) = ((2 ^ (32 * k) : ℕ) : ℝ) := by rw [base_pow]
        push_cast at this
        rw [this, pow_add]
        norm_num
  by_contra hn
  have : (2 : ℝ) ^ (32 * k + 4) < (2 : ℝ) ^ n := pow_lt_pow_right₀ (by norm_num) (by omega)
  linarith

theorem expTerm_le_sixteen {x : ℝ} (h0 : 0 ≤ x) (h2 : x ≤ 2) (n : ℕ) : expTerm x n ≤ 16 := by
  have h := expTerm_le h0 h2 n
  have h1 : (1 : ℝ) ≤ 2 ^ n := one_le_pow₀ (by norm_num)
  have := expTerm_nonneg h0 n
  nlinarith

theorem expSum_le {x : ℝ} (h0 : 0 ≤ x) (h2 : x ≤ 2) (r j : ℕ) : expSum x r j ≤ 16 * j := by
  induction j with
  | zero => simp [expSum_zero]
  | succ j ih =>
    rw [expSum_succ]
    have := expTerm_le_sixteen h0 h2 (4 * j + r)
    push_cast
    linarith

/-- A number below a multiple of a unit. -/
theorem sized_of_le {a : math.naturals.Natural} {k : ℕ} {c : ℝ} (ha : Natural.Wf a)
    (h : (Natural.value a : ℝ) ≤ (base : ℝ) ^ k * c) (hc : c < base) : LimbsWithin (k + 1) a := by
  refine LimbsWithin.of_lt ha ?_
  have hp := base_pow_pos k
  have : (Natural.value a : ℝ) < (base : ℝ) ^ (k + 1) := by
    rw [pow_succ]
    exact lt_of_le_of_lt h (by gcongr)
  exact_mod_cast this

/-- The next term, with the error of the one before. -/
theorem next_term_spec_monitored (watch : Monitor) {a : math.naturals.Natural} {x : math.enclosures.Fraction} {k l n : ℕ} {e f : ℝ}
    (ha : Natural.Wf a) (hx : Fraction.Ok l x) (h : k + l ≤ 50000) (h2 : Fraction.value x ≤ 2)
    (hu : Under e (Natural.value a) ((base : ℝ) ^ k * expTerm (Fraction.value x) n))
    (he : 0 ≤ e) (hf : e * 2 / (n + 1 : ℕ) + 1 ≤ f) {i : U32} (hi : i.val = n + 1) :
    Watch.enclosures.next_term watch a x i ⦃ r => Natural.Wf r ∧
        Under f (Natural.value r) ((base : ℝ) ^ k * expTerm (Fraction.value x) (n + 1)) ∧
        (Natural.value r : ℝ) ≤ Natural.value a * 2 / (n + 1 : ℕ) ⦄ := by
  unfold Watch.enclosures.next_term
  have h0 := Fraction.nonneg x
  have hs : LimbsWithin (k + 1) a := sized_of_le ha
    (hu.le.trans (mul_le_mul_of_nonneg_left (expTerm_le_sixteen h0 h2 n) (base_pow_pos k).le))
    (by rw [base_eq]; norm_num)
  step with times_spec_monitored watch hs hx (by omega) as ⟨m, hm, hmv⟩
  step with over_spec_monitored watch hm (n := i) (by omega) (by omega) as ⟨r, hr, hrv⟩
  have hnp : (0 : ℝ) < ((n + 1 : ℕ) : ℝ) := by positivity
  have ht := hu.term (Natural.value x.above) hx.pos (Nat.succ_pos n)
  have hte : Natural.value r = Natural.value a * Natural.value x.above /
      Natural.value x.below / (n + 1) := by rw [hrv, hmv, hi]
  rw [← hte] at ht
  have hself := (Under.mk (e := 0) (t := Natural.value a) (x := Natural.value a) (le_refl _)
    (by simp)).term (Natural.value x.above) hx.pos (Nat.succ_pos n)
  rw [← hte] at hself
  refine ⟨hr.wf, ?_, ?_⟩
  · rw [expTerm_succ, ← mul_div_assoc, ← mul_assoc]
    refine ht.mono (le_trans ?_ hf)
    have : e * Fraction.value x ≤ e * 2 := mul_le_mul_of_nonneg_left h2 he
    change e * Fraction.value x / (n + 1 : ℕ) + 1 ≤ _
    gcongr
  · refine hself.le.trans ?_
    change _ * Fraction.value x / _ ≤ _
    gcongr

theorem next_term_spec {a : math.naturals.Natural} {x : math.enclosures.Fraction} {k l n : ℕ} {e f : ℝ}
    (ha : Natural.Wf a) (hx : Fraction.Ok l x) (h : k + l ≤ 50000) (h2 : Fraction.value x ≤ 2)
    (hu : Under e (Natural.value a) ((base : ℝ) ^ k * expTerm (Fraction.value x) n))
    (he : 0 ≤ e) (hf : e * 2 / (n + 1 : ℕ) + 1 ≤ f) {i : U32} (hi : i.val = n + 1) :
    math.enclosures.next_term a x i ⦃ r => Natural.Wf r ∧
        Under f (Natural.value r) ((base : ℝ) ^ k * expTerm (Fraction.value x) (n + 1)) ∧
        (Natural.value r : ℝ) ≤ Natural.value a * 2 / (n + 1 : ℕ) ⦄ :=
  @next_term_spec_monitored plain a x k l n e f ha hx h h2 hu he hf i hi

theorem taylor_round_spec_monitored (watch : Monitor) {s : math.enclosures.Taylor} {x : math.enclosures.Fraction} {k l j : ℕ}
    (hx : Fraction.Ok l x) (hk : k ≤ 4096) (hl : l ≤ 8192) (h2 : Fraction.value x ≤ 2)
    (h : TaylorInv k (Fraction.value x) j s) (hpos : 0 < Natural.value s.term) :
    Watch.enclosures.taylor_round watch s x ⦃ r => TaylorInv k (Fraction.value x) (j + 1) r ∧
      Natural.value r.term < Natural.value s.term ⦄ := by
  have h0 := Fraction.nonneg x
  have hu := usize_large
  have hj : 4 * j ≤ 131076 := by
    have := place_le h0 h2 h.term_under hpos
    omega
  have hc := h.count
  unfold Watch.enclosures.taylor_round
  have hjr : (j : ℝ) ≤ 40000 := by
    have : j ≤ 40000 := by omega
    exact_mod_cast this
  have hsum : ∀ {a : math.naturals.Natural} {r : ℕ}, Natural.Wf a →
      Under (3 * j) (Natural.value a) ((base : ℝ) ^ k * expSum (Fraction.value x) r j) →
      a.limbs.val.length < 65536 := by
    intro a r ha hua
    have := (sized_of_le ha (hua.le.trans (mul_le_mul_of_nonneg_left
      (expSum_le h0 h2 r j) (base_pow_pos k).le)) (by rw [base_eq]; norm_num; linarith)).length
    omega
  have hterm : ∀ {a : math.naturals.Natural} {n : ℕ} {e : ℝ}, Natural.Wf a →
      Under e (Natural.value a) ((base : ℝ) ^ k * expTerm (Fraction.value x) n) →
      a.limbs.val.length < 65536 := by
    intro a n e ha hua
    have := (sized_of_le ha (hua.le.trans (mul_le_mul_of_nonneg_left
      (expTerm_le_sixteen h0 h2 n) (base_pow_pos k).le)) (by rw [base_eq]; norm_num)).length
    omega
  have e0 : (0 : ℝ) ≤ (if j = 0 then 0 else 3) := by split_ifs <;> norm_num
  have e1 : (0 : ℝ) ≤ (if j = 0 then 1 else 3) := by split_ifs <;> norm_num
  have e2 : (0 : ℝ) ≤ (if j = 0 then 2 else 3) := by split_ifs <;> norm_num
  have hj1 : j ≠ 0 → (1 : ℝ) ≤ j := fun h => by exact_mod_cast Nat.pos_of_ne_zero h
  have hlast : ∀ m : ℕ, 2 ≤ m → (3 : ℝ) * 2 / (4 * j + m + 1 : ℕ) + 1 ≤ 3 := by
    intro m hm
    have hmr : (2 : ℝ) ≤ m := by exact_mod_cast hm
    have : (0 : ℝ) ≤ j := j.cast_nonneg
    rw [← le_sub_iff_add_le, div_le_iff₀ (by positivity)]
    push_cast
    linarith
  step as ⟨i1, hi1⟩
  step with next_term_spec_monitored watch (i := i1) (f := if j = 0 then 1 else 3) h.term hx (by omega) h2 h.term_under e0
    (by
      split_ifs with hz
      · simp [hz]
      · rw [← le_sub_iff_add_le, div_le_iff₀ (by positivity)]
        push_cast
        linarith [hj1 hz]) (by omega) as ⟨t1, ht1, hu1, hv1⟩
  step as ⟨i2, hi2⟩
  step with next_term_spec_monitored watch (i := i2) (f := if j = 0 then 2 else 3) ht1 hx (by omega) h2 hu1 e1
    (by
      split_ifs with hz
      · simp [hz]; norm_num
      · rw [← le_sub_iff_add_le, div_le_iff₀ (by positivity)]
        push_cast
        linarith [hj1 hz]) (by omega) as ⟨t2, ht2, hu2, hv2⟩
  step as ⟨i3, hi3⟩
  step with next_term_spec_monitored watch (i := i3) (f := 3) ht2 hx (by omega) h2 hu2 e2
    (by
      refine le_trans ?_ (hlast 2 le_rfl)
      gcongr
      split_ifs <;> norm_num) (by omega) as ⟨t3, ht3, hu3, hv3⟩
  step as ⟨i4, hi4⟩
  step with next_term_spec_monitored watch (i := i4) (f := 3) ht3 hx (by omega) h2 hu3 (by norm_num)
    (hlast 3 (by omega)) (by omega) as ⟨t4, ht4, hu4, hv4⟩
  have d1 : (if j = 0 then (0 : ℝ) else 3) ≤ 3 := by split_ifs <;> norm_num
  have d2 : (if j = 0 then (1 : ℝ) else 3) ≤ 3 := by split_ifs <;> norm_num
  have d3 : (if j = 0 then (2 : ℝ) else 3) ≤ 3 := by split_ifs <;> norm_num
  step with Watch.sum_spec watch s.zeroth s.term (hsum h.zeroth h.zeroth_under)
    (hterm h.term h.term_under) as ⟨a0, ha0, hva0⟩
  step with Watch.sum_spec watch s.first t1 (hsum h.first h.first_under)
    (hterm ht1 hu1) as ⟨a1, ha1, hva1⟩
  step with Watch.sum_spec watch s.second t2 (hsum h.second h.second_under)
    (hterm ht2 hu2) as ⟨a2, ha2, hva2⟩
  step with Watch.sum_spec watch s.third t3 (hsum h.third h.third_under)
    (hterm ht3 hu3) as ⟨a3, ha3, hva3⟩
  have e3 : (3 : ℝ) * j + 3 = 3 * ((j + 1 : ℕ) : ℝ) := by push_cast; ring
  refine ⟨⟨ha0, ha1, ha2, ha3, ht4, ?_, ?_, ?_, ?_, ?_, ?_⟩, ?_⟩
  · rw [hva0, expSum_succ, mul_add, ← e3]
    exact h.zeroth_under.add (h.term_under.mono d1)
  · rw [hva1, expSum_succ, mul_add, ← e3]
    exact h.first_under.add (hu1.mono d2)
  · rw [hva2, expSum_succ, mul_add, ← e3]
    exact h.second_under.add (hu2.mono d3)
  · rw [hva3, expSum_succ, mul_add, ← e3]
    exact h.third_under.add hu3
  · rw [ite_eq_right (Nat.succ_ne_zero j)]
    exact hu4
  · simp only; omega
  · have hj0 : (0 : ℝ) ≤ j := j.cast_nonneg
    have b1 : (Natural.value t1 : ℝ) ≤ Natural.value s.term * 2 := by
      refine hv1.trans (div_le_self (by positivity) ?_)
      push_cast; linarith
    have b2 : (Natural.value t2 : ℝ) ≤ Natural.value t1 := by
      refine hv2.trans ?_
      rw [div_le_iff₀ (by positivity)]
      push_cast
      nlinarith [(Natural.value t1).cast_nonneg (α := ℝ)]
    have b3 : (Natural.value t3 : ℝ) ≤ Natural.value t2 * 2 / 3 := by
      refine hv3.trans ?_
      gcongr
      push_cast; linarith
    have b4 : (Natural.value t4 : ℝ) ≤ Natural.value t3 * 2 / 4 := by
      refine hv4.trans ?_
      gcongr
      push_cast; linarith
    have hp : (0 : ℝ) < Natural.value s.term := by exact_mod_cast hpos
    have : (Natural.value t4 : ℝ) < Natural.value s.term := by linarith
    exact_mod_cast this

theorem taylor_round_spec {s : math.enclosures.Taylor} {x : math.enclosures.Fraction} {k l j : ℕ}
    (hx : Fraction.Ok l x) (hk : k ≤ 4096) (hl : l ≤ 8192) (h2 : Fraction.value x ≤ 2)
    (h : TaylorInv k (Fraction.value x) j s) (hpos : 0 < Natural.value s.term) :
    math.enclosures.taylor_round s x ⦃ r => TaylorInv k (Fraction.value x) (j + 1) r ∧
      Natural.value r.term < Natural.value s.term ⦄ :=
  @taylor_round_spec_monitored plain s x k l j hx hk hl h2 h hpos

/-- The sums of the exponential series, when its next term is below a unit. -/
structure TaylorDone (k : ℕ) (x : ℝ) (s : math.enclosures.Taylor) : Prop where
  zeroth : Natural.Wf s.zeroth
  first : Natural.Wf s.first
  second : Natural.Wf s.second
  third : Natural.Wf s.third
  sums : ∃ j : ℕ, 0 < j ∧ j ≤ 40000 ∧
    Under (3 * j) (Natural.value s.zeroth) ((base : ℝ) ^ k * expSum x 0 j) ∧
    Under (3 * j) (Natural.value s.first) ((base : ℝ) ^ k * expSum x 1 j) ∧
    Under (3 * j) (Natural.value s.second) ((base : ℝ) ^ k * expSum x 2 j) ∧
    Under (3 * j) (Natural.value s.third) ((base : ℝ) ^ k * expSum x 3 j) ∧
    (base : ℝ) ^ k * expTerm x (4 * j) ≤ 3

theorem taylor_spec_monitored (watch : Monitor) {x : math.enclosures.Fraction} {l : ℕ} {precision : Usize}
    (hx : Fraction.Ok l x) (hk : precision.val ≤ 4096) (hl : l ≤ 8192)
    (h2 : Fraction.value x ≤ 2) :
    Watch.enclosures.taylor watch x precision ⦃ r => TaylorDone precision.val (Fraction.value x) r ⦄ := by
  have h0 := Fraction.nonneg x
  unfold Watch.enclosures.taylor
  step as ⟨z, hz, hzv⟩
  step as ⟨u, hu, huv⟩
  have hloop : Watch.enclosures.taylor_loop watch x ⟨z, z, z, z, u, 0#u32⟩ ⦃ p => ∃ j, 0 < j ∧ TaylorInv precision.val (Fraction.value x) j
        ⟨p.1, p.2.1, p.2.2.1, p.2.2.2.1, p.2.2.2.2.1, p.2.2.2.2.2⟩ ∧ j ≤ 40000 ∧
        Natural.value p.2.2.2.2.1 = 0 ⦄ := by
    unfold Watch.enclosures.taylor_loop
    apply loop.spec_decr_nat
      (measure := fun (s : math.enclosures.Taylor) => Natural.value s.term)
      (inv := fun s => ∃ j, (j = 0 → 0 < Natural.value s.term) ∧ j ≤ 40000 ∧
        TaylorInv precision.val (Fraction.value x) j s)
    · rintro s ⟨j, hj, hj4, hs⟩
      unfold Watch.enclosures.taylor_loop.body
      step with is_zero_spec hs.term as ⟨b, hb⟩
      split_ifs with hc
      · simp only [spec_ok]
        have hz0 := hb.mp hc
        refine ⟨j, ?_, hs, hj4, hz0⟩
        by_contra hn
        have := hj (by omega)
        omega
      · have hpos : 0 < Natural.value s.term := Nat.pos_of_ne_zero fun h => hc (hb.mpr h)
        have hpl := place_le h0 h2 hs.term_under hpos
        step with taylor_round_spec_monitored watch hx hk hl h2 hs hpos as ⟨r, hr, hlt⟩
        exact ⟨⟨j + 1, by omega, by omega, hr⟩, hlt⟩
    · refine ⟨0, fun _ => ?_, by omega, ⟨hz, hz, hz, hz, hu, ?_, ?_, ?_, ?_, ?_, ?_⟩⟩
      · rw [huv]; exact pow_base_pos _
      · simp [hzv, expSum_zero, under_zero]
      · simp [hzv, expSum_zero, under_zero]
      · simp [hzv, expSum_zero, under_zero]
      · simp [hzv, expSum_zero, under_zero]
      · rw [huv, ite_eq_left rfl, Nat.mul_zero, expTerm_zero, mul_one]
        constructor <;> simp
      · simp
  step with hloop as ⟨p0, p1, p2, p3, p4, p5, j, hj, h, hj4, ht⟩
  refine ⟨h.zeroth, h.first, h.second, h.third, j, hj, hj4, h.zeroth_under, h.first_under,
    h.second_under, h.third_under, ?_⟩
  have := h.term_under.near
  simp only [ht, Nat.cast_zero, zero_add, ite_eq_right hj.ne'] at this
  exact this

theorem taylor_spec {x : math.enclosures.Fraction} {l : ℕ} {precision : Usize}
    (hx : Fraction.Ok l x) (hk : precision.val ≤ 4096) (hl : l ≤ 8192)
    (h2 : Fraction.value x ≤ 2) :
    math.enclosures.taylor x precision ⦃ r => TaylorDone precision.val (Fraction.value x) r ⦄ :=
  @taylor_spec_monitored plain x l precision hx hk hl h2

end Lemma.Proofs.Approximate
