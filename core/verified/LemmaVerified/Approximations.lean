import LemmaVerified.Numbers
import LemmaVerified.ApproximatePower

/-! The approximate functions of `CORE.md` 8.3 as the rules read them, and the second half of
theorem 9: an approximate function gives the result of 8.3. -/

open Aeneas Aeneas.Std Result ControlFlow WP

namespace Lemma.Proofs

open Rules Approximate

/-! ### Representations -/

theorem exact_unique {x y : rationals.Rational} (hx : Exact x) (hy : Exact y)
    (h : rational x = rational y) : x = y := by
  rw [rational_eq, rational_eq] at h
  exact (Rational.eq_iff ((exact_iff x).mp hx).wf ((exact_iff y).mp hy).wf).mpr h

theorem exact_fits {x : rationals.Rational} (hx : Exact x) : Fits (rational x) := by
  rw [fits_iff, rational_eq]
  exact ((exact_iff x).mp hx).fits

theorem representation_spec {q : ℚ} (h : ∃ x, Exact x ∧ rational x = q) :
    Exact (representation q) ∧ rational (representation q) = q := by
  unfold representation
  rw [dite_eq_left h]
  exact h.choose_spec

/-- A number within the limit has one representation. -/
theorem representation_rational {x : rationals.Rational} (hx : Exact x) :
    representation (rational x) = x := by
  obtain ⟨h1, h2⟩ := representation_spec ⟨x, hx, rfl⟩
  exact exact_unique h1 hx h2

/-- Every natural number is that of limbs without a zero that is there for nothing. -/
theorem exists_limbs (n : ℕ) : ∃ l : List U32, nat l = n ∧ NoZero l := by
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    by_cases h0 : n = 0
    · exact ⟨[], by rw [h0, nat_nil], fun h => absurd rfl h⟩
    · obtain ⟨l, hl, hz⟩ := ih (n / base) (Nat.div_lt_self (Nat.pos_of_ne_zero h0) (by decide))
      have hm : n % base < 2 ^ 32 := by
        have := Nat.mod_lt n base_pos
        rw [base_eq] at this ⊢
        omega
      refine ⟨⟨BitVec.ofNat 32 (n % base)⟩ :: l, ?_, ?_⟩
      · have hv : (⟨BitVec.ofNat 32 (n % base)⟩ : U32).val = n % base := by
          change (BitVec.ofNat 32 (n % base)).toNat = n % base
          rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt hm]
        rw [nat_cons, hv, hl, Nat.mod_add_div]
      · intro hne
        by_cases hln : l = []
        · subst hln
          change (BitVec.ofNat 32 (n % base)).toNat ≠ 0
          rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt hm]
          rw [nat_nil] at hl
          have := Nat.mod_add_div n base
          rw [← hl, Nat.mul_zero] at this
          omega
        · rw [List.getLast_cons hln]
          exact hz hln

theorem exists_natural {n : ℕ} (h : n < limit) :
    ∃ a : naturals.Natural, Natural.Wf a ∧ Natural.value a = n := by
  obtain ⟨l, hl, hz⟩ := exists_limbs n
  have hlen : l.length ≤ 1024 := by
    refine hz.length_le ?_
    rw [hl, ← limit_eq]
    exact h
  have hm : l.length ≤ Usize.max := by scalar_tac
  refine ⟨⟨alloc.vec.Vec.from l hm⟩, ?_, ?_⟩
  · unfold Natural.Wf
    rw [alloc.vec.Vec.from_val]
    exact hz
  · unfold Natural.value
    rw [alloc.vec.Vec.from_val]
    exact hl

/-- A number within the limit has a representation. -/
theorem exists_exact {q : ℚ} (h : Fits q) : ∃ x, Exact x ∧ rational x = q := by
  obtain ⟨n, hn, hnv⟩ := exists_natural (within_iff.mp h.1)
  obtain ⟨d, hd, hdv⟩ := exists_natural (within_iff.mp h.2)
  have hw : Rational.Wf ⟨decide (q < 0), n, d⟩ := by
    refine ⟨hn, hd, ?_, ?_, ?_⟩
    · rw [hdv]; exact q.den_pos
    · rw [hnv, hdv]; exact q.reduced
    · intro hs h0
      simp only [decide_eq_true_eq] at hs
      rw [hnv, Int.natAbs_eq_zero, Rat.num_eq_zero] at h0
      rw [h0] at hs
      exact lt_irrefl _ hs
  have hv : Rational.value ⟨decide (q < 0), n, d⟩ = q := by
    unfold Rational.value signed
    simp only [hnv, hdv, decide_eq_true_eq]
    have hq := Rat.num_div_den q
    split_ifs with hs
    · have h1 : q.num < 0 := Rat.num_neg.mpr hs
      rw [Nat.cast_natAbs, abs_of_neg h1, Int.cast_neg, neg_div, neg_neg, hq]
    · have h1 : 0 ≤ q.num := Rat.num_nonneg.mpr (not_lt.mp hs)
      rw [Nat.cast_natAbs, abs_of_nonneg h1, hq]
  refine ⟨_, (exact_iff _).mpr ⟨hw, ?_⟩, (rational_eq _).trans hv⟩
  rw [hv]
  exact fits_iff.mp h

theorem representation_exact {q : ℚ} (h : Fits q) : Exact (representation q) :=
  (representation_spec (exists_exact h)).1

theorem rational_representation {q : ℚ} (h : Fits q) : rational (representation q) = q :=
  (representation_spec (exists_exact h)).2

theorem representation_operand {q : ℚ} (h : Fits q) : Operand (representation q) :=
  (exact_iff _).mp (representation_exact h)

theorem representation_value {q : ℚ} (h : Fits q) : Rational.value (representation q) = q :=
  (rational_eq _).symm.trans (rational_representation h)

/-! ### What a function returns and what the rules read -/

theorem approximated_ok (kind : ℚ → Val) (r : approximate.Approximation) :
    approximated kind (ok r) = approximation kind r := by
  have h : ∃ y, (ok r : Result approximate.Approximation) = ok y := ⟨r, rfl⟩
  unfold approximated
  rw [dite_eq_left h]
  have hc : ∀ y, (ok r : Result approximate.Approximation) = ok y →
      approximation kind y = approximation kind r := by
    intro y hy
    rw [ok.injEq] at hy
    rw [hy]
  exact hc _ h.choose_spec

/-- A result, when it is a number, is one within the limit in lowest terms. -/
def Sound (r : approximate.Approximation) : Prop := ∀ y, r = .Value y → Exact y

theorem approximates_sound {f : ℝ} {r : approximate.Approximation} (h : Approximates f r) :
    Sound r := by
  rintro y rfl
  exact (exact_iff y).mpr h.1

theorem sound_outside : Sound .OutsideDomain := fun _ h => by cases h

theorem sound_division : Sound .DivisionByZero := fun _ h => by cases h

theorem sound_undecided : Sound .NotDecided := fun _ h => by cases h

theorem power_sound {x y : ℚ} {r : approximate.Approximation} (h : IsPower x y r) :
    Sound r := by
  unfold IsPower at h
  split_ifs at h
  · rw [h]; exact sound_division
  · rw [h]; exact sound_outside
  · exact approximates_sound h

theorem approximate_read {x y : Result approximate.Approximation} {P : approximate.Approximation → Prop}
    (hx : x ⦃ r => P r ⦄) (hy : y = x) (hp : ∀ r, P r → Sound r) :
    x ⦃ r => (∀ y, r = .Value y → Exact y) ∧
      ∀ kind, approximated kind y = approximation kind r ⦄ := by
  obtain ⟨r, hr, hP⟩ := spec_imp_exists hx
  rw [hy, hr, spec_ok]
  exact ⟨hp r hP, fun kind => approximated_ok kind r⟩

theorem approximate_sqrt_spec {a : rationals.Rational} (ha : Exact a) :
    approximate.sqrt a ⦃ r => (∀ y, r = .Value y → Exact y) ∧ ∀ kind,
      approximated kind (approximate.sqrt (representation (rational a))) =
        approximation kind r ⦄ := by
  refine approximate_read (sqrt_spec ((exact_iff a).mp ha)) (by rw [representation_rational ha])
    fun r hr => ?_
  by_cases h : 0 ≤ Rational.value a
  · exact approximates_sound (hr.1 h).1
  · rw [hr.2 (not_le.mp h)]; exact sound_outside

theorem approximate_sin_spec {a : rationals.Rational} (ha : Exact a) :
    approximate.sin a ⦃ r => (∀ y, r = .Value y → Exact y) ∧ ∀ kind,
      approximated kind (approximate.sin (representation (rational a))) =
        approximation kind r ⦄ :=
  approximate_read (sin_spec ((exact_iff a).mp ha)) (by rw [representation_rational ha])
    fun _ hr => approximates_sound hr

theorem approximate_cos_spec {a : rationals.Rational} (ha : Exact a) :
    approximate.cos a ⦃ r => (∀ y, r = .Value y → Exact y) ∧ ∀ kind,
      approximated kind (approximate.cos (representation (rational a))) =
        approximation kind r ⦄ :=
  approximate_read (cos_spec ((exact_iff a).mp ha)) (by rw [representation_rational ha])
    fun _ hr => approximates_sound hr

theorem approximate_tan_spec {a : rationals.Rational} (ha : Exact a) :
    approximate.tan a ⦃ r => (∀ y, r = .Value y → Exact y) ∧ ∀ kind,
      approximated kind (approximate.tan (representation (rational a))) =
        approximation kind r ⦄ := by
  refine approximate_read (tan_spec ((exact_iff a).mp ha)) (by rw [representation_rational ha])
    fun r hr => ?_
  rcases hr with hr | ⟨hr, _⟩
  · exact approximates_sound hr
  · rw [hr]; exact sound_undecided

theorem approximate_asin_spec {a : rationals.Rational} (ha : Exact a) :
    approximate.asin a ⦃ r => (∀ y, r = .Value y → Exact y) ∧ ∀ kind,
      approximated kind (approximate.asin (representation (rational a))) =
        approximation kind r ⦄ := by
  refine approximate_read (asin_spec ((exact_iff a).mp ha)) (by rw [representation_rational ha])
    fun r hr => ?_
  by_cases h : |Rational.value a| ≤ 1
  · exact approximates_sound (hr.1 h)
  · rw [hr.2 (not_le.mp h)]; exact sound_outside

theorem approximate_acos_spec {a : rationals.Rational} (ha : Exact a) :
    approximate.acos a ⦃ r => (∀ y, r = .Value y → Exact y) ∧ ∀ kind,
      approximated kind (approximate.acos (representation (rational a))) =
        approximation kind r ⦄ := by
  refine approximate_read (acos_spec ((exact_iff a).mp ha)) (by rw [representation_rational ha])
    fun r hr => ?_
  by_cases h : |Rational.value a| ≤ 1
  · exact approximates_sound (hr.1 h)
  · rw [hr.2 (not_le.mp h)]; exact sound_outside

theorem approximate_atan_spec {a : rationals.Rational} (ha : Exact a) :
    approximate.atan a ⦃ r => (∀ y, r = .Value y → Exact y) ∧ ∀ kind,
      approximated kind (approximate.atan (representation (rational a))) =
        approximation kind r ⦄ :=
  approximate_read (atan_spec ((exact_iff a).mp ha)) (by rw [representation_rational ha])
    fun _ hr => approximates_sound hr

theorem approximate_log_spec {a : rationals.Rational} (ha : Exact a) :
    approximate.log a ⦃ r => (∀ y, r = .Value y → Exact y) ∧ ∀ kind,
      approximated kind (approximate.log (representation (rational a))) =
        approximation kind r ⦄ := by
  refine approximate_read (log_spec ((exact_iff a).mp ha)) (by rw [representation_rational ha])
    fun r hr => ?_
  by_cases h : 0 < Rational.value a
  · exact approximates_sound (hr.1 h)
  · rw [hr.2 (not_lt.mp h)]; exact sound_outside

theorem approximate_exp_spec {a : rationals.Rational} (ha : Exact a) :
    approximate.exp a ⦃ r => (∀ y, r = .Value y → Exact y) ∧ ∀ kind,
      approximated kind (approximate.exp (representation (rational a))) =
        approximation kind r ⦄ :=
  approximate_read (exp_spec ((exact_iff a).mp ha)) (by rw [representation_rational ha])
    fun _ hr => approximates_sound hr

theorem approximate_power_spec {a b : rationals.Rational} (ha : Exact a) (hb : Exact b) :
    approximate.power a b ⦃ r => (∀ y, r = .Value y → Exact y) ∧ ∀ kind,
      approximated kind
          (approximate.power (representation (rational a)) (representation (rational b))) =
        approximation kind r ⦄ :=
  approximate_read (Approximate.power_spec ((exact_iff a).mp ha) ((exact_iff b).mp hb))
    (by rw [representation_rational ha, representation_rational hb]) fun _ hr => power_sound hr

/-! ### Theorem 9, the approximate functions -/

/-- The outcome of a function with the exact real value `f` (`CORE.md` 8.3): `f` itself when it is
rational and the multiple of `10^-28` nearest to it when it is not, within the limit; that this
number is beyond the limit; or that the working precision is not enough, for an `f` that is not
rational and is next to a half. -/
def Evaluated (kind : ℚ → Val) (f : ℝ) (o : Out) : Prop :=
  (∃ y : ℚ, o = .value (kind y) ∧ Fits y ∧ ((y : ℝ) = f ∨ Irrational f ∧ y = Rounded f)) ∨
  o = .veto (.computation .BeyondExact) ∧
    ((∃ y : ℚ, (y : ℝ) = f ∧ ¬ Fits y) ∨ Irrational f ∧ ¬ Fits (Rounded f)) ∨
  o = .veto (.computation .NotDecided) ∧ Irrational f ∧ NearHalf f

/-- The outcome of an approximate function with the exact real value `f` in its domain
(`CORE.md` 8.3): outside the domain it is that veto, and it is nowhere else. -/
def Approximated (kind : ℚ → Val) (f : ℝ) (inDomain : Prop) (o : Out) : Prop :=
  (inDomain → Evaluated kind f o) ∧
    (¬ inDomain → o = .veto (.computation .OutsideDomain))

theorem approximates_evaluated {f : ℝ} {r : approximate.Approximation} (h : Approximates f r)
    (kind : ℚ → Val) : Evaluated kind f (approximation kind r) := by
  cases r with
  | Value y =>
    refine .inl ⟨rational y, rfl, exact_fits ((exact_iff y).mpr h.1), ?_⟩
    rw [rational_eq]
    exact h.2
  | TooLarge =>
    refine .inr (.inl ⟨rfl, ?_⟩)
    simp only [fits_iff]
    exact h
  | NotDecided => exact .inr (.inr ⟨rfl, h⟩)
  | OutsideDomain => exact absurd h id
  | DivisionByZero => exact absurd h id

theorem approximates_always {f : ℝ} {r : approximate.Approximation} (h : Approximates f r)
    (kind : ℚ → Val) : Approximated kind f True (approximation kind r) :=
  ⟨fun _ => approximates_evaluated h kind, fun hn => absurd trivial hn⟩

theorem approximated_of {x : Result approximate.Approximation}
    {P : approximate.Approximation → Prop} (hx : x ⦃ r => P r ⦄) :
    ∃ r, P r ∧ ∀ kind, approximated kind x = approximation kind r := by
  obtain ⟨r, hr, hP⟩ := spec_imp_exists hx
  exact ⟨r, hP, fun kind => by rw [hr, approximated_ok]⟩

/-- `sqrt` (`CORE.md` 8.3). Its precision is always enough. -/
theorem sqrt_approximates (kind : ℚ → Val) {q : ℚ} (hq : Fits q) :
    Approximated kind √(q : ℝ) (0 ≤ q) (approximated kind (approximate.sqrt (representation q))) ∧
      approximated kind (approximate.sqrt (representation q)) ≠
        .veto (.computation .NotDecided) := by
  obtain ⟨r, hr, h⟩ := approximated_of (sqrt_spec (representation_operand hq))
  rw [representation_value hq] at hr
  rw [h]
  refine ⟨⟨fun h0 => approximates_evaluated (hr.1 h0).1 kind, fun h0 => ?_⟩, ?_⟩
  · rw [hr.2 (not_le.mp h0)]; rfl
  · by_cases h0 : 0 ≤ q
    · have := (hr.1 h0).2
      cases r <;> simp [approximation] at this ⊢
    · rw [hr.2 (not_le.mp h0)]; simp [approximation]

/-- `sin` (`CORE.md` 8.3). -/
theorem sin_approximates (kind : ℚ → Val) {q : ℚ} (hq : Fits q) :
    Approximated kind (Real.sin q) True
      (approximated kind (approximate.sin (representation q))) := by
  obtain ⟨r, hr, h⟩ := approximated_of (sin_spec (representation_operand hq))
  rw [representation_value hq] at hr
  rw [h]
  exact approximates_always hr kind

/-- `cos` (`CORE.md` 8.3). -/
theorem cos_approximates (kind : ℚ → Val) {q : ℚ} (hq : Fits q) :
    Approximated kind (Real.cos q) True
      (approximated kind (approximate.cos (representation q))) := by
  obtain ⟨r, hr, h⟩ := approximated_of (cos_spec (representation_operand hq))
  rw [representation_value hq] at hr
  rw [h]
  exact approximates_always hr kind

/-- `tan` (`CORE.md` 8.3). Its precision may also not be enough next to a pole. -/
theorem tan_approximates (kind : ℚ → Val) {q : ℚ} (hq : Fits q) :
    Approximated kind (Real.tan q) True
        (approximated kind (approximate.tan (representation q))) ∨
      approximated kind (approximate.tan (representation q)) =
        .veto (.computation .NotDecided) ∧ NearPole q := by
  obtain ⟨r, hr, h⟩ := approximated_of (tan_spec (representation_operand hq))
  rw [representation_value hq] at hr
  rw [h]
  rcases hr with hr | ⟨hr, hp⟩
  · exact .inl (approximates_always hr kind)
  · rw [hr]; exact .inr ⟨rfl, hp⟩

/-- `asin` (`CORE.md` 8.3), with results in `[-π/2, π/2]`. -/
theorem asin_approximates (kind : ℚ → Val) {q : ℚ} (hq : Fits q) :
    Approximated kind (Real.arcsin q) (|q| ≤ 1)
      (approximated kind (approximate.asin (representation q))) := by
  obtain ⟨r, hr, h⟩ := approximated_of (asin_spec (representation_operand hq))
  rw [representation_value hq] at hr
  rw [h]
  refine ⟨fun h0 => approximates_evaluated (hr.1 h0) kind, fun h0 => ?_⟩
  rw [hr.2 (not_le.mp h0)]; rfl

/-- `acos` (`CORE.md` 8.3), with results in `[0, π]`. -/
theorem acos_approximates (kind : ℚ → Val) {q : ℚ} (hq : Fits q) :
    Approximated kind (Real.arccos q) (|q| ≤ 1)
      (approximated kind (approximate.acos (representation q))) := by
  obtain ⟨r, hr, h⟩ := approximated_of (acos_spec (representation_operand hq))
  rw [representation_value hq] at hr
  rw [h]
  refine ⟨fun h0 => approximates_evaluated (hr.1 h0) kind, fun h0 => ?_⟩
  rw [hr.2 (not_le.mp h0)]; rfl

/-- `atan` (`CORE.md` 8.3), with results in `(-π/2, π/2)`. -/
theorem atan_approximates (kind : ℚ → Val) {q : ℚ} (hq : Fits q) :
    Approximated kind (Real.arctan q) True
      (approximated kind (approximate.atan (representation q))) := by
  obtain ⟨r, hr, h⟩ := approximated_of (atan_spec (representation_operand hq))
  rw [representation_value hq] at hr
  rw [h]
  exact approximates_always hr kind

/-- `log` (`CORE.md` 8.3). -/
theorem log_approximates (kind : ℚ → Val) {q : ℚ} (hq : Fits q) :
    Approximated kind (Real.log q) (0 < q)
      (approximated kind (approximate.log (representation q))) := by
  obtain ⟨r, hr, h⟩ := approximated_of (log_spec (representation_operand hq))
  rw [representation_value hq] at hr
  rw [h]
  refine ⟨fun h0 => approximates_evaluated (hr.1 h0) kind, fun h0 => ?_⟩
  rw [hr.2 (not_lt.mp h0)]; rfl

/-- `exp` (`CORE.md` 8.3). -/
theorem exp_approximates (kind : ℚ → Val) {q : ℚ} (hq : Fits q) :
    Approximated kind (Real.exp q) True
      (approximated kind (approximate.exp (representation q))) := by
  obtain ⟨r, hr, h⟩ := approximated_of (exp_spec (representation_operand hq))
  rw [representation_value hq] at hr
  rw [h]
  exact approximates_always hr kind

/-- `pow` (`CORE.md` 8.2 and 8.3), for every exponent: zero to an exponent below zero is a division
by zero, and an even root of a number below zero is outside the domain. -/
theorem power_approximates (kind : ℚ → Val) {p q : ℚ} (hp : Fits p) (hq : Fits q) :
    if p = 0 ∧ q < 0 then
      approximated kind (approximate.power (representation p) (representation q)) =
        .veto (.computation .DivisionByZero)
    else Approximated kind (realPower p q) (¬ (p < 0 ∧ Even q.den))
      (approximated kind (approximate.power (representation p) (representation q))) := by
  obtain ⟨r, hr, h⟩ := approximated_of
    (Approximate.power_spec (representation_operand hp) (representation_operand hq))
  rw [representation_value hp, representation_value hq] at hr
  rw [h]
  unfold IsPower at hr
  split_ifs at hr ⊢ with h1 h2
  · rw [hr]; rfl
  · exact ⟨fun hn => absurd h2 hn, fun _ => by rw [hr]; rfl⟩
  · exact ⟨fun _ => approximates_evaluated hr kind, fun hn => absurd h2 hn⟩

end Lemma.Proofs
