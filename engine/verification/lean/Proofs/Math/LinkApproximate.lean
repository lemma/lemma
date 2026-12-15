module
public import Proofs.Math.LinkExact
public import Proofs.Math.ApproximatePower

/-! The link of the approximate functions of `engine/src/core/math/approximate.rs` to `approximate` of
`Specification.Ir.Primitives`.

The Rust decides, of each function and operands, whether the working precision tells the nearest
multiple of `10^-28`: that is `δRust`, the `Precision` of the specification, which holds exactly
where the Rust function does not return `NotDecided`. With it each Rust function gives what
`approximate δRust` says, and `δRust` is `Faithful`. -/

@[expose] public section

open Aeneas Aeneas.Std Result ControlFlow WP

namespace Lemma.Proofs

open Lemma.Proofs.Notions Approximate

/-- What the specification reads of what an approximate function returns. -/
noncomputable def Approximation.res (k : ℚ → Ir.Sc) :
    math.approximate.Approximation → Ir.Res
  | .Value r => Ir.exact k 0 (Rational.toQ r)
  | .TooLarge => .error .beyondExact
  | .OutsideDomain => .error .outsideDomain
  | .DivisionByZero => .error .divisionByZero
  | .NotDecided => .error .precisionNotEnough

/-- A number that the Rust gave, within the limit, is the number of the specification. -/
theorem Approximation.res_value (k : ℚ → Ir.Sc) {r : math.rationals.Rational}
    (h : Rational.Valid r) : Approximation.res k (.Value r) = .ok (Ir.make (k (Rational.toQ r)) 0) := by
  show Ir.exact k 0 _ = _
  unfold Ir.exact
  exact ite_eq_left h.fits

/-- What is known of a result for a real value `f` in the domain of the function: what the
function promises, and for a result that is not decided that `f` is not rational. -/
def Approximates' (f : ℝ) : math.approximate.Approximation → Prop
  | .NotDecided => Irrational f
  | r => Approximates f r

theorem approximates_weaken {f : ℝ} {r : math.approximate.Approximation} (h : Approximates f r) :
    Approximates' f r := by
  cases r with
  | NotDecided => exact h.1
  | _ => exact h

/-- What an approximate function says (`approximate`), when the Rust returns `r` and the precision
decides as the Rust does. -/
theorem approximate_eq {δ : Ir.Precision} {op : Ir.Op} {x y : ℚ} {k : ℚ → Ir.Sc}
    {r : math.approximate.Approximation} (hδ : δ op x y ↔ r ≠ .NotDecided)
    (hz : (op = .pow ∧ x = 0 ∧ y < 0) → r = .DivisionByZero)
    (hd : ¬ (op = .pow ∧ x = 0 ∧ y < 0) → Ir.InDomain op x y →
      Approximates' (Ir.realOf op x y) r)
    (ho : ¬ (op = .pow ∧ x = 0 ∧ y < 0) → ¬ Ir.InDomain op x y → r = .OutsideDomain) :
    Ir.approximate δ k op x y = Approximation.res k r := by
  unfold Ir.approximate
  by_cases h1 : op = .pow ∧ x = 0 ∧ y < 0
  · rw [ite_eq_left h1, hz h1]
    rfl
  · rw [ite_eq_right h1]
    by_cases h2 : Ir.InDomain op x y
    · rw [ite_eq_left h2]
      have hr := hd h1 h2
      by_cases hq : ∃ q : ℚ, (q : ℝ) = Ir.realOf op x y
      · rw [dite_eq_left hq]
        have hc : (hq.choose : ℝ) = Ir.realOf op x y := hq.choose_spec
        cases r with
        | Value v =>
          obtain ⟨_, hv | ⟨hirr, _⟩⟩ := hr
          · have : hq.choose = Rational.toQ v := by
              apply Rat.cast_injective (α := ℝ)
              rw [hc, ← hv]
              rfl
            rw [this]
            rfl
          · exact absurd ⟨_, hc⟩ hirr
        | TooLarge =>
          rcases hr with ⟨q, hq', hnl⟩ | ⟨hirr, _⟩
          · have : hq.choose = q := Rat.cast_injective (α := ℝ) (hc.trans hq'.symm)
            unfold Ir.exact Approximation.res
            rw [ite_eq_right (fun hf => hnl ((inLimit_iff_fits _).mpr (this ▸ hf)))]
          · exact absurd ⟨_, hc⟩ hirr
        | OutsideDomain => exact hr.elim
        | DivisionByZero => exact hr.elim
        | NotDecided => exact absurd ⟨_, hc⟩ hr
      · have hirr : Irrational (Ir.realOf op x y) := fun h => hq h
        rw [dite_eq_right hq]
        cases r with
        | Value v =>
          obtain ⟨_, hv | ⟨_, hv⟩⟩ := hr
          · exact absurd ⟨_, hv⟩ hq
          · rw [ite_eq_left (hδ.mpr (by simp))]
            show Ir.exact k 0 (Rounded _) = Ir.exact k 0 (Rational.toQ v)
            rw [show Rational.toQ v = Rounded (Ir.realOf op x y) from hv]
        | TooLarge =>
          rcases hr with ⟨q, hq', _⟩ | ⟨_, hnl⟩
          · exact absurd ⟨_, hq'⟩ hq
          · rw [ite_eq_left (hδ.mpr (by simp))]
            show Ir.exact k 0 (Ir.rounded _) = (.error .beyondExact : Ir.Res)
            unfold Ir.exact
            exact ite_eq_right (fun hf => hnl ((inLimit_iff_fits _).mpr hf))
        | OutsideDomain => exact hr.elim
        | DivisionByZero => exact hr.elim
        | NotDecided =>
          rw [ite_eq_right (fun h => hδ.mp h rfl)]
          rfl
    · rw [ite_eq_right h2, ho h1 h2]
      rfl

/-! ### The functions of one operand -/

/-- What the Rust proofs say of an approximate function of one operand `x`, in the terms of the
specification: in the domain the promise, or next to a pole of the tangent that it is not decided;
outside the domain, that it is. -/
def UnarySpec (op : Ir.Op) (x y : ℚ) (r : math.approximate.Approximation) : Prop :=
  (Ir.InDomain op x y → Approximates (Ir.realOf op x y) r ∨
      (op = .tan ∧ r = .NotDecided ∧ NearPole x)) ∧
    (¬ Ir.InDomain op x y → r = .OutsideDomain)

theorem UnarySpec.decided {op : Ir.Op} {x y : ℚ} {r : math.approximate.Approximation}
    (h : UnarySpec op x y r) (hd : Ir.InDomain op x y) : Approximates' (Ir.realOf op x y) r := by
  rcases h.1 hd with h1 | ⟨rfl, rfl, hp⟩
  · exact approximates_weaken h1
  · have hx : x ≠ 0 := by
      rintro rfl
      unfold NearPole at hp
      rw [Rat.cast_zero, Real.cos_zero, abs_one, poleWidth_eq] at hp
      norm_num at hp
    exact irrational_tan_rat x hx

theorem approximateUnary_ne_pow {op : Ir.Op}
    {f : math.rationals.Rational → Result math.approximate.Approximation}
    (hf : approximateUnary op = some f) : op ≠ .pow := by
  rintro rfl
  simp [approximateUnary] at hf

/-- The precision of the Rust, of a function of one operand. -/
theorem δRust_unary {op : Ir.Op} {f : math.rationals.Rational → Result math.approximate.Approximation}
    (hf : approximateUnary op = some f) {a : math.rationals.Rational} (ha : Rational.Valid a)
    {r : math.approximate.Approximation} (hr : f a = ok r) (y : ℚ) :
    δRust op (Rational.toQ a) y ↔ r ≠ .NotDecided := by
  have hp := approximateUnary_ne_pow hf
  have hd : δRust op (Rational.toQ a) y = (∀ f', approximateUnary op = some f' →
      ¬ ∃ a', Rational.Valid a' ∧ Rational.toQ a' = Rational.toQ a ∧ f' a' = ok .NotDecided) := by
    cases op <;> first | exact absurd rfl hp | rfl
  rw [hd]
  constructor
  · intro h hnd
    exact h f hf ⟨a, ha, rfl, by rw [hr, hnd]⟩
  · rintro hne f' hf' ⟨a', ha', hx, hfa⟩
    rw [hf] at hf'
    cases hf'
    have : a' = a := ha'.unique ha hx
    subst this
    rw [hr] at hfa
    exact hne (by simpa using hfa)

/-- A function of one operand, from what the Rust proofs say of it. -/
theorem approximate_unary_link {op : Ir.Op}
    {f : math.rationals.Rational → Result math.approximate.Approximation}
    (hf : approximateUnary op = some f) {a : math.rationals.Rational} (ha : Rational.Valid a)
    {r : math.approximate.Approximation} (hr : f a = ok r)
    (hs : ∀ y, UnarySpec op (Rational.toQ a) y r) :
    (∀ v, r = .Value v → Rational.Valid v) ∧
      ∀ k y, Ir.approximate δRust k op (Rational.toQ a) y = Approximation.res k r := by
  have hp := approximateUnary_ne_pow hf
  refine ⟨fun v hv => ?_, fun k y => ?_⟩
  · by_cases hd : Ir.InDomain op (Rational.toQ a) 0
    · have := (hs 0).decided hd
      rw [hv] at this
      exact this.1
    · have := (hs 0).2 hd
      rw [hv] at this
      cases this
  · exact approximate_eq (δRust_unary hf ha hr y) (fun h => absurd h.1 hp)
      (fun _ hd => (hs y).decided hd) (fun _ ho => (hs y).2 ho)

/-- What the Rust proofs say of each function of one operand. -/
theorem unary_spec {op : Ir.Op} {f : math.rationals.Rational → Result math.approximate.Approximation}
    (hf : approximateUnary op = some f) {a : math.rationals.Rational} (ha : Rational.Valid a) :
    ∃ r, f a = ok r ∧ ∀ y, UnarySpec op (Rational.toQ a) y r := by
  cases op <;> simp only [approximateUnary, reduceCtorEq, Option.some.injEq] at hf
  case sqrt =>
    subst hf
    obtain ⟨r, hr, h⟩ := spec_imp_exists (sqrt_spec ha)
    exact ⟨r, hr, fun y => ⟨fun hy => .inl (h.1 hy).1, fun hy => h.2 (not_le.mp hy)⟩⟩
  case exp =>
    subst hf
    obtain ⟨r, hr, h⟩ := spec_imp_exists (exp_spec ha)
    exact ⟨r, hr, fun y => ⟨fun _ => .inl h, fun hy => absurd trivial hy⟩⟩
  case log =>
    subst hf
    obtain ⟨r, hr, h⟩ := spec_imp_exists (log_spec ha)
    exact ⟨r, hr, fun y => ⟨fun hy => .inl (h.1 hy), fun hy => h.2 (not_lt.mp hy)⟩⟩
  case sin =>
    subst hf
    obtain ⟨r, hr, h⟩ := spec_imp_exists (sin_spec ha)
    exact ⟨r, hr, fun y => ⟨fun _ => .inl h, fun hy => absurd trivial hy⟩⟩
  case cos =>
    subst hf
    obtain ⟨r, hr, h⟩ := spec_imp_exists (cos_spec ha)
    exact ⟨r, hr, fun y => ⟨fun _ => .inl h, fun hy => absurd trivial hy⟩⟩
  case tan =>
    subst hf
    obtain ⟨r, hr, h⟩ := spec_imp_exists (tan_spec ha)
    exact ⟨r, hr, fun y => ⟨fun _ => h.imp_right fun h' => ⟨rfl, h'⟩,
      fun hy => absurd trivial hy⟩⟩
  case atan =>
    subst hf
    obtain ⟨r, hr, h⟩ := spec_imp_exists (atan_spec ha)
    exact ⟨r, hr, fun y => ⟨fun _ => .inl h, fun hy => absurd trivial hy⟩⟩
  case asin =>
    subst hf
    obtain ⟨r, hr, h⟩ := spec_imp_exists (asin_spec ha)
    exact ⟨r, hr, fun y => ⟨fun hy => .inl (h.1 (abs_le.mpr hy)),
      fun hy => h.2 (not_le.mp fun h' => hy (abs_le.mp h'))⟩⟩
  case acos =>
    subst hf
    obtain ⟨r, hr, h⟩ := spec_imp_exists (acos_spec ha)
    exact ⟨r, hr, fun y => ⟨fun hy => .inl (h.1 (abs_le.mpr hy)),
      fun hy => h.2 (not_le.mp fun h' => hy (abs_le.mp h'))⟩⟩

theorem approximate_unary_ok {op : Ir.Op}
    {f : math.rationals.Rational → Result math.approximate.Approximation}
    (hf : approximateUnary op = some f) {a : math.rationals.Rational} (ha : Rational.Valid a) :
    ∃ r, f a = ok r ∧ (∀ v, r = .Value v → Rational.Valid v) ∧
      ∀ k y, Ir.approximate δRust k op (Rational.toQ a) y = Approximation.res k r := by
  obtain ⟨r, hr, hs⟩ := unary_spec hf ha
  exact ⟨r, hr, approximate_unary_link hf ha hr hs⟩

/-! ### The power -/

/-- The precision of the Rust, of the power. -/
theorem δRust_pow {a b : math.rationals.Rational} (ha : Rational.Valid a) (hb : Rational.Valid b)
    {r : math.approximate.Approximation} (hr : math.approximate.power a b = ok r) :
    δRust .pow (Rational.toQ a) (Rational.toQ b) ↔ r ≠ .NotDecided := by
  show (¬ ∃ a' b', Rational.Valid a' ∧ Rational.Valid b' ∧ Rational.toQ a' = Rational.toQ a ∧
    Rational.toQ b' = Rational.toQ b ∧ math.approximate.power a' b' = ok .NotDecided) ↔ _
  constructor
  · intro h hnd
    exact h ⟨a, b, ha, hb, rfl, rfl, by rw [hr, hnd]⟩
  · rintro hne ⟨a', b', ha', hb', hx, hy, hfa⟩
    have h1 : a' = a := ha'.unique ha hx
    have h2 : b' = b := hb'.unique hb hy
    subst h1 h2
    rw [hr] at hfa
    exact hne (by simpa using hfa)

/-- `pow` (`powered`, `approximate`): the Rust gives what `approximate` says for the power. -/
theorem approximate_power_ok {a b : math.rationals.Rational} (ha : Rational.Valid a)
    (hb : Rational.Valid b) :
    ∃ r, math.approximate.power a b = ok r ∧ (∀ v, r = .Value v → Rational.Valid v) ∧
      ∀ k, Ir.approximate δRust k .pow (Rational.toQ a) (Rational.toQ b) = Approximation.res k r := by
  obtain ⟨r, hr, hs⟩ := spec_imp_exists (Approximate.power_spec ha hb)
  replace hs : IsPower (Rational.toQ a) (Rational.toQ b) r := hs
  have hz : (Ir.Op.pow = .pow ∧ Rational.toQ a = 0 ∧ Rational.toQ b < 0) →
      r = .DivisionByZero := fun h => by
    unfold IsPower at hs
    rw [ite_eq_left h.2] at hs
    exact hs
  have hd : ¬ (Ir.Op.pow = .pow ∧ Rational.toQ a = 0 ∧ Rational.toQ b < 0) →
      Ir.InDomain .pow (Rational.toQ a) (Rational.toQ b) →
      Approximates' (Ir.realOf .pow (Rational.toQ a) (Rational.toQ b)) r := by
    intro h1 h2
    unfold IsPower at hs
    rw [ite_eq_right (fun h => h1 ⟨rfl, h⟩), ite_eq_right h2] at hs
    exact approximates_weaken hs
  have ho : ¬ (Ir.Op.pow = .pow ∧ Rational.toQ a = 0 ∧ Rational.toQ b < 0) →
      ¬ Ir.InDomain .pow (Rational.toQ a) (Rational.toQ b) → r = .OutsideDomain := by
    intro h1 h2
    unfold IsPower at hs
    rw [ite_eq_right (fun h => h1 ⟨rfl, h⟩), ite_eq_left (not_not.mp h2)] at hs
    exact hs
  refine ⟨r, hr, fun v hv => ?_, fun k => approximate_eq (δRust_pow ha hb hr) hz hd ho⟩
  by_cases h1 : Rational.toQ a = 0 ∧ Rational.toQ b < 0
  · unfold IsPower at hs
    rw [ite_eq_left h1] at hs
    rw [hv] at hs
    cases hs
  · by_cases h2 : Ir.InDomain .pow (Rational.toQ a) (Rational.toQ b)
    · have := hd (fun h => h1 h.2) h2
      rw [hv] at this
      exact this.1
    · have := ho (fun h => h1 h.2) h2
      rw [hv] at this
      cases this

/-! ### The functions, one by one -/

theorem approximate_sqrt_ok {a : math.rationals.Rational} (ha : Rational.Valid a) :
    ∃ r, math.approximate.sqrt a = ok r ∧ (∀ v, r = .Value v → Rational.Valid v) ∧
      ∀ k y, Ir.approximate δRust k .sqrt (Rational.toQ a) y = Approximation.res k r :=
  approximate_unary_ok (op := .sqrt) rfl ha

theorem approximate_exp_ok {a : math.rationals.Rational} (ha : Rational.Valid a) :
    ∃ r, math.approximate.exp a = ok r ∧ (∀ v, r = .Value v → Rational.Valid v) ∧
      ∀ k y, Ir.approximate δRust k .exp (Rational.toQ a) y = Approximation.res k r :=
  approximate_unary_ok (op := .exp) rfl ha

theorem approximate_log_ok {a : math.rationals.Rational} (ha : Rational.Valid a) :
    ∃ r, math.approximate.log a = ok r ∧ (∀ v, r = .Value v → Rational.Valid v) ∧
      ∀ k y, Ir.approximate δRust k .log (Rational.toQ a) y = Approximation.res k r :=
  approximate_unary_ok (op := .log) rfl ha

theorem approximate_sin_ok {a : math.rationals.Rational} (ha : Rational.Valid a) :
    ∃ r, math.approximate.sin a = ok r ∧ (∀ v, r = .Value v → Rational.Valid v) ∧
      ∀ k y, Ir.approximate δRust k .sin (Rational.toQ a) y = Approximation.res k r :=
  approximate_unary_ok (op := .sin) rfl ha

theorem approximate_cos_ok {a : math.rationals.Rational} (ha : Rational.Valid a) :
    ∃ r, math.approximate.cos a = ok r ∧ (∀ v, r = .Value v → Rational.Valid v) ∧
      ∀ k y, Ir.approximate δRust k .cos (Rational.toQ a) y = Approximation.res k r :=
  approximate_unary_ok (op := .cos) rfl ha

theorem approximate_tan_ok {a : math.rationals.Rational} (ha : Rational.Valid a) :
    ∃ r, math.approximate.tan a = ok r ∧ (∀ v, r = .Value v → Rational.Valid v) ∧
      ∀ k y, Ir.approximate δRust k .tan (Rational.toQ a) y = Approximation.res k r :=
  approximate_unary_ok (op := .tan) rfl ha

theorem approximate_atan_ok {a : math.rationals.Rational} (ha : Rational.Valid a) :
    ∃ r, math.approximate.atan a = ok r ∧ (∀ v, r = .Value v → Rational.Valid v) ∧
      ∀ k y, Ir.approximate δRust k .atan (Rational.toQ a) y = Approximation.res k r :=
  approximate_unary_ok (op := .atan) rfl ha

theorem approximate_asin_ok {a : math.rationals.Rational} (ha : Rational.Valid a) :
    ∃ r, math.approximate.asin a = ok r ∧ (∀ v, r = .Value v → Rational.Valid v) ∧
      ∀ k y, Ir.approximate δRust k .asin (Rational.toQ a) y = Approximation.res k r :=
  approximate_unary_ok (op := .asin) rfl ha

theorem approximate_acos_ok {a : math.rationals.Rational} (ha : Rational.Valid a) :
    ∃ r, math.approximate.acos a = ok r ∧ (∀ v, r = .Value v → Rational.Valid v) ∧
      ∀ k y, Ir.approximate δRust k .acos (Rational.toQ a) y = Approximation.res k r :=
  approximate_unary_ok (op := .acos) rfl ha

/-! ### The precision is faithful -/

/-- The precision of the Rust decides every function whose real value is not next to the middle
of two multiples of `10^-28`, and the tangent where the cosine is not below `10^-76`. -/
theorem faithful_δRust : Ir.Faithful δRust := by
  intro op x y hdom hnh htan
  have hnh' : ¬ NearHalf (Ir.realOf op x y) := by
    rw [nearHalf_iff]
    exact hnh
  by_cases hp : op = .pow
  · subst hp
    rintro ⟨a, b, ha, hb, rfl, rfl, hfa⟩
    obtain ⟨r, hr, hs⟩ := spec_imp_exists (Approximate.power_spec ha hb)
    rw [hr] at hfa
    have hnd : r = .NotDecided := by simpa using hfa
    subst hnd
    unfold IsPower at hs
    split_ifs at hs with h1 h2
    exact hnh' hs.2
  · have hd : δRust op x y = (∀ f, approximateUnary op = some f →
        ¬ ∃ a, Rational.Valid a ∧ Rational.toQ a = x ∧ f a = ok .NotDecided) := by
      cases op <;> first | exact absurd rfl hp | rfl
    rw [hd]
    rintro f hf ⟨a, ha, rfl, hfa⟩
    obtain ⟨r, hr, hs⟩ := unary_spec hf ha
    rw [hr] at hfa
    have hnd : r = .NotDecided := by simpa using hfa
    subst hnd
    rcases (hs y).1 hdom with h | ⟨rfl, _, hpole⟩
    · exact hnh' h.2
    · rw [nearPole_iff] at hpole
      exact absurd (htan rfl) (not_le.mpr (by simpa using hpole))

end Lemma.Proofs
