module
public import Proofs.Math.RationalsArith

/-! Rational numbers (`engine/src/core/math/rationals.rs`): rounding to a multiple of a step (`round`,
`floor`, `ceiling`) and the floor (`floor_integer`), of numbers in the small form on machine numbers
below `2^256`, and otherwise on parts. -/

@[expose] public section

open Aeneas Aeneas.Std Result ControlFlow WP

namespace Lemma.Proofs

/-! ### Rounding -/

/-- A number rounded to an integer, an exact half away from zero (`nearest`). -/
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

open Lemma.Link Lemma.Ir.Execution

private theorem goes_away_checked (m : math.rationals.Rounding) (s : Bool)
    {r b : math.naturals.Natural} {k : ℕ} (hr : LimbsWithin k r) (hb : Natural.Wf b)
    (hk : k ≤ 65000) :
    ∃ c events, (c = true ↔ Away m s (Natural.value r) (Natural.value b)) ∧
      LimbWrites (k + 1) events ∧ events.length ≤ 2 ∧
      LimbResult (fun slot state => math.rationals.try_goes_away slot state m s r b) c events := by
  obtain ⟨z,test,hz⟩ := spec_imp_exists (is_zero_spec hr.wf)
  cases m with
  | Down =>
    refine ⟨s && !z,[],by simp [Away,← hz],.empty,by decide,?_⟩
    intro M trace slot state prior fresh live
    cases s <;> simp [math.rationals.try_goes_away,test] <;> exact CopyTrace.done _ live
  | Up =>
    refine ⟨!s && !z,[],by simp [Away,← hz],.empty,by decide,?_⟩
    intro M trace slot state prior fresh live
    cases s <;> simp [math.rationals.try_goes_away,test] <;> exact CopyTrace.done _ live
  | Nearest =>
    have := usize_large
    have rl := hr.length
    obtain ⟨d,wf,dv,dl,doubled⟩ := scale_checked r.limbs.deref 2#u32 0#u32 (by rw [deref_val]; omega)
    rw [deref_val] at dl dv
    have val : Natural.value d = 2 * Natural.value r := by simpa [Natural.value] using dv
    obtain ⟨o,cmp,ho⟩ := spec_imp_exists (compare_natural_spec wf hb)
    obtain ⟨c,less,hc⟩ := spec_imp_exists (is_less_order_spec o)
    refine ⟨!c,scaleLimbEvents r.limbs.val.length d.limbs.val.length,?_,.work dl (by omega),
      limb_length _ _,?_⟩
    · rw [val] at ho
      cases o <;> simp only [OrderOf] at ho <;> cases c <;> simp [Away] at hc ⊢ <;> omega
    rw [deref_val] at doubled
    apply LimbResult.map doubled
    · intro M slot u v call
      simp only [math.rationals.try_goes_away,call,bind_ok,uncurry,
        core.result.Result.Insts.CoreOpsTry.branch,cmp,less]
      cases c <;> rfl
    · intro M slot u v reason denied
      simp [math.rationals.try_goes_away,denied,uncurry,core.result.Result.Insts.CoreOpsTry.branch,
        core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual,core.convert.FromSame.from]

theorem rounded_checked (m : math.rationals.Rounding) (s : Bool) {a b : math.naturals.Natural} {k : ℕ}
    (ha : LimbsWithin k a) (hb : Natural.Wf b) (h0 : 0 < Natural.value b) (hk : k ≤ 64000) :
    ∃ r events, LimbsWithin (k + 1) r ∧
      signed s (Natural.value r) = roundBy m (signed s ((Natural.value a : ℚ) / Natural.value b)) ∧
      Natural.value r ≤ Natural.value a ∧ RoundedWrites k events ∧
      LimbCall (fun slot state => math.rationals.try_rounded slot state m s a b) r events := by
  have := usize_large
  have al := ha.length
  obtain ⟨d,work,hq,hr,hqv,hrv,divWrites,divide⟩ := divide_checked ha.wf hb h0 (by omega)
  have q : LimbsWithin k d.quotient :=
    .of_lt hq (by rw [hqv]; exact lt_of_le_of_lt (Nat.div_le_self _ _) ha.lt)
  have rest : LimbsWithin k d.remainder :=
    .of_lt hr (by rw [hrv]; exact lt_of_le_of_lt (Nat.mod_le _ _) ha.lt)
  obtain ⟨c,test,hc,tw,tc,decision⟩ := goes_away_checked m s rest hb (by omega)
  rw [hrv] at hc
  have ql := q.length
  have step : ∃ r events, LimbsWithin (k + 1) r ∧
      signed s (Natural.value r) = roundBy m (signed s ((Natural.value a : ℚ) / Natural.value b)) ∧
      Natural.value r ≤ Natural.value a ∧ LimbWrites (k + 1) events ∧ events.length ≤ 2 ∧
      LimbResult (fun slot state => if c then math.naturals.try_scale slot state
        d.quotient.limbs.deref 1#u32 1#u32 else ok (.Ok d.quotient,state)) r events := by
    by_cases h : c = true
    · obtain ⟨r,wf,rv,rl,scaled⟩ := scale_checked d.quotient.limbs.deref 1#u32 1#u32
        (by rw [deref_val]; omega)
      rw [deref_val] at rv rl scaled
      have inc : Natural.value r = Natural.value a / Natural.value b + 1 := by
        rw [← hqv]; simpa [Natural.value] using rv
      refine ⟨r,scaleLimbEvents d.quotient.limbs.val.length r.limbs.val.length,
        ⟨wf,by omega⟩,round_quotient m s h0 (.inl ⟨hc.mp h,inc⟩),?_,.work rl (by omega),
        limb_length _ _,by simp only [h,↓reduceIte]; exact scaled⟩
      have hne : Natural.value a % Natural.value b ≠ 0 := by
        intro hz
        have := hc.mp h
        rw [hz] at this
        cases m <;> simp [Away] at this
        omega
      have hdiv := Nat.mod_add_div (Natural.value a) (Natural.value b)
      have := Nat.le_mul_of_pos_left (Natural.value a / Natural.value b) h0
      omega
    · refine ⟨d.quotient,[],⟨hq,by omega⟩,round_quotient m s h0 (.inr ⟨hc.not.mp h,hqv⟩),
        by rw [hqv]; exact Nat.div_le_self _ _,.empty,by decide,?_⟩
      intro M trace slot state prior fresh live
      simp only [h,List.append_nil]
      exact CopyTrace.done _ live
  obtain ⟨r,tail,wf,eq,le,tw',tc',last⟩ := step
  refine ⟨r,work ++ (test ++ tail),wf,eq,le,?_,?_⟩
  · refine ⟨.append (wider_limbs (by omega) divWrites.1) (.append (wider_limbs (by omega) tw)
      (wider_limbs (by omega) tw')),?_⟩
    simp only [List.length_append]
    have := divWrites.2
    omega
  intro M trace slot state prior fresh here
  simp only [math.rationals.try_rounded]
  rw [← List.append_assoc]
  apply (divide fresh here).thenCall
  · intro t call live
    simp only [call,bind_ok,uncurry,core.result.Result.Insts.CoreOpsTry.branch]
    rw [← List.append_assoc]
    apply (decision fresh live).thenCall
    · intro u call live
      simp only [call,bind_ok,uncurry]
      exact last fresh live
    · intro u reason denied
      simp [denied,uncurry,
        core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual,core.convert.FromSame.from]
  · intro t reason denied
    simp [denied,uncurry,core.result.Result.Insts.CoreOpsTry.branch,
      core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual,core.convert.FromSame.from]

theorem rounded_spec (m : math.rationals.Rounding) (s : Bool) {a b : math.naturals.Natural} {k : ℕ}
    (ha : LimbsWithin k a) (hb : Natural.Wf b) (h0 : 0 < Natural.value b) (hk : k ≤ 64000) :
    math.rationals.rounded m s a b ⦃ r => LimbsWithin (k + 1) r ∧
      signed s (Natural.value r) =
        roundBy m (signed s ((Natural.value a : ℚ) / Natural.value b)) ∧
      Natural.value r ≤ Natural.value a ⦄ := by
  obtain ⟨r,events,wf,value,le,_,checked⟩ := rounded_checked m s ha hb h0 hk
  have call := checked.direct
  simp only [math.rationals.rounded,call,bind_ok,uncurry,spec_ok]
  exact ⟨wf,value,le⟩

/-! ### Rounding of numbers below `2^256` -/

theorem goes_away_wide_spec (m : math.rationals.Rounding) (s : Bool) (r b : math.wide.Wide)
    (hr : Wide.value r < Wide.value b) (hb : Wide.value b < 2 ^ 255) :
    math.rationals.goes_away_wide m s r b ⦃ c => c = true ↔
      Away m s (Wide.value r) (Wide.value b) ⦄ := by
  unfold math.rationals.goes_away_wide
  cases m with
  | Down =>
    simp only
    cases s with
    | true =>
      simp only [ite_true]
      step as ⟨z, hz⟩
      simp [Away, ← hz]
    | false => simp [Away]
  | Up =>
    simp only
    cases s with
    | true => simp [Away]
    | false =>
      simp only [Bool.false_eq_true, ite_false]
      step as ⟨z, hz⟩
      simp [Away, ← hz]
  | Nearest =>
    simp only
    step with wide_doubled_spec r 0#u128 (by omega) (by simp) as ⟨w, hw⟩
    have hw' : Wide.value w = 2 * Wide.value r := by rw [hw]; simp
    step as ⟨o, ho⟩
    step as ⟨c, hc⟩
    rw [hw'] at ho
    simp only [Away]
    cases o with
    | Less =>
      simp only [OrderOf] at ho
      simp only [hc.mpr rfl, not_true_eq_false, decide_false, Bool.false_eq_true, false_iff]
      omega
    | Equal =>
      simp only [OrderOf] at ho
      have : c = false := by cases c <;> simp_all
      simp only [this, Bool.false_eq_true, not_false_eq_true, decide_true, true_iff]
      omega
    | Greater =>
      simp only [OrderOf] at ho
      have : c = false := by cases c <;> simp_all
      simp only [this, Bool.false_eq_true, not_false_eq_true, decide_true, true_iff]
      omega

theorem rounded_wide_spec (m : math.rationals.Rounding) (s : Bool) (a b : math.wide.Wide)
    (ha : Wide.value a < 2 ^ 254) (h0 : 0 < Wide.value b) (hb : Wide.value b < 2 ^ 255) :
    math.rationals.rounded_wide m s a b ⦃ q => signed s (Wide.value q : ℚ) =
      roundBy m (signed s ((Wide.value a : ℚ) / Wide.value b)) ⦄ := by
  unfold math.rationals.rounded_wide
  step with wide_divide_spec a b h0 hb as ⟨d, hq, hr⟩
  have hlt : Wide.value d.remainder < Wide.value b := by rw [hr]; exact Nat.mod_lt _ h0
  step with goes_away_wide_spec m s d.remainder b hlt hb as ⟨c, hc⟩
  rw [hr] at hc
  have hql : Wide.value d.quotient ≤ Wide.value a := by rw [hq]; exact Nat.div_le_self _ _
  split_ifs with h
  · step as ⟨one, hone⟩
    have hone' : Wide.value one = 1 := by rw [hone]
    step with wide_add_spec d.quotient one (by omega) as ⟨r, hrv⟩
    rw [hq, hone'] at hrv
    exact round_quotient m s h0 (.inl ⟨hc.mp h, hrv⟩)
  · simp only [spec_ok]
    exact round_quotient m s h0 (.inr ⟨fun hx => h (hc.mpr hx), hq⟩)

/-- A number in the small form rounded to a multiple of a step in the small form, when the result
is small enough for machine numbers below `2^256`. -/
private theorem round_small_checked (m : math.rationals.Rounding) {x y : math.rationals.Small}
    (hx : Small.Wf x) (hy : Small.Wf y) (h0 : 0 < Small.value y) :
    (∀ {M : Type} (slot : plan.premises.TableBuffer M U32) (s : M),
      math.rationals.try_round_small slot s m x y = ok (.Ok none,s)) ∨
    (∃ r events, Rational.Wf r ∧
      Rational.value r = roundBy m (Small.value x / Small.value y) * Small.value y ∧
      WideFractionWrites events ∧
      LimbResult (fun slot state => math.rationals.try_round_small slot state m x y)
        (some r) events) := by
  have hys : Small.sign y = false := by
    by_contra hc
    have hs : Small.sign y = true := by simpa using hc
    have hv := hy.value
    rw [hs, signed_true] at hv
    have : (0 : ℚ) ≤ (Small.num y : ℚ) / Small.den y := by positivity
    linarith
  have hyn : 0 < Small.num y := by
    by_contra hc
    have hz : Small.num y = 0 := by omega
    rw [hy.value, hz] at h0
    simp at h0
  have hyp : 0 ≤ y.numerator.val := by
    unfold Small.sign at hys; simp only [decide_eq_false_iff_not] at hys; omega
  obtain ⟨w,xmul,hw⟩ := spec_imp_exists (cross_spec hx hy)
  obtain ⟨w1,ymul,hw1⟩ := spec_imp_exists (cross_spec hy hx)
  have hwb : Wide.value w < 2 ^ 254 := by rw [hw]; exact lt_254 hx.num_lt hy.den_lt
  have hw1b : Wide.value w1 < 2 ^ 254 := by rw [hw1]; exact lt_254 hy.num_lt hx.den_lt
  have hw1p : 0 < Wide.value w1 := by rw [hw1]; exact Nat.mul_pos hyn hx.den_pos
  obtain ⟨q,quot,hq⟩ := spec_imp_exists
    (rounded_wide_spec m (x.numerator < 0#i128) w w1 hwb hw1p (by omega))
  have hd := hcast_u128 y.denominator (by have := hy.pos; omega)
  obtain ⟨below,den,hbelow⟩ := spec_imp_exists (wide_from_u128_spec (IScalar.hcast .U128 y.denominator))
  have hbv : Wide.value below = Small.den y := by rw [hbelow]; unfold Small.den; omega
  obtain ⟨g,gcd,hg⟩ := spec_imp_exists (wide_gcd_spec q below)
  have hdy := hy.den_pos
  have hg0 : 0 < Wide.value g := by
    rw [hg]; exact Nat.gcd_pos_of_pos_right _ (by rw [hbv]; exact hdy)
  have hgd : Wide.value g ∣ Small.den y := by rw [hg, ← hbv]; exact Nat.gcd_dvd_right _ _
  have hgq : Wide.value g ∣ Wide.value q := by rw [hg]; exact Nat.gcd_dvd_left _ _
  have hgl : Wide.value g < 2 ^ 255 := by
    have := Nat.le_of_dvd hdy hgd
    have := hy.den_lt
    omega
  obtain ⟨d,div,hdq,_⟩ := spec_imp_exists (wide_divide_spec q g hg0 hgl)
  by_cases hh : d.quotient.high = 0#u128
  · have hc : d.quotient.low.val = Wide.value d.quotient := by unfold Wide.value; rw [hh]; simp
    have hn := hcast_u128 y.numerator hyp
    have hnv : (IScalar.hcast .U128 y.numerator).val = Small.num y := by unfold Small.num; omega
    obtain ⟨w2,mul,hw2⟩ := spec_imp_exists (wide_product_spec d.quotient.low (IScalar.hcast .U128 y.numerator))
    obtain ⟨d1,div1,hd1q,_⟩ := spec_imp_exists (wide_divide_spec below g hg0 hgl)
    have hd1p : 0 < Wide.value d1.quotient := by
      rw [hd1q, hbv]; exact Nat.div_pos (Nat.le_of_dvd hdy hgd) hg0
    have hd1l : Wide.value d1.quotient < 2 ^ 255 := by
      rw [hd1q, hbv]
      have := Nat.div_le_self (Small.den y) (Wide.value g)
      have := hy.den_lt
      omega
    obtain ⟨r,events,hr,hrv,writes,call⟩ :=
      ratio_wide_checked (x.numerator < 0#i128) w2 d1.quotient hd1p hd1l
    right
    refine ⟨r,events,hr,?_,writes,?_⟩
    swap
    · apply LimbResult.map call
      · intro M slot u v grant
        simp only [math.rationals.try_round_small,xmul,ymul,quot,lift,bind_ok,den,gcd,div,hh,
          ↓reduceIte,mul,div1,grant,uncurry,core.result.Result.Insts.CoreOpsTry.branch]
      · intro M slot u v reason denied
        simp only [math.rationals.try_round_small,xmul,ymul,quot,lift,bind_ok,den,gcd,div,hh,
          ↓reduceIte,mul,div1,denied,uncurry]
        simp [core.result.Result.Insts.CoreOpsTry.branch,
          core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual,core.convert.FromSame.from]
    have hq' : signed (Small.sign x) (Wide.value q : ℚ) =
        roundBy m (signed (Small.sign x) ((Wide.value w : ℚ) / Wide.value w1)) := by
      unfold Small.sign; rw [← i128_negative]; exact hq
    have hrv' : Rational.value r = signed (Small.sign x)
        ((Wide.value w2 : ℚ) / Wide.value d1.quotient) := by
      unfold Small.sign; rw [← i128_negative]; exact hrv
    have hxy : Small.value x / Small.value y =
        signed (Small.sign x) ((Wide.value w : ℚ) / Wide.value w1) := by
      rw [hx.value, hy.value, hys, signed_div_div, Bool.bne_false, hw, hw1,
        Nat.mul_comm (Small.den x)]
    have hg' : (Wide.value g : ℚ) ≠ 0 := by exact_mod_cast hg0.ne'
    have hdy' : (Small.den y : ℚ) ≠ 0 := by exact_mod_cast hdy.ne'
    have e1 : ((Wide.value q / Wide.value g : ℕ) : ℚ) = (Wide.value q : ℚ) / Wide.value g :=
      Nat.cast_div hgq hg'
    have e2 : ((Small.den y / Wide.value g : ℕ) : ℚ) = (Small.den y : ℚ) / Wide.value g :=
      Nat.cast_div hgd hg'
    rw [hrv', hxy, ← hq', hw2, hd1q, hbv, hc, hdq, hnv, hy.value, hys, signed_false,
      Nat.cast_mul, e1, e2]
    cases Small.sign x <;> simp only [signed_true, signed_false] <;> field_simp
  · left
    intro M slot u
    simp only [math.rationals.try_round_small,xmul,ymul,quot,lift,bind_ok,den,gcd,div,hh,↓reduceIte]

private def roundPartsWrites (events : List Event) : Prop :=
  LimbWrites (3 * magnitudeLimbs + 3) events ∧
  events.length ≤ 4 + 11 + 2 + 1 + 16 + 14 * (32 * (3 * magnitudeLimbs + 1))

private theorem round_parts_checked (m : math.rationals.Rounding) {a s : math.rationals.Parts}
    (ha : Parts.Operand a) (hs : Parts.Operand s) (h0 : 0 < Parts.value s) :
    ExactCall (fun slot state => math.rationals.try_round_parts slot state m a s)
      (roundBy m (Parts.value a / Parts.value s) * Parts.value s) roundPartsWrites := by
  have hsn : 0 < Natural.value s.numerator :=
    Nat.pos_of_ne_zero fun h => h0.ne' (hs.wf.zero_iff.mpr h)
  have hneg : s.negative = false := by
    by_contra hn
    have := hs.wf.neg_of (by simpa using hn)
    linarith
  have := usize_large
  have an := ha.numerator.length
  have ad := ha.denominator.length
  have sn := hs.numerator.length
  have sd := hs.denominator.length
  obtain ⟨n,hn,hnv,nl,num⟩ := multiply_checked a.numerator s.denominator (by omega)
  obtain ⟨d,hd,hdv,dl,den⟩ := multiply_checked a.denominator s.numerator (by omega)
  have hd0 : 0 < Natural.value d := by rw [hdv]; exact Nat.mul_pos ha.wf.pos hsn
  obtain ⟨q,work,hq,hqv,_,width,rounded⟩ := rounded_checked m a.negative (a := n) (k := 2048)
    ⟨hn,by omega⟩ hd hd0 (by decide)
  have ql := hq.length
  obtain ⟨p,hp,hpv,pl,mul⟩ := multiply_checked q s.numerator (by omega)
  obtain ⟨r,events,wf,hrv,writes,reduced⟩ := ratio_checked a.negative (n := p)
    (d := s.denominator) (k := 3073) ⟨hp,by omega⟩ ⟨hs.wf.denominator,by omega⟩ hs.wf.pos (by decide)
  have hsv : Parts.value s = (Natural.value s.numerator : ℚ) / Natural.value s.denominator := by
    rw [Parts.value, hneg, signed_false]
  have hav : Parts.value a / Parts.value s =
      signed a.negative ((Natural.value n : ℚ) / Natural.value d) := by
    rw [hsv, Parts.value, ← signed_div, div_div_div_eq, hnv, hdv]
    push_cast
    rfl
  have eq : Rational.value r = roundBy m (Parts.value a / Parts.value s) * Parts.value s := by
    rw [hrv, hpv, hav, ← hqv, hsv]
    push_cast
    cases a.negative <;> simp only [signed_true, signed_false] <;> ring
  obtain ⟨out,finish,result⟩ := spec_imp_exists (within_exactly wf eq)
  refine ⟨out,productLimbEvents a.numerator.limbs.val.length s.denominator.limbs.val.length n.limbs.val.length ++
    (productLimbEvents a.denominator.limbs.val.length s.numerator.limbs.val.length d.limbs.val.length ++
    (work ++ (productLimbEvents q.limbs.val.length s.numerator.limbs.val.length p.limbs.val.length ++
    (freshEvents s.denominator.limbs.val.length 4 ++ events)))),result,?_,?_⟩
  · change LimbWrites 3075 _ ∧ _ ≤ 4 + 11 + 2 + 1 + 16 + 14 * (32 * 3073)
    refine ⟨.append (.work nl (by omega)) (.append (.work dl (by omega))
      (.append (wider_limbs (by decide) width.1)
        (.append (.work pl (by omega)) (.append (.copy (by omega)) writes.1)))),?_⟩
    simp only [List.length_append]
    exact le_trans (Nat.add_le_add (limb_length _ _) (Nat.add_le_add (limb_length _ _)
      (Nat.add_le_add width.2 (Nat.add_le_add (limb_length _ _)
        (Nat.add_le_add (fresh_length _) writes.2))))) (by decide)
  intro M trace slot state prior fresh live
  simp only [math.rationals.try_round_parts]
  rw [← List.append_assoc]
  apply (num fresh live).thenCall
  case stop =>
    intro t reason denied
    simp [denied,uncurry,core.result.Result.Insts.CoreOpsTry.branch,
      core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual,core.convert.FromSame.from]
  intro t call live
  simp only [call,bind_ok,uncurry,core.result.Result.Insts.CoreOpsTry.branch]
  rw [← List.append_assoc]
  apply (den fresh live).thenCall
  case stop =>
    intro t reason denied
    simp [denied,uncurry,
      core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual,core.convert.FromSame.from]
  intro t call live
  simp only [call,bind_ok,uncurry]
  rw [← List.append_assoc]
  apply (rounded fresh live).thenCall
  case stop =>
    intro t reason denied
    simp [denied,uncurry,
      core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual,core.convert.FromSame.from]
  intro t call live
  simp only [call,bind_ok,uncurry]
  rw [← List.append_assoc]
  apply (mul fresh live).thenCall
  case stop =>
    intro t reason denied
    simp [denied,uncurry,
      core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual,core.convert.FromSame.from]
  intro t call live
  simp only [call,bind_ok,uncurry]
  rw [← List.append_assoc]
  apply (copy_checked s.denominator fresh live).thenCall
  case stop =>
    intro t reason denied
    simp [denied,uncurry,
      core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual,core.convert.FromSame.from]
  intro t call live
  simp only [call,bind_ok,uncurry]
  apply (reduced fresh live).map
  · intro t call
    simp only [call,uncurry,bind_ok,finish]
  · intro t reason denied
    simp [denied,uncurry,
      core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual,core.convert.FromSame.from]

private theorem round_right_checked (m : math.rationals.Rounding) {a : math.rationals.Parts}
    {y : math.rationals.Small} (ha : Parts.Operand a) (hs : Operand (.Small y))
    (h0 : 0 < Rational.value (.Small y)) :
    ExactCall (fun slot state => math.rationals.try_round_to slot state m (.Large a) (.Small y))
      (roundBy m (Parts.value a / Rational.value (.Small y)) * Rational.value (.Small y))
      (fun events => LimbWrites (3 * magnitudeLimbs + 3) events ∧
        events.length ≤ 4 + 4 + 11 + 2 + 1 + 16 + 14 * (32 * (3 * magnitudeLimbs + 1))) := by
  obtain ⟨p,ev,rep,count,first⟩ := small_parts_checked (x := y) hs.wf
  have second := round_parts_checked m ha (rep.operand hs) (by rw [rep.value hs.wf]; exact h0)
  rw [rep.value hs.wf] at second
  apply ExactCall.prepend first count second (by decide) (by decide)
  · intro M slot u v run
    simp [math.rationals.try_round_to,run,uncurry,core.result.Result.Insts.CoreOpsTry.branch]
  · intro M slot u v reason stop
    simp [math.rationals.try_round_to,stop,uncurry,core.result.Result.Insts.CoreOpsTry.branch,
      core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual,core.convert.FromSame.from]

theorem round_to_checked (m : math.rationals.Rounding) {a s : math.rationals.Rational}
    (ha : Operand a) (hs : Operand s) (h0 : 0 < Rational.value s) :
    ExactCall (fun slot state => math.rationals.try_round_to slot state m a s)
      (roundBy m (Rational.value a / Rational.value s) * Rational.value s) StepWrites := by
  cases a with
  | Small x =>
    cases s with
    | Small y =>
      rcases round_small_checked m (x := x) (y := y) ha.wf hs.wf h0 with
        fallback | ⟨r,events,wf,value,bounded,reduced⟩
      · obtain ⟨p,ev,rep,count,first⟩ := small_parts_checked (x := x) ha.wf
        have second := round_right_checked m (rep.operand ha) hs h0
        rw [rep.value ha.wf] at second
        apply ExactCall.prepend first count second (by decide) (by decide)
        · intro M slot u v run
          simp [math.rationals.try_round_to,fallback,run,uncurry,core.result.Result.Insts.CoreOpsTry.branch]
        · intro M slot u v reason stop
          simp [math.rationals.try_round_to,fallback,stop,uncurry,core.result.Result.Insts.CoreOpsTry.branch,
            core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual,core.convert.FromSame.from]
      · obtain ⟨out,finish,result⟩ := spec_imp_exists (within_exactly wf value)
        refine ⟨out,events,result,⟨wider_limbs (by decide) bounded.1,le_trans bounded.2 (by decide)⟩,?_⟩
        apply LimbResult.map reduced
        · intro M slot u v call
          simp [math.rationals.try_round_to,call,uncurry,core.result.Result.Insts.CoreOpsTry.branch,finish]
        · intro M slot u v reason stop
          simp [math.rationals.try_round_to,stop,uncurry,core.result.Result.Insts.CoreOpsTry.branch,
            core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual,core.convert.FromSame.from]
    | Large y =>
      obtain ⟨p,left,rep,count,first⟩ := small_parts_checked (x := x) ha.wf
      have second := round_parts_checked m (s := y) (rep.operand ha) ⟨hs.wf.1,hs.fits⟩ h0
      rw [rep.value ha.wf] at second
      apply ExactCall.prepend first count second (by decide) (by decide)
      · intro M slot u v run
        simp [math.rationals.try_round_to,run,uncurry,core.result.Result.Insts.CoreOpsTry.branch]
      · intro M slot u v reason stop
        simp [math.rationals.try_round_to,stop,uncurry,core.result.Result.Insts.CoreOpsTry.branch,
          core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual,core.convert.FromSame.from]
  | Large x =>
    have left : Parts.Operand x := ⟨ha.wf.1,ha.fits⟩
    cases s with
    | Small y =>
      obtain ⟨out,ev,result,writes,checked⟩ := round_right_checked m left hs h0
      exact ⟨out,ev,result,⟨writes.1,le_trans writes.2 (by decide)⟩,checked⟩
    | Large y =>
      obtain ⟨out,ev,result,writes,checked⟩ :=
        round_parts_checked m (s := y) left ⟨hs.wf.1,hs.fits⟩ h0
      exact ⟨out,ev,result,⟨writes.1,le_trans writes.2 (by decide)⟩,checked⟩

theorem round_to_spec (m : math.rationals.Rounding) {a s : math.rationals.Rational} (ha : Operand a)
    (hs : Operand s) (h0 : 0 < Rational.value s) :
    math.rationals.round_to m a s ⦃ e => Exactly
      (roundBy m (Rational.value a / Rational.value s) * Rational.value s) e ⦄ := by
  obtain ⟨out,events,value,_,checked⟩ := round_to_checked m ha hs h0
  have call := checked.direct
  simp only [math.rationals.round_to,call,bind_ok,uncurry,math.rationals.direct_exact,spec_ok]
  exact value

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

end Lemma.Proofs
