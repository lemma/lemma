module
public import Proofs.Math.RationalsForms

/-! Rational numbers (`engine/src/core/math/rationals.rs`): the functions that make a number in its one
representation (`small_of`, `lowest`, `lowest_wide`, `ratio`, `try_ratio_wide`, `whole`, `zero`, `one`,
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

theorem wide_low {a : math.wide.Wide} (h : Wide.value a < 2 ^ 128) : a.low.val = Wide.value a := by
  unfold Wide.value at *
  have : a.high.val = 0 := by
    by_contra hc
    have : 2 ^ 128 ≤ a.high.val * 2 ^ 128 := Nat.le_mul_of_pos_left _ (by omega)
    omega
  rw [this]
  simp

open Lemma.Link Lemma.Ir.Execution

def FractionCall (run : ArithmeticRun math.rationals.Rational)
    (value : ℚ) (writes : List Event → Prop) : Prop :=
  ∃ r events, Rational.Wf r ∧ Rational.value r = value ∧ writes events ∧ LimbResult run r events

theorem lowest_wide_checked (s : Bool) (n d : math.wide.Wide) (h0 : 0 < Wide.value d)
    (hc : Nat.Coprime (Wide.value n) (Wide.value d)) :
    FractionCall (fun slot state => math.rationals.try_lowest_wide slot state s n d)
      (signed s ((Wide.value n : ℚ) / Wide.value d)) WideFractionWrites := by
  obtain ⟨b,first,hb⟩ := spec_imp_exists (wide_below_top_spec n)
  obtain ⟨c,second,hd⟩ := spec_imp_exists (wide_below_top_spec d)
  by_cases small : b = true ∧ c = true
  · have hl := hb.mp small.1
    have hl1 := hd.mp small.2
    have e1 := wide_low (a := n) (by omega)
    have e2 := wide_low (a := d) (by omega)
    rw [← e1] at hc hl
    rw [← e2] at hc h0 hl1
    obtain ⟨r,create,wf,value⟩ := spec_imp_exists (small_of_spec s n.low d.low hl hl1 h0 hc)
    refine ⟨r,[],wf,by rw [← e1,← e2]; exact value,⟨.empty,by simp⟩,?_⟩
    intro M trace slot state prior fresh here
    simp only [math.rationals.try_lowest_wide,first,second,small.1,small.2,bind_ok,
      ↓reduceIte,create,List.append_nil]
    exact CopyTrace.done _ here
  have large : ¬ (Wide.value n < smallBound ∧ Wide.value d < smallBound) :=
    fun h => small ⟨hb.mpr h.1,hd.mpr h.2⟩
  obtain ⟨x,hx,xv,xl,left⟩ := from_halves_checked n.low n.high
  obtain ⟨y,hy,yv,yl,right⟩ := from_halves_checked d.low d.high
  change Natural.value x = Wide.value n at xv
  change Natural.value y = Wide.value d at yv
  rw [← xv,← yv] at hc large
  rw [← yv] at h0
  refine ⟨.Large ⟨s,x,y⟩,limbEvents 8 x.limbs.val.length ++ limbEvents 8 y.limbs.val.length,
    large_wf s hx hy h0 hc large,by rw [← xv,← yv]; rfl,
    ⟨.append (.work xl le_rfl) (.work yl le_rfl),?_⟩,?_⟩
  · rw [List.length_append]
    exact Nat.add_le_add (limb_length _ _) (limb_length _ _)
  intro M trace slot state prior fresh here
  rw [← List.append_assoc]
  simp only [math.rationals.try_lowest_wide,first,second,bind_ok]
  split <;> try split
  · exact (small ⟨by assumption,by assumption⟩).elim
  all_goals
    apply (left fresh here).thenCall
    · intro t call live
      simp only [call,bind_ok,uncurry,core.result.Result.Insts.CoreOpsTry.branch]
      apply (right fresh live).map
      · intro u done
        simp only [done,bind_ok,uncurry]
      · intro u reason denied
        simp [denied,uncurry,core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual,
          core.convert.FromSame.from]
    · intro t reason denied
      simp [denied,uncurry,core.result.Result.Insts.CoreOpsTry.branch,
        core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual,core.convert.FromSame.from]

theorem lowest_wide_spec (s : Bool) (n d : math.wide.Wide) (h0 : 0 < Wide.value d)
    (hc : Nat.Coprime (Wide.value n) (Wide.value d)) :
    math.rationals.lowest_wide s n d ⦃ r => Rational.Wf r ∧
      Rational.value r = signed s ((Wide.value n : ℚ) / Wide.value d) ⦄ := by
  obtain ⟨r,events,wf,value,_,checked⟩ := lowest_wide_checked s n d h0 hc
  have call := checked.direct
  simp only [math.rationals.lowest_wide,call,bind_ok,uncurry,math.rationals.direct_ratio,spec_ok]
  exact ⟨wf,value⟩

theorem ratio_checked (s : Bool) {n d : math.naturals.Natural} {k : ℕ} (hn : LimbsWithin k n)
    (hd : LimbsWithin k d) (h0 : 0 < Natural.value d) (hk : k ≤ 65000) :
    FractionCall (fun slot state => math.rationals.try_ratio slot state s n d)
      (signed s ((Natural.value n : ℚ) / Natural.value d)) (FractionWrites k) := by
  have := usize_large
  have h1 := hn.length
  have h2 := hd.length
  obtain ⟨g,events,hg,hgv,space,common⟩ := gcd_checked hn.wf hd.wf (by omega) (by omega)
  have size : Nat.size (Natural.value d) ≤ 32 * k := by
    rw [Nat.size_le,pow_mul]
    exact hd.lt
  have writes : LimbWrites (k + 2) events := wider_limbs (by omega) space.1
  have count := space.2
  obtain ⟨b,one,hb⟩ := spec_imp_exists (is_one_spec hg)
  by_cases coprime : b = true
  · obtain ⟨r,create,wf,value⟩ := spec_imp_exists
      (lowest_spec s hn.wf hd.wf h0 (by rw [Nat.Coprime, ← hgv]; exact hb.mp coprime))
    refine ⟨r,events,wf,value,⟨writes,by omega⟩,?_⟩
    intro M trace slot state prior fresh here
    simp only [math.rationals.try_ratio]
    apply (common fresh here).map
    · intro t call
      simp only [call,bind_ok,uncurry,core.result.Result.Insts.CoreOpsTry.branch,
        one,coprime,↓reduceIte,create]
    · intro t reason denied
      simp [denied,uncurry,core.result.Result.Insts.CoreOpsTry.branch,
        core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual,core.convert.FromSame.from]
  have hg0 : 0 < Natural.value g := by rw [hgv]; exact Nat.gcd_pos_of_pos_right _ h0
  obtain ⟨q,left,hq,_,hqv,_,ln,num⟩ := divide_checked hn.wf hg hg0 (by omega)
  obtain ⟨q',right,hq',_,hqv',_,ld,den⟩ := divide_checked hd.wf hg hg0 (by omega)
  have hdn : Natural.value g ∣ Natural.value n := by rw [hgv]; exact Nat.gcd_dvd_left _ _
  have hdd : Natural.value g ∣ Natural.value d := by rw [hgv]; exact Nat.gcd_dvd_right _ _
  have hp : 0 < Natural.value q'.quotient := by
    rw [hqv']; exact Nat.div_pos (Nat.le_of_dvd h0 hdd) hg0
  have hc : Nat.Coprime (Natural.value q.quotient) (Natural.value q'.quotient) := by
    rw [hqv,hqv',hgv]
    exact Nat.coprime_div_gcd_div_gcd (by rw [← hgv]; exact hg0)
  obtain ⟨r,create,wf,value⟩ := spec_imp_exists (lowest_spec s hq hq' hp hc)
  have hgq : (Natural.value g : ℚ) ≠ 0 := by exact_mod_cast hg0.ne'
  have he : (Natural.value q.quotient : ℚ) / Natural.value q'.quotient =
      (Natural.value n : ℚ) / Natural.value d := by
    rw [hqv,hqv',Nat.cast_div hdn hgq,Nat.cast_div hdd hgq,div_div_div_cancel_right₀ hgq]
  rw [he] at value
  refine ⟨r,events ++ (left ++ right),wf,value,⟨.append writes (.append
    (wider_limbs (by omega) ln.1) (wider_limbs (by omega) ld.1)),?_⟩,?_⟩
  · have := ln.2
    have := ld.2
    simp only [List.length_append]
    omega
  intro M trace slot state prior fresh here
  simp only [math.rationals.try_ratio]
  rw [← List.append_assoc]
  apply (common fresh here).thenCall
  · intro t call live
    simp only [call,bind_ok,uncurry,core.result.Result.Insts.CoreOpsTry.branch,
      one,coprime,Bool.false_eq_true,↓reduceIte]
    rw [← List.append_assoc]
    apply (num fresh live).thenCall
    · intro u call live
      simp only [call,bind_ok,uncurry]
      apply (den fresh live).map
      · intro t call
        simp only [call,bind_ok,uncurry,create]
      · intro t reason denied
        simp [denied,uncurry,core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual,
          core.convert.FromSame.from]
    · intro u reason denied
      simp [denied,uncurry,core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual,
        core.convert.FromSame.from]
  · intro t reason denied
    simp [denied,uncurry,core.result.Result.Insts.CoreOpsTry.branch,
      core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual,core.convert.FromSame.from]

theorem ratio_spec (s : Bool) {n d : math.naturals.Natural} {k : ℕ} (hn : LimbsWithin k n) (hd : LimbsWithin k d)
    (h0 : 0 < Natural.value d) (hk : k ≤ 65000) :
    math.rationals.ratio s n d ⦃ r => Rational.Wf r ∧
      Rational.value r = signed s ((Natural.value n : ℚ) / Natural.value d) ⦄ := by
  obtain ⟨r,events,wf,value,_,checked⟩ := ratio_checked s hn hd h0 hk
  have call := checked.direct
  simp only [math.rationals.ratio,call,bind_ok,uncurry,math.rationals.direct_ratio,spec_ok]
  exact ⟨wf,value⟩

theorem ratio_wide_checked (s : Bool) (n d : math.wide.Wide) (h0 : 0 < Wide.value d)
    (hd : Wide.value d < 2 ^ 255) :
    FractionCall (fun slot state => math.rationals.try_ratio_wide slot state s n d)
      (signed s ((Wide.value n : ℚ) / Wide.value d)) WideFractionWrites := by
  obtain ⟨one,test,hone⟩ := spec_imp_exists (wide_is_one_spec d)
  by_cases h : one = true
  · have hc : Nat.Coprime (Wide.value n) (Wide.value d) := by
      rw [hone.mp h]
      exact Nat.coprime_one_right _
    simpa only [math.rationals.try_ratio_wide,test,bind_ok,h,↓reduceIte] using
      lowest_wide_checked s n d h0 hc
  obtain ⟨g,common,hgv⟩ := spec_imp_exists (wide_gcd_spec n d)
  obtain ⟨b,check,hb⟩ := spec_imp_exists (wide_is_one_spec g)
  by_cases single : b = true
  · have hc : Nat.Coprime (Wide.value n) (Wide.value d) := by
      rw [Nat.Coprime,← hgv]
      exact hb.mp single
    simpa only [math.rationals.try_ratio_wide,test,bind_ok,h,Bool.false_eq_true,↓reduceIte,
      common,check,single] using lowest_wide_checked s n d h0 hc
  have hg0 : 0 < Wide.value g := by rw [hgv]; exact Nat.gcd_pos_of_pos_right _ h0
  have hdd : Wide.value g ∣ Wide.value d := by rw [hgv]; exact Nat.gcd_dvd_right _ _
  have hdn : Wide.value g ∣ Wide.value n := by rw [hgv]; exact Nat.gcd_dvd_left _ _
  have hg255 : Wide.value g < 2 ^ 255 := lt_of_le_of_lt (Nat.le_of_dvd h0 hdd) hd
  obtain ⟨q,left,hqv,_⟩ := spec_imp_exists (wide_divide_spec n g hg0 hg255)
  obtain ⟨q',right,hqv',_⟩ := spec_imp_exists (wide_divide_spec d g hg0 hg255)
  have hp : 0 < Wide.value q'.quotient := by
    rw [hqv']; exact Nat.div_pos (Nat.le_of_dvd h0 hdd) hg0
  have hc : Nat.Coprime (Wide.value q.quotient) (Wide.value q'.quotient) := by
    rw [hqv,hqv',hgv]
    exact Nat.coprime_div_gcd_div_gcd (by rw [← hgv]; exact hg0)
  have hgq : (Wide.value g : ℚ) ≠ 0 := by exact_mod_cast hg0.ne'
  have he : (Wide.value q.quotient : ℚ) / Wide.value q'.quotient =
      (Wide.value n : ℚ) / Wide.value d := by
    rw [hqv,hqv',Nat.cast_div hdn hgq,Nat.cast_div hdd hgq,div_div_div_cancel_right₀ hgq]
  simpa only [math.rationals.try_ratio_wide,test,bind_ok,h,Bool.false_eq_true,↓reduceIte,
    common,check,single,left,right,he] using lowest_wide_checked s q.quotient q'.quotient hp hc

theorem whole_checked (s : Bool) {n : math.naturals.Natural} (hn : Natural.Wf n) :
    ∃ r, Rational.Wf r ∧ Rational.value r = signed s (Natural.value n : ℚ) ∧
      LimbResult (fun slot state => math.rationals.try_whole slot state s n) r
        (digitEvents 1) := by
  obtain ⟨o,ho,hov,one⟩ := small_checked 1#u32
  change Natural.value o = 1 at hov
  obtain ⟨r,init,wf,value⟩ := spec_imp_exists
    (lowest_spec s hn ho (by omega) (by rw [hov]; exact Nat.coprime_one_right _))
  refine ⟨r,wf,by simpa [hov] using value,?_⟩
  apply LimbResult.map (run := fun slot state => math.naturals.try_small slot state 1#u32) one
  · intro M slot a b granted
    simp [math.rationals.try_whole,granted,init,uncurry,core.result.Result.Insts.CoreOpsTry.branch]
  · intro M slot a b reason refused
    simp [math.rationals.try_whole,refused,uncurry,core.result.Result.Insts.CoreOpsTry.branch,
      core.convert.FromSame.from,core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual]

@[step]
theorem whole_spec (s : Bool) {n : math.naturals.Natural} (hn : Natural.Wf n) :
    math.rationals.whole s n ⦃ r => Rational.Wf r ∧
      Rational.value r = signed s (Natural.value n : ℚ) ⦄ := by
  obtain ⟨r,wf,value,checked⟩ := whole_checked s hn
  have call := checked.direct
  simp only [math.rationals.whole,call,bind_ok,uncurry,math.rationals.direct_ratio,spec_ok]
  exact ⟨wf,value⟩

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

theorem small_parts_checked {x : math.rationals.Small} (hw : Small.Wf x) :
    ∃ p, ∃ events : List Event, PartsOf (.Small x) p ∧ events.length ≤ 4 ∧
      ArithmeticCall (fun slot s => math.rationals.try_small_parts slot s x) p events := by
  obtain ⟨i,mag,hi⟩ := spec_imp_exists (magnitude_of_spec x.numerator hw.numerator)
  obtain ⟨n,hn,hnv,ln,a⟩ := from_u128_checked i
  have hd0 := hw.pos
  have hd := hcast_u128 x.denominator (by omega)
  obtain ⟨n1,hn1,hn1v,ld,b⟩ := from_u128_checked (IScalar.hcast .U128 x.denominator)
  have hn1v' : Natural.value n1 = x.denominator.val.natAbs := by rw [hn1v]; omega
  have hp : 0 < Natural.value n1 := by omega
  let p : math.rationals.Parts := ⟨decide (x.numerator < 0#i128), n, n1⟩
  have rep : PartsOf (.Small x) p := by
    refine ⟨⟨hn, hn1, hp, by rw [show p.numerator = n from rfl, show p.denominator = n1 from rfl, hnv, hi, hn1v']; exact hw.coprime, ?_⟩, ?_, ?_, hn1v'⟩
    · intro hs; simp only [p,decide_eq_true_eq] at hs; simp only [p,hnv,hi]; scalar_tac
    · simp only [p,Rational.negativeOf]; scalar_tac
    · simp only [p,hnv,hi]; rfl
  refine ⟨p,limbEvents 4 n.limbs.val.length ++ limbEvents 4 n1.limbs.val.length,rep,?_,
    ⟨.append (.work ln (by decide)) (.work ld (by decide)),?_⟩⟩
  · rw [List.length_append]; exact Nat.add_le_add (limb_length _ _) (limb_length _ _)
  intro M trace slot state prior fresh live
  rw [← List.append_assoc]
  apply (a fresh live).thenCall
  · intro t call here
    simp only [math.rationals.try_small_parts,mag,bind_ok,call,uncurry,lift,
      core.result.Result.Insts.CoreOpsTry.branch]
    apply (b fresh here).map
    · intro u success
      simp only [success,bind_ok,uncurry,p]
    · intro u reason failure
      simp [failure,uncurry,
        core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual,core.convert.FromSame.from]
  · intro t reason failure
    simp [math.rationals.try_small_parts,mag,failure,uncurry,core.result.Result.Insts.CoreOpsTry.branch,
      core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual,core.convert.FromSame.from]

/-- Only the two large magnitudes require storage. Changing the sign
does not change the sequence of requests. -/
def rationalWrites : math.rationals.Rational → List Event
  | .Small _ => []
  | .Large x => magnitudeCopy x.numerator.limbs.val.length x.denominator.limbs.val.length

theorem large_parts_checked (a : math.rationals.Parts) (negative : Bool) :
    LimbResult (fun slot state => math.rationals.try_large_parts slot state a negative)
      { a with negative := negative } (rationalWrites (.Large a)) := by
  intro M trace slot state prior fresh live
  simp only [math.rationals.try_large_parts,rationalWrites,magnitudeCopy]
  rw [← List.append_assoc]
  apply (copy_checked a.numerator fresh live).thenCall
  · intro t call here
    simp only [call,uncurry,bind_ok,core.result.Result.Insts.CoreOpsTry.branch]
    apply (copy_checked a.denominator fresh here).map
    · intro u call
      simp only [call,uncurry,bind_ok]
    · intro u reason denied
      simp [denied,uncurry,
        core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual,core.convert.FromSame.from]
  · intro t reason denied
    simp [denied,uncurry,core.result.Result.Insts.CoreOpsTry.branch,
      core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual,core.convert.FromSame.from]

theorem rational_copy_checked (a : math.rationals.Rational) :
    LimbResult (fun slot state => math.rationals.try_copy slot state a) a (rationalWrites a) := by
  cases a with
  | Small x =>
    intro M trace slot state prior fresh live
    simp only [math.rationals.try_copy,rationalWrites,List.append_nil]
    exact CopyTrace.done _ live
  | Large x =>
    apply LimbResult.map (large_parts_checked x x.negative)
    · intro M slot u v call
      simp [math.rationals.try_copy,call,uncurry,core.result.Result.Insts.CoreOpsTry.branch]
    · intro M slot u v reason denied
      simp [math.rationals.try_copy,denied,uncurry,core.result.Result.Insts.CoreOpsTry.branch,
        core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual,core.convert.FromSame.from]

theorem rational_writes {a : math.rationals.Rational} (ha : Operand a) :
    LimbWrites magnitudeLimbs (rationalWrites a) ∧ (rationalWrites a).length ≤ 2 := by
  cases a with
  | Small x => exact ⟨.empty,by simp [rationalWrites]⟩
  | Large x =>
    have h : Parts.Operand x := ⟨ha.wf.1,ha.fits⟩
    refine ⟨.append (.copy h.numerator.length) (.copy h.denominator.length),?_⟩
    rw [rationalWrites,magnitudeCopy,List.length_append]
    exact Nat.add_le_add (fresh_length _) (fresh_length _)

theorem parts_checked {a : math.rationals.Rational} (ha : Rational.Wf a) :
    ∃ p events, PartsOf a p ∧ (events : List Event).length ≤ 4 ∧
      LimbResult (fun slot state => math.rationals.try_parts slot state a) p events ∧
      (Operand a → ComparisonWrites events) := by
  cases a with
  | Small x =>
    obtain ⟨p,ev,rep,le,run⟩ := small_parts_checked (x := x) ha
    refine ⟨p,ev,rep,le,?_,?_⟩
    · simp only [math.rationals.try_parts]
      exact run.call
    · intro
      exact run.writes
  | Large x =>
    refine ⟨x,rationalWrites (.Large x),⟨ha.1,rfl,rfl,rfl⟩,?_,?_,fun h => wider_limbs (by omega) (rational_writes h).1⟩
    · rw [rationalWrites,magnitudeCopy,List.length_append]
      exact le_trans (Nat.add_le_add (fresh_length _) (fresh_length _)) (by decide)
    · simp only [math.rationals.try_parts]
      exact large_parts_checked x x.negative

@[step]
theorem parts_spec {a : math.rationals.Rational} (ha : Rational.Wf a) :
    math.rationals.parts a ⦃ p => PartsOf a p ⦄ := by
  obtain ⟨p,_,rep,_,run,_⟩ := parts_checked ha
  have call := run.direct
  simp only [math.rationals.parts,call,bind_ok,uncurry,spec_ok]
  exact rep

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

theorem absolute_checked {a : math.rationals.Rational} (ha : Rational.Wf a) :
    ∃ r, Rational.Wf r ∧ Rational.value r = |Rational.value a| ∧
      LimbResult (fun slot state => math.rationals.try_absolute slot state a) r (rationalWrites a) := by
  cases a with
  | Small x =>
    have hw : Small.Wf x := ha
    obtain ⟨i,mag,hi⟩ := spec_imp_exists (magnitude_of_spec x.numerator hw.numerator)
    have hb : i.val < smallBound := by rw [hi]; exact hw.numerator
    have hc := hcast_i128 i hb
    refine ⟨.Small { x with numerator := UScalar.hcast .I128 i },
      ⟨hw.pos,by rw [hc,hi,Int.natAbs_natCast]; exact hw.numerator,hw.denominator,?_⟩,?_,?_⟩
    · simp only [hc, hi, Int.natAbs_natCast]; exact hw.coprime
    · simp only [Rational.value, Small.value, hc, hi]
      have h0 : (0 : ℚ) < x.denominator.val := by exact_mod_cast hw.pos
      rw [abs_div, abs_of_pos h0, Nat.cast_natAbs]
      push_cast
      rfl
    intro M trace slot state prior fresh live
    simp only [math.rationals.try_absolute,mag,lift,bind_ok,rationalWrites,List.append_nil]
    exact CopyTrace.done _ live
  | Large x =>
    refine ⟨.Large {x with negative := false},
      ⟨⟨ha.1.numerator, ha.1.denominator, ha.1.pos, ha.1.coprime, by simp⟩, ha.2⟩, ?_, ?_⟩
    · simp only [Rational.value, Parts.value, signed_false]
      have h : (0 : ℚ) ≤ (Natural.value x.numerator : ℚ) / Natural.value x.denominator := by
        positivity
      cases x.negative
      · rw [signed_false, abs_of_nonneg h]
      · rw [signed_true, abs_neg, abs_of_nonneg h]
    apply LimbResult.map (large_parts_checked x false)
    · intro M slot u v call
      simp [math.rationals.try_absolute,call,uncurry,core.result.Result.Insts.CoreOpsTry.branch]
    · intro M slot u v reason denied
      simp [math.rationals.try_absolute,denied,uncurry,core.result.Result.Insts.CoreOpsTry.branch,
        core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual,core.convert.FromSame.from]

@[step]
theorem absolute_spec {a : math.rationals.Rational} (ha : Rational.Wf a) :
    math.rationals.absolute a ⦃ r => Rational.Wf r ∧ Rational.value r = |Rational.value a| ⦄ := by
  obtain ⟨r,wf,value,checked⟩ := absolute_checked ha
  have call := checked.direct
  simp only [math.rationals.absolute,call,bind_ok,uncurry,math.rationals.direct_ratio,spec_ok]
  exact ⟨wf,value⟩

/-- The other sign, and the distance to zero, are within the limit when the number is. -/
theorem fits_neg {q : ℚ} : InLimit (-q) ↔ InLimit q := by simp [InLimit]

theorem fits_abs {q : ℚ} : InLimit |q| ↔ InLimit q := by
  rcases abs_choice q with h | h <;> rw [h]
  exact fits_neg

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
