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

open Lemma.Link Lemma.Ir.Execution

theorem compare_magnitudes_checked {a b : math.rationals.Parts} (ha : Parts.Operand a)
    (hb : Parts.Operand b) :
    ∃ o events, ArithmeticCall (fun slot s => math.rationals.try_compare_magnitudes slot s a b)
      o events ∧ OrderOf
      ((Natural.value a.numerator : ℚ) / Natural.value a.denominator)
      ((Natural.value b.numerator : ℚ) / Natural.value b.denominator) o := by
  have large := usize_large
  have xlen : a.numerator.limbs.val.length + b.denominator.limbs.val.length ≤ 2048 :=
    Nat.add_le_add ha.numerator.length hb.denominator.length
  have ylen : b.numerator.limbs.val.length + a.denominator.limbs.val.length ≤ 2048 :=
    Nat.add_le_add hb.numerator.length ha.denominator.length
  obtain ⟨n,hn,hnv,ln,x⟩ := multiply_checked a.numerator b.denominator (by omega)
  obtain ⟨m,hm,hmv,lm,y⟩ := multiply_checked b.numerator a.denominator (by omega)
  obtain ⟨o,cmp,ho⟩ := spec_imp_exists (compare_natural_spec hn hm)
  refine ⟨o,_,⟨.append (.work ln xlen) (.work lm ylen),?_⟩,?_⟩
  · intro M trace slot state prior fresh live
    rw [← List.append_assoc]
    apply (x fresh live).thenCall
    · intro t call here
      simp only [math.rationals.try_compare_magnitudes,call,uncurry,bind_ok,
        core.result.Result.Insts.CoreOpsTry.branch]
      apply (y fresh here).map
      · intro u success
        simp only [success,bind_ok,uncurry,cmp]
      · intro u reason failure
        simp [failure,uncurry,
          core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual,core.convert.FromSame.from]
    · intro t reason failure
      simp [math.rationals.try_compare_magnitudes,failure,uncurry,core.result.Result.Insts.CoreOpsTry.branch,
        core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual,core.convert.FromSame.from]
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

theorem compare_parts_checked {a b : math.rationals.Parts} (ha : Parts.Operand a)
    (hb : Parts.Operand b) :
    ∃ o events, ArithmeticCall (fun slot s => math.rationals.try_compare_parts slot s a b) o events ∧
      OrderOf (Parts.value a) (Parts.value b) o := by
  cases h1 : a.negative <;> cases h2 : b.negative
  · obtain ⟨o,events,checked,order⟩ := compare_magnitudes_checked ha hb
    refine ⟨o,events,?_,?_⟩
    · simpa only [math.rationals.try_compare_parts,h1,h2,Bool.false_eq_true,ite_false] using checked
    · simpa only [Parts.value,h1,h2,signed_false] using order
  · exact ⟨.Greater,[],.pure (by intros; simp [math.rationals.try_compare_parts,h1,h2]),
      (hb.wf.neg_of h2).trans_le (Parts.nonneg h1)⟩
  · exact ⟨.Less,[],.pure (by intros; simp [math.rationals.try_compare_parts,h1,h2]),
      (ha.wf.neg_of h1).trans_le (Parts.nonneg h2)⟩
  · obtain ⟨o,events,checked,order⟩ := compare_magnitudes_checked hb ha
    refine ⟨o,events,?_,?_⟩
    · simpa only [math.rationals.try_compare_parts,h1,h2,ite_true] using checked
    rw [Parts.value, Parts.value, h1, h2, signed_true, signed_true]
    cases o with
    | Less => exact neg_lt_neg order
    | Equal => exact congrArg Neg.neg order.symm
    | Greater => exact neg_lt_neg order

theorem compare_checked {a b : math.rationals.Rational} (ha : Operand a) (hb : Operand b) :
    ∃ o events, ArithmeticCall (fun slot s => math.rationals.try_compare slot s a b) o events ∧
      OrderOf (Rational.value a) (Rational.value b) o := by
  cases a with
  | Small x =>
    cases b with
    | Small y =>
      obtain ⟨o,call,order⟩ := spec_imp_exists (compare_small_spec (x := x) (y := y) ha.wf hb.wf)
      exact ⟨o,[],.pure (by intros; simp [math.rationals.try_compare,call]),order⟩
    | Large y =>
      obtain ⟨p,_,rep,_,first⟩ := small_parts_checked (x := x) ha.wf
      obtain ⟨o,_,second,order⟩ := compare_parts_checked (b := y) (rep.operand ha) ⟨hb.wf.1,hb.fits⟩
      rw [rep.value ha.wf] at order
      refine ⟨o,_,first.next second ?_ ?_,order⟩
      · intro M slot s t run
        simp only [math.rationals.try_compare,run,uncurry,bind_ok,core.result.Result.Insts.CoreOpsTry.branch]
      · intro M slot s t reason stop
        simp [math.rationals.try_compare,stop,uncurry,core.result.Result.Insts.CoreOpsTry.branch,
          core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual,core.convert.FromSame.from]
  | Large x =>
    have left : Parts.Operand x := ⟨ha.wf.1,ha.fits⟩
    cases b with
    | Small y =>
      obtain ⟨p,_,rep,_,first⟩ := small_parts_checked (x := y) hb.wf
      obtain ⟨o,_,second,order⟩ := compare_parts_checked left (rep.operand hb)
      rw [rep.value hb.wf] at order
      refine ⟨o,_,first.next second ?_ ?_,order⟩
      · intro M slot s t run
        simp only [math.rationals.try_compare,run,uncurry,bind_ok,core.result.Result.Insts.CoreOpsTry.branch]
      · intro M slot s t reason stop
        simp [math.rationals.try_compare,stop,uncurry,core.result.Result.Insts.CoreOpsTry.branch,
          core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual,core.convert.FromSame.from]
    | Large y =>
      obtain ⟨o,ev,call,order⟩ := compare_parts_checked (b := y) left ⟨hb.wf.1,hb.fits⟩
      exact ⟨o,ev,call,order⟩

/-- `compare` agrees with the order of the rational numbers. -/
@[step]
theorem compare_spec {a b : math.rationals.Rational} (ha : Operand a) (hb : Operand b) :
    math.rationals.compare a b ⦃ r => OrderOf (Rational.value a) (Rational.value b) r ⦄ := by
  obtain ⟨o,_,checked,order⟩ := compare_checked ha hb
  have call := checked.direct
  simp only [math.rationals.compare,call,bind_ok,uncurry,spec_ok]
  exact order

/-! ### Sum and difference -/

def ExactCall (run : ArithmeticRun math.rationals.Exact) (q : ℚ) (writes : List Event → Prop) : Prop :=
  ∃ result events, Exactly q result ∧ writes events ∧ LimbResult run result events


private def signedWrites (k : ℕ) (events : List Event) : Prop :=
  LimbWrites (k + 3) events ∧ events.length ≤ 2 + 16 + 14 * (32 * (k + 1))

private theorem sum_checked (s t : Bool) {a b d : math.naturals.Natural} {k : ℕ} (ha : LimbsWithin k a)
    (hb : LimbsWithin k b) (hd : LimbsWithin k d) (h0 : 0 < Natural.value d) (hk : k ≤ 64000) :
    FractionCall (fun slot state => math.rationals.try_sum slot state s a t b d)
      ((signed s (Natural.value a) + signed t (Natural.value b)) / Natural.value d) (signedWrites k) := by
  have := usize_large
  have al := ha.length
  have bl := hb.length
  have hdk : LimbsWithin (k + 1) d := ⟨hd.wf, by have := hd.length; omega⟩
  by_cases same : s = t
  · subst t
    obtain ⟨n,hn,hnv,nl,first⟩ := add_checked a b (by omega) (by omega)
    obtain ⟨r,events,wf,value,bounded,reduced⟩ :=
      ratio_checked s (n := n) ⟨hn,by omega⟩ hdk h0 (by omega)
    refine ⟨r,addLimbEvents a.limbs.val.length b.limbs.val.length n.limbs.val.length ++ events,wf,?_,?_,?_⟩
    · rw [value,hnv]
      cases s
      · simp
      · simp only [signed_true]; push_cast; ring
    · refine ⟨.append (.work nl (by omega)) bounded.1,?_⟩
      rw [List.length_append]
      exact le_trans (Nat.add_le_add (limb_length _ _) bounded.2) (by omega)
    apply LimbResult.next first reduced
    · intro M slot u v run
      simp [math.rationals.try_sum,run,uncurry,core.result.Result.Insts.CoreOpsTry.branch]
    · intro M slot u v reason stop
      simp [math.rationals.try_sum,stop,uncurry,core.result.Result.Insts.CoreOpsTry.branch,
        core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual,core.convert.FromSame.from]
  have hts : t = !s := by cases s <;> cases t <;> simp at same ⊢
  subst t
  obtain ⟨o,cmp,ho⟩ := spec_imp_exists (compare_natural_spec ha.wf hb.wf)
  cases o with
  | Equal =>
    obtain ⟨r,zero,wf,v⟩ := spec_imp_exists zero_rational_spec
    refine ⟨r,[],wf.wf,?_,⟨.empty,by simp⟩,?_⟩
    · simp only [OrderOf] at ho
      rw [v,ho]
      cases s <;> simp
    intro M trace slot state prior fresh live
    simp [math.rationals.try_sum,cmp,zero]
    exact CopyTrace.done _ live
  | Less =>
    simp only [OrderOf] at ho
    obtain ⟨n,hn,hnv,nl,first⟩ := subtract_checked (a := b) ha.wf (by omega)
    obtain ⟨r,events,wf,value,bounded,reduced⟩ :=
      ratio_checked (!s) (n := n) ⟨hn,by omega⟩ hdk h0 (by omega)
    refine ⟨r,subtractLimbEvents b.limbs.val.length n.limbs.val.length ++ events,wf,?_,?_,?_⟩
    · rw [value,hnv,Nat.cast_sub (by omega)]
      cases s <;> simp only [Bool.not_true,Bool.not_false,signed_true,signed_false] <;> ring
    · refine ⟨.append (.work nl (by omega)) bounded.1,?_⟩
      rw [List.length_append]
      exact le_trans (Nat.add_le_add (limb_length _ _) bounded.2) (by omega)
    apply LimbResult.next first reduced
    · intro M slot u v run
      simp [math.rationals.try_sum,cmp,run,uncurry,core.result.Result.Insts.CoreOpsTry.branch]
    · intro M slot u v reason stop
      simp [math.rationals.try_sum,cmp,stop,uncurry,core.result.Result.Insts.CoreOpsTry.branch,
        core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual,core.convert.FromSame.from]
  | Greater =>
    simp only [OrderOf] at ho
    obtain ⟨n,hn,hnv,nl,first⟩ := subtract_checked (a := a) hb.wf (by omega)
    obtain ⟨r,events,wf,value,bounded,reduced⟩ :=
      ratio_checked s (n := n) ⟨hn,by omega⟩ hdk h0 (by omega)
    refine ⟨r,subtractLimbEvents a.limbs.val.length n.limbs.val.length ++ events,wf,?_,?_,?_⟩
    · rw [value,hnv,Nat.cast_sub (by omega)]
      cases s <;> simp only [Bool.not_true,Bool.not_false,signed_true,signed_false] <;> ring
    · refine ⟨.append (.work nl (by omega)) bounded.1,?_⟩
      rw [List.length_append]
      exact le_trans (Nat.add_le_add (limb_length _ _) bounded.2) (by omega)
    apply LimbResult.next first reduced
    · intro M slot u v run
      simp [math.rationals.try_sum,cmp,run,uncurry,core.result.Result.Insts.CoreOpsTry.branch]
    · intro M slot u v reason stop
      simp [math.rationals.try_sum,cmp,stop,uncurry,core.result.Result.Insts.CoreOpsTry.branch,
        core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual,core.convert.FromSame.from]

theorem sum_wide_checked (s t : Bool) (a b d : math.wide.Wide) (ha : Wide.value a < 2 ^ 254)
    (hb : Wide.value b < 2 ^ 254) (h0 : 0 < Wide.value d) (hd : Wide.value d < 2 ^ 255) :
    FractionCall (fun slot state => math.rationals.try_sum_wide slot state s a t b d)
      ((signed s (Wide.value a) + signed t (Wide.value b)) / Wide.value d) WideFractionWrites := by
  by_cases same : s = t
  · subst t
    obtain ⟨n,op,hn⟩ := spec_imp_exists (wide_add_spec a b (by omega))
    obtain ⟨r,events,wf,value,storage,call⟩ := ratio_wide_checked s n d h0 hd
    refine ⟨r,events,wf,?_,storage,?_⟩
    · rw [value,hn]
      cases s
      · simp
      · simp only [signed_true]; push_cast; ring
    simp [math.rationals.try_sum_wide,op]
    exact call
  have hts : t = !s := by cases s <;> cases t <;> simp at same ⊢
  subst t
  obtain ⟨o,cmp,ho⟩ := spec_imp_exists (wide_compare_spec a b)
  cases o with
  | Equal =>
    obtain ⟨r,zero,wf,v⟩ := spec_imp_exists zero_rational_spec
    refine ⟨r,[],wf.wf,?_,⟨.empty,by simp⟩,?_⟩
    · simp only [OrderOf] at ho
      rw [v,ho]
      cases s <;> simp
    intro M trace slot state prior fresh live
    simp [math.rationals.try_sum_wide,cmp,zero]
    exact CopyTrace.done _ live
  | Less =>
    simp only [OrderOf] at ho
    obtain ⟨n,op,hn⟩ := spec_imp_exists (wide_subtract_spec b a (by omega))
    obtain ⟨r,events,wf,value,storage,call⟩ := ratio_wide_checked (!s) n d h0 hd
    refine ⟨r,events,wf,?_,storage,?_⟩
    · rw [value,hn,Nat.cast_sub (by omega)]
      cases s <;> simp only [Bool.not_true,Bool.not_false,signed_true,signed_false] <;> ring
    simp [math.rationals.try_sum_wide,cmp,op]
    exact call
  | Greater =>
    simp only [OrderOf] at ho
    obtain ⟨n,op,hn⟩ := spec_imp_exists (wide_subtract_spec a b (by omega))
    obtain ⟨r,events,wf,value,storage,call⟩ := ratio_wide_checked s n d h0 hd
    refine ⟨r,events,wf,?_,storage,?_⟩
    · rw [value,hn,Nat.cast_sub (by omega)]
      cases s <;> simp only [Bool.not_true,Bool.not_false,signed_true,signed_false] <;> ring
    simp [math.rationals.try_sum_wide,cmp,op]
    exact call

/-- A compact operand is expanded at most once on the way to a binary
operation. The preceding allocations are retained even on refusal. -/
theorem ExactCall.prepend {T : Type} {whole : ArithmeticRun math.rationals.Exact}
    {run : ArithmeticRun T} {value : T} {events : List Event}
    {continuation : ArithmeticRun math.rationals.Exact} {q : ℚ}
    {width n m : Nat}
    (first : ArithmeticCall run value events) (count : events.length ≤ 4)
    (second : ExactCall continuation q (fun tail => LimbWrites width tail ∧ tail.length ≤ n))
    (wide : 2 * magnitudeLimbs ≤ width) (budget : 4 + n ≤ m)
    (granted : ∀ {M : Type} (slot : plan.premises.TableBuffer M U32) (s t : M),
      run slot s = ok (.Ok value,t) → whole slot s = continuation slot t)
    (refused : ∀ {M : Type} (slot : plan.premises.TableBuffer M U32) (s t : M) reason,
      run slot s = ok (.Err reason,t) → whole slot s = ok (.Err reason,t)) :
    ExactCall whole q (fun all => LimbWrites width all ∧ all.length ≤ m) := by
  obtain ⟨result,tail,eq,writes,call⟩ := second
  refine ⟨result,events ++ tail,eq,⟨.append (wider_limbs wide first.writes) writes.1,?_⟩,
    LimbResult.next first.call call granted refused⟩
  rw [List.length_append]
  exact le_trans (Nat.add_le_add count writes.2) budget

private theorem flip_signed (s flip : Bool) (x : ℚ) :
    signed (s != flip) x = signed flip (signed s x) := by
  cases s <;> cases flip <;> simp

private def sumPartsWrites (events : List Event) : Prop :=
  LimbWrites (2 * magnitudeLimbs + 3) events ∧
  events.length ≤ 6 + 2 + 16 + 14 * (32 * (2 * magnitudeLimbs + 1))

private theorem sum_parts_checked {a b : math.rationals.Parts} (ha : Parts.Operand a)
    (hb : Parts.Operand b) (flip : Bool) :
    ExactCall (fun slot s => math.rationals.try_sum_parts slot s a b flip)
      (Parts.value a + signed flip (Parts.value b)) sumPartsWrites := by
  have := usize_large
  have an := ha.numerator.length
  have ad := ha.denominator.length
  have bn := hb.numerator.length
  have bd := hb.denominator.length
  obtain ⟨n,hn,hnv,nl,num⟩ := multiply_checked a.numerator b.denominator (by omega)
  obtain ⟨m,hm,hmv,ml,other⟩ := multiply_checked b.numerator a.denominator (by omega)
  obtain ⟨d,hd,hdv,dl,den⟩ := multiply_checked a.denominator b.denominator (by omega)
  have hp : 0 < Natural.value d := by rw [hdv]; exact Nat.mul_pos ha.wf.pos hb.wf.pos
  obtain ⟨r,events,wf,value,bounded,reduced⟩ :=
    sum_checked a.negative (b.negative != flip) (k := 2048) (a := n) (b := m) (d := d)
      ⟨hn,by omega⟩ ⟨hm,by omega⟩ ⟨hd,by omega⟩ hp (by decide)
  have eq : Rational.value r = Parts.value a + signed flip (Parts.value b) := by
    rw [value,hnv,hmv,hdv,Parts.value,Parts.value,← flip_signed,
      signed_add_div _ _ ha.wf.pos.ne' hb.wf.pos.ne']
  obtain ⟨result,finish,exactly⟩ := spec_imp_exists (within_exactly wf eq)
  refine ⟨result,productLimbEvents a.numerator.limbs.val.length b.denominator.limbs.val.length n.limbs.val.length ++
    (productLimbEvents b.numerator.limbs.val.length a.denominator.limbs.val.length m.limbs.val.length ++
    (productLimbEvents a.denominator.limbs.val.length b.denominator.limbs.val.length d.limbs.val.length ++ events)),
    exactly,?_,?_⟩
  · change LimbWrites (2048 + 3) _ ∧ _ ≤ 6 + 2 + 16 + 14 * (32 * (2048 + 1))
    refine ⟨.append (.work nl (by omega)) (.append (.work ml (by omega))
      (.append (.work dl (by omega)) bounded.1)),?_⟩
    simp only [List.length_append]
    exact le_trans (Nat.add_le_add (limb_length _ _) (Nat.add_le_add (limb_length _ _)
      (Nat.add_le_add (limb_length _ _) bounded.2))) (by decide)
  intro M trace slot state prior fresh here
  simp only [math.rationals.try_sum_parts]
  rw [← List.append_assoc]
  apply (num fresh here).thenCall
  · intro t call live
    simp only [call,bind_ok,uncurry,core.result.Result.Insts.CoreOpsTry.branch]
    rw [← List.append_assoc]
    apply (other fresh live).thenCall
    · intro u call live
      simp only [call,bind_ok,uncurry]
      rw [← List.append_assoc]
      apply (den fresh live).thenCall
      · intro w call live
        simp only [call,bind_ok,uncurry]
        apply (reduced fresh live).map
        · intro z call
          simp [call,uncurry,finish]
        · intro z reason denied
          simp [denied,uncurry,
            core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual,core.convert.FromSame.from]
      · intro w reason denied
        simp [denied,uncurry,
          core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual,core.convert.FromSame.from]
    · intro u reason denied
      simp [denied,uncurry,
        core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual,core.convert.FromSame.from]
  · intro t reason denied
    simp [denied,uncurry,core.result.Result.Insts.CoreOpsTry.branch,
      core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual,core.convert.FromSame.from]

theorem sum_signed_checked {a b : math.rationals.Rational} (ha : Operand a) (hb : Operand b)
    (flip : Bool) :
    ExactCall (fun slot s => math.rationals.try_sum_signed slot s a b flip)
      (Rational.value a + signed flip (Rational.value b)) SumWrites := by
  cases a with
  | Small x =>
    cases b with
    | Small y =>
      have hx : Small.Wf x := ha.wf
      have hy : Small.Wf y := hb.wf
      obtain ⟨w,first,hw⟩ := spec_imp_exists (cross_spec hx hy)
      obtain ⟨w1,second,hw1⟩ := spec_imp_exists (cross_spec hy hx)
      obtain ⟨w2,den,hw2⟩ := spec_imp_exists (denominators_spec hx hy)
      have hb1 : Wide.value w < 2 ^ 254 := by rw [hw]; exact lt_254 hx.num_lt hy.den_lt
      have hb2 : Wide.value w1 < 2 ^ 254 := by rw [hw1]; exact lt_254 hy.num_lt hx.den_lt
      have hb3 : Wide.value w2 < 2 ^ 254 := by rw [hw2]; exact lt_254 hx.den_lt hy.den_lt
      have hp : 0 < Wide.value w2 := by rw [hw2]; exact Nat.mul_pos hx.den_pos hy.den_pos
      obtain ⟨r,events,wf,value,bounded,reduced⟩ := sum_wide_checked (x.numerator < 0#i128)
        ((y.numerator < 0#i128) != flip) w w1 w2 hb1 hb2 hp (by omega)
      have eq : Rational.value r = Rational.value (.Small x) + signed flip (Rational.value (.Small y)) := by
        rw [value,hw,hw1,hw2,i128_negative,i128_negative,Rational.value,Rational.value,hx.value,
          hy.value,← flip_signed,signed_add_div _ _ hx.den_pos.ne' hy.den_pos.ne']
        rfl
      obtain ⟨out,finish,result⟩ := spec_imp_exists (within_exactly wf eq)
      refine ⟨out,events,result,⟨wider_limbs (by decide) bounded.1,le_trans bounded.2 (by decide)⟩,?_⟩
      apply LimbResult.map reduced
      · intro M slot u v call
        simp only [bind_ok,math.rationals.try_sum_signed,first,second,den,call,uncurry,
          core.result.Result.Insts.CoreOpsTry.branch,finish]
      · intro M slot u v reason denied
        simp only [math.rationals.try_sum_signed,first,second,den,denied,bind_ok,uncurry]
        simp [
          core.result.Result.Insts.CoreOpsTry.branch,
          core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual,core.convert.FromSame.from]
    | Large y =>
      obtain ⟨p,left,rep,count,first⟩ := small_parts_checked (x := x) ha.wf
      have second := sum_parts_checked (b := y) (rep.operand ha) ⟨hb.wf.1,hb.fits⟩ flip
      rw [rep.value ha.wf] at second
      apply ExactCall.prepend first count second (by decide) (by decide)
      · intro M slot s t run
        simp [math.rationals.try_sum_signed,run,uncurry,core.result.Result.Insts.CoreOpsTry.branch]
      · intro M slot s t reason stop
        simp [math.rationals.try_sum_signed,stop,uncurry,core.result.Result.Insts.CoreOpsTry.branch,
          core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual,core.convert.FromSame.from]
  | Large x =>
    have left : Parts.Operand x := ⟨ha.wf.1,ha.fits⟩
    cases b with
    | Small y =>
      obtain ⟨p,ev,rep,count,first⟩ := small_parts_checked (x := y) hb.wf
      have second := sum_parts_checked left (rep.operand hb) flip
      rw [rep.value hb.wf] at second
      apply ExactCall.prepend first count second (by decide) (by decide)
      · intro M slot s t run
        simp [math.rationals.try_sum_signed,run,uncurry,core.result.Result.Insts.CoreOpsTry.branch]
      · intro M slot s t reason stop
        simp [math.rationals.try_sum_signed,stop,uncurry,core.result.Result.Insts.CoreOpsTry.branch,
          core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual,core.convert.FromSame.from]
    | Large y =>
      obtain ⟨out,ev,result,writes,checked⟩ := sum_parts_checked (b := y) left ⟨hb.wf.1,hb.fits⟩ flip
      exact ⟨out,ev,result,⟨writes.1,le_trans writes.2 (by decide)⟩,checked⟩

/-- Addition gives the exact sum, or that it is beyond the limit. -/
@[step]
theorem add_spec {a b : math.rationals.Rational} (ha : Operand a) (hb : Operand b) :
    math.rationals.add a b ⦃ e => Exactly (Rational.value a + Rational.value b) e ⦄ := by
  obtain ⟨r,events,exactly,_,checked⟩ := sum_signed_checked ha hb false
  have call := checked.direct
  simp only [math.rationals.add,call,bind_ok,uncurry,math.rationals.direct_exact,spec_ok]
  exact exactly

/-- Subtraction gives the exact difference, or that it is beyond the limit. -/
@[step]
theorem subtract_spec {a b : math.rationals.Rational} (ha : Operand a) (hb : Operand b) :
    math.rationals.subtract a b ⦃ e => Exactly (Rational.value a - Rational.value b) e ⦄ := by
  obtain ⟨r,events,exactly,_,checked⟩ := sum_signed_checked ha hb true
  have call := checked.direct
  simp only [math.rationals.subtract,call,bind_ok,uncurry,math.rationals.direct_exact,spec_ok]
  simpa only [signed_true,sub_eq_add_neg] using exactly

/-! ### Product and quotient -/

private def factorWrites (events : List Event) : Prop :=
  LimbWrites (2 * magnitudeLimbs + 2) events ∧
  events.length ≤ 4 + 16 + 14 * (32 * (2 * magnitudeLimbs))

private theorem factors_checked {a : math.rationals.Parts} (ha : Parts.Operand a) (negative : Bool)
    {n d : math.naturals.Natural} (hn : LimbsWithin 1024 n) (hd : LimbsWithin 1024 d)
    (pos : 0 < Natural.value d) :
    ExactCall (fun slot s => math.rationals.try_factors slot s a negative n d)
      (signed (a.negative != negative)
        (((Natural.value a.numerator * Natural.value n : ℕ) : ℚ) /
          ((Natural.value a.denominator * Natural.value d : ℕ) : ℚ))) factorWrites := by
  have := usize_large
  have an := ha.numerator.length
  have ad := ha.denominator.length
  have nl := hn.length
  have dl := hd.length
  obtain ⟨x,hx,xv,xl,num⟩ := multiply_checked a.numerator n (by omega)
  obtain ⟨y,hy,yv,yl,den⟩ := multiply_checked a.denominator d (by omega)
  have hp : 0 < Natural.value y := by rw [yv]; exact Nat.mul_pos ha.wf.pos pos
  obtain ⟨r,events,wf,value,bounded,reduced⟩ :=
    ratio_checked (a.negative != negative) (k := 2048) (n := x) (d := y)
      ⟨hx,by omega⟩ ⟨hy,by omega⟩ hp (by decide)
  rw [xv,yv] at value
  obtain ⟨result,finish,exactly⟩ := spec_imp_exists (within_exactly wf value)
  refine ⟨result,productLimbEvents a.numerator.limbs.val.length n.limbs.val.length x.limbs.val.length ++
    (productLimbEvents a.denominator.limbs.val.length d.limbs.val.length y.limbs.val.length ++ events),
    exactly,?_,?_⟩
  · change LimbWrites (2048 + 2) _ ∧ _ ≤ 4 + 16 + 14 * (32 * 2048)
    refine ⟨.append (.work xl (by omega)) (.append (.work yl (by omega)) bounded.1),?_⟩
    rw [List.length_append,List.length_append]
    exact le_trans (Nat.add_le_add (limb_length _ _) (Nat.add_le_add (limb_length _ _) bounded.2))
      (by decide)
  intro M trace slot state prior fresh here
  simp only [math.rationals.try_factors]
  rw [← List.append_assoc]
  apply (num fresh here).thenCall
  · intro t call live
    simp only [call,bind_ok,uncurry,core.result.Result.Insts.CoreOpsTry.branch]
    rw [← List.append_assoc]
    apply (den fresh live).thenCall
    · intro u call live
      simp only [call,bind_ok,uncurry]
      apply (reduced fresh live).map
      · intro t call
        simp only [call,bind_ok,uncurry,finish]
      · intro t reason denied
        simp [denied,uncurry,core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual,
          core.convert.FromSame.from]
    · intro t reason denied
      simp [denied,uncurry,core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual,
        core.convert.FromSame.from]
  · intro t reason denied
    simp [denied,uncurry,core.result.Result.Insts.CoreOpsTry.branch,
      core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual,core.convert.FromSame.from]

private theorem product_parts_checked {a b : math.rationals.Parts} (ha : Parts.Operand a)
    (hb : Parts.Operand b) (divide : Bool) (hz : divide = true → Parts.value b ≠ 0) :
    ExactCall (fun slot s => math.rationals.try_product_parts slot s a b divide)
      (if divide then Parts.value a / Parts.value b else Parts.value a * Parts.value b)
      factorWrites := by
  cases divide
  · simpa only [math.rationals.try_product_parts,Bool.false_eq_true,↓reduceIte,
      Parts.value,signed_mul_div] using
      factors_checked ha b.negative hb.numerator hb.denominator hb.wf.pos
  · have hbn : 0 < Natural.value b.numerator :=
      Nat.pos_of_ne_zero fun h => hz rfl (hb.wf.zero_iff.mpr h)
    simpa only [math.rationals.try_product_parts,↓reduceIte,Parts.value,signed_div_div] using
      factors_checked ha b.negative hb.denominator hb.numerator hbn

private theorem small_product_checked {x y : math.rationals.Small}
    (hx : Small.Wf x) (hy : Small.Wf y) (divide : Bool)
    (hz : divide = true → 0 < Small.num y) :
    ExactCall (fun slot s => math.rationals.try_product slot s (.Small x) (.Small y) divide)
      (if divide then Rational.value (.Small x) / Rational.value (.Small y)
       else Rational.value (.Small x) * Rational.value (.Small y)) ProductWrites := by
  let factors := if divide then do
      let n ← math.rationals.cross x y
      let d ← math.rationals.cross y x
      ok (x,y,n,d)
    else do
      let i ← math.rationals.magnitude_of x.numerator
      let j ← math.rationals.magnitude_of y.numerator
      let n ← math.wide.product i j
      let d ← math.rationals.denominators x y
      ok (x,y,n,d)
  let sign := (x.numerator < 0#i128) != (y.numerator < 0#i128)
  have ready : ∃ n d, factors = ok (x,y,n,d) ∧ 0 < Wide.value d ∧ Wide.value d < 2 ^ 255 ∧
      signed sign ((Wide.value n : ℚ) / Wide.value d) =
        (if divide then Rational.value (.Small x) / Rational.value (.Small y)
         else Rational.value (.Small x) * Rational.value (.Small y)) := by
    unfold factors sign
    cases divide
    · obtain ⟨i,first,hi⟩ := spec_imp_exists (magnitude_of_spec x.numerator hx.numerator)
      obtain ⟨j,second,hj⟩ := spec_imp_exists (magnitude_of_spec y.numerator hy.numerator)
      obtain ⟨n,num,hn⟩ := spec_imp_exists (wide_product_spec i j)
      obtain ⟨d,den,hd⟩ := spec_imp_exists (denominators_spec hx hy)
      refine ⟨n,d,by simp [first,second,num,den],?_,?_,?_⟩
      · rw [hd]; exact Nat.mul_pos hx.den_pos hy.den_pos
      · have := lt_254 hx.den_lt hy.den_lt; rw [hd]; omega
      · simp only [Bool.false_eq_true,↓reduceIte]
        rw [hn,hd,hi,hj,i128_negative,i128_negative,Rational.value,Rational.value,
          hx.value,hy.value,signed_mul_div]
        rfl
    · obtain ⟨n,num,hn⟩ := spec_imp_exists (cross_spec hx hy)
      obtain ⟨d,den,hd⟩ := spec_imp_exists (cross_spec hy hx)
      refine ⟨n,d,by simp [num,den],?_,?_,?_⟩
      · rw [hd]; exact Nat.mul_pos (hz rfl) hx.den_pos
      · have := lt_254 hy.num_lt hx.den_lt; rw [hd]; omega
      · simp only [↓reduceIte]
        rw [hn,hd,i128_negative,i128_negative,Rational.value,Rational.value,
          hx.value,hy.value,signed_div_div,Nat.mul_comm (Small.den x)]
        rfl
  obtain ⟨n,d,build,pos,limit,eq⟩ := ready
  obtain ⟨r,events,wf,value,bounded,reduced⟩ := ratio_wide_checked sign n d pos limit
  obtain ⟨out,finish,result⟩ := spec_imp_exists (within_exactly wf (value.trans eq))
  refine ⟨out,events,result,⟨wider_limbs (by decide) bounded.1,le_trans bounded.2 (by decide)⟩,?_⟩
  intro M trace slot state prior fresh here
  unfold factors at build
  unfold sign at reduced
  simp only [math.rationals.try_product]
  erw [build]
  simp only [bind_ok,uncurry]
  apply (reduced fresh here).map
  · intro t call
    simp only [call,bind_ok,uncurry,core.result.Result.Insts.CoreOpsTry.branch,finish]
  · intro t reason denied
    simp only [denied]
    simp [uncurry,core.result.Result.Insts.CoreOpsTry.branch,
      core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual,core.convert.FromSame.from]

private theorem mixed_product_storage {left right : List Event} (first : ComparisonWrites left)
    (count : left.length ≤ 4) (second : factorWrites right) : ProductWrites (left ++ right) := by
  refine ⟨.append (wider_limbs (by omega) first) second.1,?_⟩
  rw [List.length_append]
  exact le_trans (Nat.add_le_add count second.2) (by decide)

theorem product_checked {a b : math.rationals.Rational} (ha : Operand a) (hb : Operand b)
    (divide : Bool) (hz : divide = true → Rational.value b ≠ 0) :
    ExactCall (fun slot s => math.rationals.try_product slot s a b divide)
      (if divide then Rational.value a / Rational.value b else Rational.value a * Rational.value b)
      ProductWrites := by
  cases a with
  | Small x =>
    cases b with
    | Small y =>
      apply small_product_checked (x := x) (y := y) ha.wf hb.wf divide
      intro div
      have := hb.wf.zero_iff
      simp only [Rational.numeratorOf] at this
      exact Nat.pos_of_ne_zero fun h => hz div (this.mpr h)
    | Large y =>
      obtain ⟨p,left,rep,count,first⟩ := small_parts_checked (x := x) ha.wf
      obtain ⟨out,right,result,writes,second⟩ := product_parts_checked (b := y)
        (rep.operand ha) ⟨hb.wf.1,hb.fits⟩ divide hz
      rw [rep.value ha.wf] at result
      refine ⟨out,left ++ right,result,mixed_product_storage first.writes count writes,?_⟩
      apply LimbResult.next first.call second
      · intro M slot s t run
        simp only [math.rationals.try_product,run,uncurry,bind_ok,core.result.Result.Insts.CoreOpsTry.branch]
      · intro M slot s t reason stop
        simp [math.rationals.try_product,stop,uncurry,core.result.Result.Insts.CoreOpsTry.branch,
          core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual,core.convert.FromSame.from]
  | Large x =>
    have left : Parts.Operand x := ⟨ha.wf.1,ha.fits⟩
    cases b with
    | Small y =>
      obtain ⟨p,ev,rep,count,first⟩ := small_parts_checked (x := y) hb.wf
      obtain ⟨out,right,result,writes,second⟩ := product_parts_checked left
        (rep.operand hb) divide (by rw [rep.value hb.wf]; exact hz)
      rw [rep.value hb.wf] at result
      refine ⟨out,ev ++ right,result,mixed_product_storage first.writes count writes,?_⟩
      apply LimbResult.next first.call second
      · intro M slot s t run
        simp only [math.rationals.try_product,run,uncurry,bind_ok,core.result.Result.Insts.CoreOpsTry.branch]
      · intro M slot s t reason stop
        simp [math.rationals.try_product,stop,uncurry,core.result.Result.Insts.CoreOpsTry.branch,
          core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual,core.convert.FromSame.from]
    | Large y =>
      obtain ⟨out,ev,result,writes,checked⟩ :=
        product_parts_checked (b := y) left ⟨hb.wf.1,hb.fits⟩ divide hz
      exact ⟨out,ev,result,⟨writes.1,le_trans writes.2 (by decide)⟩,checked⟩

/-- `multiply` gives the exact product, or that it is beyond the limit. -/
@[step]
theorem multiply_spec {a b : math.rationals.Rational} (ha : Operand a) (hb : Operand b) :
    math.rationals.multiply a b ⦃ e => Exactly (Rational.value a * Rational.value b) e ⦄ := by
  obtain ⟨r,events,exactly,_,checked⟩ := product_checked ha hb false (by simp)
  have call := checked.direct
  simp only [math.rationals.multiply,call,bind_ok,uncurry,math.rationals.direct_exact,spec_ok]
  exact exactly

/-- `divide` gives the exact quotient, or that it is beyond the limit. -/
@[step]
theorem divide_spec {a b : math.rationals.Rational} (ha : Operand a) (hb : Operand b)
    (hz : Rational.value b ≠ 0) :
    math.rationals.divide a b ⦃ e => Exactly (Rational.value a / Rational.value b) e ⦄ := by
  obtain ⟨r,events,exactly,_,checked⟩ := product_checked ha hb true (fun _ => hz)
  have call := checked.direct
  simp only [math.rationals.divide,call,bind_ok,uncurry,math.rationals.direct_exact,spec_ok]
  exact exactly

end Lemma.Proofs
