module
public import Specification.Ir.RadicalRound
public import Proofs.Math.UnitScale
public import Proofs.Math.ApproximateElementary
public import Proofs.Math.Quadratic
public import Proofs.Plan.SameRational

/-! Reduction of exact coefficients by the extracted Rust operations. -/

@[expose] public section

open Aeneas Aeneas.Std Result WP Lemma.Proofs
open Lemma.math.quadratic
open Lemma.Ir (Fits)

namespace Lemma.Link.Quadratic

variable {d : ℚ} {x y : math.quadratic.Quadratic} {a b : Ir.Quadratic d}

structure Rep (x : math.quadratic.Quadratic) (a : Ir.Quadratic d) : Prop where
  basis : Rational.Valid x.radicand
  nonneg : 0 ≤ d
  basis_eq : Rational.toQ x.radicand = d
  c : Rational.Valid x.constant
  c_eq : Rational.toQ x.constant = a.constant
  k : Rational.Valid x.coefficient
  k_eq : Rational.toQ x.coefficient = a.coefficient

theorem Rep.within (h : Rep x a) : a.within := by
  exact ⟨h.nonneg, h.basis_eq ▸ h.basis.fits, h.c_eq ▸ h.c.fits, h.k_eq ▸ h.k.fits⟩

theorem radicand_ok (ha : Rep x a) :
    ∃ r, radicand x = ok r ∧ Rational.Valid r ∧ Rational.toQ r = d :=
  ⟨_, rfl, ha.basis, ha.basis_eq⟩

theorem root_ok {r : math.rationals.Rational} (hr : Rational.Valid r)
    (hd : 0 ≤ Rational.toQ r) :
    ∃ z, root r = ok (some z) ∧ Rep z (Ir.Quadratic.root (Rational.toQ r)) := by
  obtain ⟨s, hs, h⟩ := rationals_is_negative_ok hr.wf
  obtain ⟨z, hz, vz, ez⟩ := rationals_zero_ok
  obtain ⟨o, ho, vo, eo⟩ := rationals_one_ok
  have hn := mt h.mp (not_lt.mpr hd)
  refine ⟨⟨z,o,r⟩, ?_, hr, hd, rfl, vz, ez, vo, eo⟩
  simp [root, hs, hn, hz, ho]

theorem root_negative {r : math.rationals.Rational} (hr : Rational.Valid r)
    (hd : Rational.toQ r < 0) : root r = ok none := by
  obtain ⟨s, hs, h⟩ := rationals_is_negative_ok hr.wf
  simp [root, hs, h.mpr hd]

theorem rational_ok {r : math.rationals.Rational} (hr : Rational.Valid r) (ha : Rep x a) :
    ∃ z, rational r x = ok z ∧ Rep z (Ir.Quadratic.rational (d := d) (Rational.toQ r)) := by
  obtain ⟨z, hz, vz, ez⟩ := rationals_zero_ok
  refine ⟨⟨r,z,x.radicand⟩, ?_, ha.basis, ha.nonneg, ha.basis_eq, hr, rfl, vz, ez⟩
  simp only [rational, hz, bind_ok, rational_clone_eq]

private theorem same (ha : Rep x a) (hb : Rep y b) :
    math.rationals.same x.radicand y.radicand = ok true := by
  obtain ⟨s, hs, h⟩ := spec_imp_exists (rationals_same_spec ha.basis.wf hb.basis.wf)
  rw [hs, h.mpr ((Rational.eq_iff ha.basis.wf hb.basis.wf).mpr
    (ha.basis_eq.trans hb.basis_eq.symm))]

/-- Every intermediate and final coefficient must fit for a reduction to succeed. -/
def Reduced (call : Result (Option math.quadratic.Quadratic)) (v : Ir.Quadratic d)
    (budget : Prop) : Prop :=
  (budget → ∃ z, call = ok (some z) ∧ Rep z v) ∧ (¬budget → call = ok none)

private def Term (q : ℚ) (p : Prop) : math.rationals.Exact → Prop
  | .Value r => Rational.Valid r ∧ Rational.toQ r = q ∧ p
  | .TooLarge => ¬p

private theorem term {q : ℚ} {e : math.rationals.Exact} (h : Exact.Is q e) :
    Term q (Fits q) e := by cases e <;> exact h

private theorem combine_ok {r : math.rationals.Rational} (hr : Rational.Valid r)
    (hd : 0 ≤ d) (he : Rational.toQ r = d) {u v : math.rationals.Exact}
    {p q : Prop} (hu : Term a.constant p u) (hv : Term a.coefficient q v) :
    Reduced (combine r u v) a (p ∧ q) := by
  cases u <;> cases v <;> simp only [Term] at hu hv
  · exact ⟨fun _ => ⟨_, rfl, hr, hd, he, hu.1, hu.2.1, hv.1, hv.2.1⟩,
      fun h => (h ⟨hu.2.2,hv.2.2⟩).elim⟩
  · exact ⟨fun h => (hv h.2).elim, fun _ => rfl⟩
  · exact ⟨fun h => (hu h.1).elim, fun _ => rfl⟩
  · exact ⟨fun h => (hu h.1).elim, fun _ => rfl⟩

abbrev budget (v : Ir.Quadratic d) : Prop := v.coefficientsFit

theorem divide_coefficients {s : math.rationals.Rational} (ha : Rep x a)
    (hs : Rational.Valid s) (pos : 0 < Rational.toQ s) :
    let scaled : Ir.Quadratic d := ⟨a.constant / Rational.toQ s, a.coefficient / Rational.toQ s⟩
    Reduced (do
      let c ← math.rationals.divide x.constant s
      let k ← math.rationals.divide x.coefficient s
      combine x.radicand c k) scaled (budget scaled) := by
  obtain ⟨c,hc,vc⟩ := rationals_divide_ok ha.c hs pos.ne'
  obtain ⟨k,hk,vk⟩ := rationals_divide_ok ha.k hs pos.ne'
  rw [ha.c_eq] at vc
  rw [ha.k_eq] at vk
  intro scaled
  simp only [hc,hk,bind_ok]
  exact combine_ok (a := scaled) ha.basis ha.nonneg ha.basis_eq (term vc) (term vk)

theorem add_ok (ha : Rep x a) (hb : Rep y b) :
    Reduced (add x y) (a.add b) (budget (a.add b)) := by
  obtain ⟨c, hc, vc⟩ := rationals_add_ok ha.c hb.c
  obtain ⟨k, hk, vk⟩ := rationals_add_ok ha.k hb.k
  rw [ha.c_eq, hb.c_eq] at vc
  rw [ha.k_eq, hb.k_eq] at vk
  simp only [add, same ha hb, bind_ok, ite_true, hc, hk]
  exact combine_ok (a := a.add b) ha.basis ha.nonneg ha.basis_eq (term vc) (term vk)

theorem subtract_ok (ha : Rep x a) (hb : Rep y b) :
    Reduced (subtract x y) (a.sub b) (budget (a.sub b)) := by
  obtain ⟨c, hc, vc⟩ := rationals_subtract_ok ha.c hb.c
  obtain ⟨k, hk, vk⟩ := rationals_subtract_ok ha.k hb.k
  rw [ha.c_eq, hb.c_eq] at vc
  rw [ha.k_eq, hb.k_eq] at vk
  simp only [subtract, same ha hb, bind_ok, ite_true, hc, hk]
  exact combine_ok (a := a.sub b) ha.basis ha.nonneg ha.basis_eq (term vc) (term vk)

private theorem sum_ok {u v : math.rationals.Exact} {p q : Prop} {s t : ℚ}
    (hu : Term s p u) (hv : Term t q v) :
    ∃ z, sum u v = ok z ∧ Term (s+t) (p ∧ q ∧ Fits (s+t)) z := by
  cases u <;> cases v <;> simp only [Term] at hu hv
  · obtain ⟨z, hz, h⟩ := rationals_add_ok hu.1 hv.1
    rw [hu.2.1,hv.2.1] at h
    refine ⟨z,hz,?_⟩
    cases z <;> simpa [Term,hu.2.2,hv.2.2] using term h
  · exact ⟨.TooLarge, rfl, fun h => hv h.2.1⟩
  · exact ⟨.TooLarge, rfl, fun h => hu h.1⟩
  · exact ⟨.TooLarge, rfl, fun h => hu h.1⟩

private theorem scale_ok {u : math.rationals.Exact} {p : Prop} {s : ℚ}
    (hu : Term s p u) {r : math.rationals.Rational} (hr : Rational.Valid r) :
    ∃ z, scale u r = ok z ∧ Term (s * Rational.toQ r) (p ∧ Fits (s * Rational.toQ r)) z := by
  cases u <;> simp only [Term] at hu
  · obtain ⟨z, hz, h⟩ := rationals_multiply_ok hu.1 hr
    rw [hu.2.1] at h
    refine ⟨z,hz,?_⟩
    cases z <;> simpa [Term,hu.2.2] using term h
  · exact ⟨.TooLarge, rfl, fun h => hu h.1⟩

abbrev productBudget (a b : Ir.Quadratic d) : Prop := a.productFits b

theorem multiply_ok (ha : Rep x a) (hb : Rep y b) :
    Reduced (multiply x y) (a.mul b) (productBudget a b) := by
  obtain ⟨kk,hkk,vkk⟩ := rationals_multiply_ok ha.k hb.k
  obtain ⟨t,ht,vt⟩ := scale_ok (term vkk) ha.basis
  obtain ⟨cc,hcc,vcc⟩ := rationals_multiply_ok ha.c hb.c
  obtain ⟨c,hc,vc⟩ := sum_ok (term vcc) vt
  obtain ⟨ck,hck,vck⟩ := rationals_multiply_ok ha.c hb.k
  obtain ⟨kc,hkc,vkc⟩ := rationals_multiply_ok ha.k hb.c
  obtain ⟨k,hk,vk⟩ := sum_ok (term vck) (term vkc)
  simp only [ha.c_eq, hb.c_eq, ha.k_eq, hb.k_eq, ha.basis_eq] at vc vk
  simp only [multiply, same ha hb, bind_ok, ite_true, hkk, ht, hcc, hc, hck, hkc, hk]
  exact combine_ok (a := a.mul b) ha.basis ha.nonneg ha.basis_eq vc vk

theorem different_bases {e : ℚ} {v : Ir.Quadratic e} (ha : Rep x a) (hv : Rep y v)
    (h : d ≠ e) :
    add x y = ok none ∧ subtract x y = ok none ∧ multiply x y = ok none := by
  obtain ⟨s, hs, he⟩ := spec_imp_exists (rationals_same_spec ha.basis.wf hv.basis.wf)
  have hn : s ≠ true := fun eq => h (ha.basis_eq.symm.trans
    ((congrArg Rational.toQ (he.mp eq)).trans hv.basis_eq))
  simp [add, subtract, multiply, hs, hn]

/-- Both independent root calls, the lift, and all three operations succeed.
The constant is the original Rust fraction, with exactly zero radical coefficient. -/
theorem reconstruction {r offset : math.rationals.Rational} (hr : Rational.Valid r)
    (ho : Rational.Valid offset) (hd : 0 ≤ Rational.toQ r) :
    ∃ first shift shifted second difference result,
      root r = ok (some first) ∧ rational offset first = ok shift ∧
      add first shift = ok (some shifted) ∧ root r = ok (some second) ∧
      subtract shifted shift = ok (some difference) ∧
      multiply difference second = ok (some result) ∧
      result.constant = r ∧ math.rationals.zero = ok result.coefficient ∧
      Rep shifted ((Ir.Quadratic.root (Rational.toQ r)).add (.rational (Rational.toQ offset))) ∧
      Rep second (Ir.Quadratic.root (Rational.toQ r)) ∧
      Rep result (Ir.Quadratic.rational (d := Rational.toQ r) (Rational.toQ r)) := by
  obtain ⟨first,hf,vf⟩ := root_ok hr hd
  obtain ⟨shift,hs,vs⟩ := rational_ok ho vf
  have zero := vf.within.2.2.1
  have one := vf.within.2.2.2
  change Fits 0 at zero
  change Fits 1 at one
  obtain ⟨shifted,hx,vx⟩ := (add_ok vf vs).1 (by
    simp [budget, Ir.Quadratic.coefficientsFit, Ir.Quadratic.add, Ir.Quadratic.root, Ir.Quadratic.rational, ho.fits, one])
  obtain ⟨second,hy,vy⟩ := root_ok hr hd
  obtain ⟨difference,hj,vj⟩ := (subtract_ok vx vs).1 (by
    simp [budget, Ir.Quadratic.coefficientsFit, Ir.Quadratic.add, Ir.Quadratic.sub, Ir.Quadratic.root,
      Ir.Quadratic.rational, zero, one])
  obtain ⟨result,hz,vz⟩ := (multiply_ok vj vy).1 (by
    simp [productBudget, Ir.Quadratic.productFits, Ir.Quadratic.mul, Ir.Quadratic.add, Ir.Quadratic.sub,
      Ir.Quadratic.root, Ir.Quadratic.rational, zero, one, hr.fits])
  rw [Ir.Quadratic.reconstruct] at vz
  obtain ⟨z,hz0,vz0,ez0⟩ := rationals_zero_ok
  refine ⟨first,shift,shifted,second,difference,result,hf,hs,hx,hy,hj,hz,
    (Rational.eq_iff vz.c.wf hr.wf).mpr vz.c_eq, ?_, vx, vy, vz⟩
  rw [hz0, (Rational.eq_iff vz0.wf vz.k.wf).mpr (ez0.trans vz.k_eq.symm)]

abbrev signBudget (a : Ir.Quadratic d) : Prop := a.signFits

open Classical in
noncomputable def decision (p available : Prop) : Result (Option Bool) :=
  if available then ok (some (decide p)) else ok none

private theorem sign_ok (ha : Rep x a) :
    nonnegative x = decision a.nonnegative (signBudget a) := by
  classical
  obtain ⟨c,hc,vc⟩ := rationals_is_negative_ok ha.c.wf
  obtain ⟨k,hk,vk⟩ := rationals_is_negative_ok ha.k.wf
  rw [ha.c_eq] at vc
  rw [ha.k_eq] at vk
  simp only [nonnegative,hc,hk,bind_ok]
  by_cases eq : c = k
  · subst k
    cases c <;> simp at vc vk
    · simp [decision,signBudget,Ir.Quadratic.signFits,Ir.Quadratic.nonnegative,vc,vk,not_lt.mpr vc,not_lt.mpr vk]
    · simp [decision,signBudget,Ir.Quadratic.signFits,Ir.Quadratic.nonnegative,vc,vk,not_le.mpr vc,not_le.mpr vk]
  obtain ⟨u,hu,vu⟩ := rationals_multiply_ok ha.c ha.c
  obtain ⟨w,hw,vw⟩ := rationals_multiply_ok ha.k ha.k
  obtain ⟨v,hv,vv⟩ := scale_ok (term vw) ha.basis
  rw [ha.c_eq,← sq] at vu
  rw [ha.k_eq,ha.basis_eq,← sq] at vv
  have ne : ¬ (a.constant < 0 ↔ a.coefficient < 0) :=
    fun h => eq (Bool.eq_iff_iff.mpr (vc.trans (h.trans vk.symm)))
  simp only [eq, ite_false, hu, hw, hv, bind_ok, decision, signBudget, Ir.Quadratic.signFits, ne, false_or]
  cases u <;> cases v <;> simp only [Exact.Is,Term] at vu vv
  · obtain ⟨o,ho,vo⟩ := rationals_compare_ok vu.1 vv.1
    rw [vu.2.1, vv.2.1] at vo
    simp only [ho,bind_ok,vu.2.2,vv.2.2,true_and,ite_true]
    cases c <;> cases k <;> simp at eq vc vk
    · cases o <;> simp only [OrderOf] at vo <;>
        simp [math.orders.is_less,Ir.Quadratic.nonnegative,not_le.mpr vk,
          le_of_lt, not_le, *]
    · cases o <;> simp only [OrderOf] at vo <;>
        simp [math.orders.is_greater,Ir.Quadratic.nonnegative,not_le.mpr vc,
          le_of_lt, not_le, *]
  · simp [vv]
  · simp [vu]
  · simp [vu]

theorem nonnegative_ok (ha : Rep x a) :
    nonnegative x = decision (0 ≤ a.value) (signBudget a) := by
  rw [sign_ok ha, propext (Ir.Quadratic.nonnegative_iff ha.nonneg a)]

private theorem basis_le_ok (ha : Rep x a) (hb : Rep y b) :
    basis_le x y = decision (a.value ≤ b.value)
      (budget (b.sub a) ∧ signBudget (b.sub a)) := by
  classical
  by_cases h : budget (b.sub a)
  · obtain ⟨z,hz,vz⟩ := (subtract_ok hb ha).1 h
    simp only [basis_le, hz, bind_ok, nonnegative_ok vz, Ir.Quadratic.sub_value,
      sub_nonneg, h, true_and]
  · simp [basis_le,(subtract_ok hb ha).2 h,decision,h]

theorem less_or_equal_ok (ha : Rep x a) (hb : Rep y b) :
    less_or_equal x y = decision (a.value ≤ b.value)
      (budget (b.sub a) ∧ signBudget (b.sub a)) := by
  simp only [less_or_equal, same ha hb, bind_ok, ite_true, basis_le_ok ha hb]

theorem threshold {x y : math.quadratic.Quadratic}
    (hx : Rep x (Ir.Quadratic.root 2))
    (hy : Rep y (Ir.Quadratic.rational (d := 2) (14142135623730950488016887242 / 10 ^ 28))) :
    less_or_equal x y = ok (some false) := by
  have h := Ir.Quadratic.root_two_above_preview
  rw [Ir.Quadratic.le_iff (by norm_num)] at h
  rw [less_or_equal_ok hx hy]
  have fits : budget ((Ir.Quadratic.rational (14142135623730950488016887242 / 10 ^ 28)).sub
      (Ir.Quadratic.root 2)) ∧ signBudget
      ((Ir.Quadratic.rational (14142135623730950488016887242 / 10 ^ 28)).sub
        (Ir.Quadratic.root 2)) := by
    unfold budget signBudget Ir.Quadratic.coefficientsFit Ir.Quadratic.signFits Ir.Fits
    decide +kernel
  simp only [decision, ite_eq_left fits, decide_eq_false h]

/-- A comparison can certify a threshold only when it actually returned a Boolean. -/
theorem decided {answer : Bool} (ha : Rep x a) (hb : Rep y b)
    (h : less_or_equal x y = ok (some answer)) :
    answer = true ↔ a.value ≤ b.value := by
  classical
  rw [less_or_equal_ok ha hb,decision] at h
  split at h
  · simp only [Result.ok.injEq, Option.some.injEq] at h
    rw [← h, decide_eq_true_iff]
  · simp only [Result.ok.injEq, reduceCtorEq] at h

/-- Two successful Rust comparisons at the half-step boundaries certify a preview
of the entire expression, including its rational offset. -/
theorem certify_preview {lo hi : math.quadratic.Quadratic} {n : ℤ} (ha : Rep x a)
    (hl : Rep lo (Ir.Quadratic.rational (d := d) (((n : ℚ) - 1 / 2) / 10 ^ 28)))
    (hh : Rep hi (Ir.Quadratic.rational (d := d) (((n : ℚ) + 1 / 2) / 10 ^ 28)))
    (lower : less_or_equal lo x = ok (some true))
    (upper : less_or_equal hi x = ok (some false)) :
    Ir.rounded a.value = (n : ℚ) / 10 ^ 28 := by
  apply Ir.Quadratic.preview ha.nonneg
  exact ⟨(Ir.Quadratic.le_iff ha.nonneg _ _).mpr ((decided hl ha lower).mp rfl),
    fun bad => Bool.false_ne_true ((decided hh ha upper).mpr
      ((Ir.Quadratic.le_iff ha.nonneg _ _).mp bad))⟩

/-- Every reduced product denotes the product of the original real values,
even when the two irrational terms cancel. -/
theorem product_value (ha : Rep x a) (hb : Rep y b) {z : math.quadratic.Quadratic}
    (h : multiply x y = ok (some z)) :
    ∃ v : Ir.Quadratic d, Rep z v ∧ v.value = a.value * b.value := by
  have hm := multiply_ok ha hb
  by_cases available : productBudget a b
  · obtain ⟨w,hw,vw⟩ := hm.1 available
    rw [h, Result.ok.injEq, Option.some.injEq] at hw
    exact ⟨a.mul b, hw.symm ▸ vw, Ir.Quadratic.mul_value ha.nonneg a b⟩
  · rw [hm.2 available] at h
    simp only [Result.ok.injEq, reduceCtorEq] at h

theorem copy_ok (x : math.quadratic.Quadratic) :
    math.quadratic.Quadratic.Insts.CoreCloneClone.clone x = ok x := by
  simp only [math.quadratic.Quadratic.Insts.CoreCloneClone.clone, rational_clone_eq, bind_ok]

variable {e : ℚ} {v : Ir.Quadratic e}

def compareBudget (a b : Ir.Quadratic d) : Prop :=
  budget (b.sub a) ∧ signBudget (b.sub a)

def squaresBudget (u : Ir.Quadratic d) (v : Ir.Quadratic e) (neg : Bool) : Prop :=
  let t := v.coefficient ^ 2 * e
  let r := Ir.Quadratic.rational (d := d) t
  Fits (v.coefficient ^ 2) ∧ Fits t ∧ productBudget u u ∧
    if neg then compareBudget r (u.mul u) else compareBudget (u.mul u) r

private theorem basis_decision (ha : Rep x a) (hb : Rep y b) :
    basis_le x y = decision (a.le b) (compareBudget a b) := by
  rw [basis_le_ok ha hb, Ir.Quadratic.le_iff ha.nonneg]
  rfl

private theorem squared_ok (ha : Rep x a) (hv : Rep y v) (neg : Bool) :
    squared_le x y neg =
      let r := Ir.Quadratic.rational (d := d) (v.coefficient ^ 2 * e)
      decision (if neg then r.le (a.mul a) else (a.mul a).le r) (squaresBudget a v neg) := by
  classical
  obtain ⟨k,hk,vk⟩ := rationals_multiply_ok hv.k hv.k
  obtain ⟨t,ht,vt⟩ := scale_ok (term vk) hv.basis
  rw [hv.k_eq, hv.basis_eq, ← sq] at vt
  simp only [squared_le,hk,ht,bind_ok,squaresBudget]
  cases t with
  | TooLarge =>
    simp only [Term,not_and] at vt
    simp [decision,show ¬(Fits (v.coefficient ^ 2) ∧ Fits (v.coefficient ^ 2 * e)) from
      fun h => vt h.1 h.2, ← and_assoc]
  | Value r =>
    obtain ⟨s,hs,vs⟩ := rational_ok vt.1 ha
    rw [vt.2.1] at vs
    simp only [hs,bind_ok,copy_ok,vt.2.2.1,vt.2.2.2,true_and]
    by_cases h : productBudget a a
    · obtain ⟨z,hz,vz⟩ := (multiply_ok ha ha).1 h
      cases neg <;> simp [hz,h,basis_decision vs vz,basis_decision vz vs]
    · simp [decision,h,(multiply_ok ha ha).2 h]

def acrossBudget (a : Ir.Quadratic d) (v : Ir.Quadratic e) : Prop :=
  let u := a.sub (Ir.Quadratic.rational v.constant)
  let zero := Ir.Quadratic.rational (d := d) 0
  budget u ∧ compareBudget u zero ∧
    if 0 ≤ v.coefficient then ¬u.le zero → squaresBudget u v false
    else u.le zero → squaresBudget u v true

private theorem across_ok (ha : Rep x a) (hv : Rep y v) :
    across x y = decision (a.leAcross v) (acrossBudget a v) := by
  classical
  obtain ⟨shift,hs,vs⟩ := rational_ok hv.c ha
  rw [hv.c_eq] at vs
  let u := a.sub (Ir.Quadratic.rational v.constant)
  let zero := Ir.Quadratic.rational (d := d) 0
  simp only [across,rational_clone_eq,hs,copy_ok,bind_ok,acrossBudget,Ir.Quadratic.leAcross]
  by_cases hu : budget u
  · obtain ⟨w,hw,vw⟩ := (subtract_ok ha vs).1 hu
    obtain ⟨neg,hn,vn⟩ := rationals_is_negative_ok hv.k.wf
    rw [hv.k_eq] at vn
    obtain ⟨z,hz,vz,ez⟩ := rationals_zero_ok
    obtain ⟨r,hr,vr⟩ := rational_ok vz vw
    rw [ez] at vr
    simp only [hw,bind_ok,hn,hz,hr,basis_decision vw vr,← show
      u = a.sub (Ir.Quadratic.rational v.constant) from rfl,← show
      zero = Ir.Quadratic.rational (d := d) 0 from rfl,hu,true_and]
    by_cases hc : compareBudget u zero
    · change Rep w u at vw
      have hsq := squared_ok vw hv neg
      cases neg <;> simp at vn <;> by_cases hp : u.le zero <;>
        simp [decision,hc,hp,vn,hsq]
    · simp [decision,hc]
  · simp [decision, (subtract_ok ha vs).2 hu, show ¬ budget
      (a.sub (Ir.Quadratic.rational v.constant)) from hu]

theorem compare_across {e : ℚ} {v : Ir.Quadratic e} (ha : Rep x a) (hv : Rep y v)
    (h : d ≠ e) :
    less_or_equal x y = decision (a.value ≤ v.value) (acrossBudget a v) := by
  obtain ⟨s, hs, he⟩ := spec_imp_exists (rationals_same_spec ha.basis.wf hv.basis.wf)
  have hn : s ≠ true := fun eq => h (ha.basis_eq.symm.trans
    ((congrArg Rational.toQ (he.mp eq)).trans hv.basis_eq))
  simp only [less_or_equal, hs, bind_ok, hn, Bool.false_eq_true, ite_false, across_ok ha hv,
    Ir.Quadratic.leAcross_iff ha.nonneg hv.nonneg]

theorem decided_any {answer : Bool} (ha : Rep x a) (hv : Rep y v)
    (h : less_or_equal x y = ok (some answer)) :
    answer = true ↔ a.value ≤ v.value := by
  classical
  by_cases sameBasis : d = e
  · subst e
    exact decided ha hv h
  rw [compare_across ha hv sameBasis,decision] at h
  split at h
  · simp only [Result.ok.injEq, Option.some.injEq] at h
    rw [← h, decide_eq_true_iff]
  · simp only [Result.ok.injEq, reduceCtorEq] at h

/-- Two decided comparisons recognize equality independently of the chosen bases. -/
theorem equal_iff {left right : Bool} (ha : Rep x a) (hv : Rep y v)
    (hl : less_or_equal x y = ok (some left)) (hr : less_or_equal y x = ok (some right)) :
    (left = true ∧ right = true) ↔ a.value = v.value := by
  rw [decided_any ha hv hl,decided_any hv ha hr,le_antisymm_iff]

private theorem conjugate_ok (ha : Rep x a) (hb : Rep y b) :
    Reduced (divide_by_conjugate x y) (a.quotient b) (a.conjugateFits b) := by
  obtain ⟨neg,hneg,valid,eq⟩ := rationals_negate_ok hb.k
  let c : math.quadratic.Quadratic := ⟨y.constant,neg,y.radicand⟩
  have hc : Rep c b.conjugate :=
    ⟨hb.basis,hb.nonneg,hb.basis_eq,hb.c,hb.c_eq,valid,eq.trans (congrArg Neg.neg hb.k_eq)⟩
  have norm := multiply_ok hb hc
  simp only [divide_by_conjugate,rational_clone_eq,copy_ok,hneg,bind_ok,Ir.Quadratic.conjugateFits]
  by_cases hn : b.productFits b.conjugate
  · obtain ⟨n,hnc,hnr⟩ := norm.1 hn
    obtain ⟨zero,hz,hzero⟩ := rationals_is_zero_ok hnr.c.wf
    have ne : Rational.toQ n.constant = b.norm := hnr.c_eq
    simp only [c] at hnc
    simp only [hnc,bind_ok,hz,hn,true_and]
    by_cases h : b.norm = 0
    · simp [Reduced,h,hzero.mpr (ne.trans h)]
    have nonzero : Rational.toQ n.constant ≠ 0 := ne ▸ h
    have no : zero ≠ true := mt hzero.mp nonzero
    simp only [no,ne_eq,h,not_false_eq_true,true_and]
    have num := multiply_ok ha hc
    by_cases hm : a.productFits b.conjugate
    · obtain ⟨m,hmul,mr⟩ := num.1 hm
      obtain ⟨u,hu,vu⟩ := rationals_divide_ok mr.c hnr.c nonzero
      obtain ⟨w,hw,vw⟩ := rationals_divide_ok mr.k hnr.c nonzero
      rw [mr.c_eq,ne] at vu
      rw [mr.k_eq,ne] at vw
      simp only [c] at hmul
      simp only [hmul,bind_ok,hu,hw,hm,true_and]
      exact combine_ok (a := a.quotient b) mr.basis mr.nonneg mr.basis_eq (term vu) (term vw)
    · have failed := num.2 hm
      simp only [c] at failed
      simp [failed,hm,Reduced]
  · have failed := norm.2 hn
    simp only [c] at failed
    simp [failed,hn,Reduced]

open Lemma.Proofs.Approximate in
theorem proportional_ok (ha : Rep x a) (hb : Rep y b) :
    (a.cancels b → ∃ q, proportional x y = ok (some q) ∧ Rational.Valid q ∧
      Rational.toQ q = a.coefficient / b.coefficient) ∧
    (¬a.cancels b → proportional x y = ok none) := by
  obtain ⟨z,hz,vz⟩ := rationals_is_zero_ok hb.k.wf
  rw [hb.k_eq] at vz
  simp only [proportional,hz,bind_ok,vz,Ir.Quadratic.cancels]
  by_cases hk : b.coefficient = 0
  · simp [hk]
  obtain ⟨r,hr,vr⟩ := rationals_divide_ok ha.k hb.k (hb.k_eq.symm ▸ hk)
  rw [ha.k_eq,hb.k_eq] at vr
  simp only [ne_eq,hk,not_false_eq_true,true_and,ite_false,hr,bind_ok]
  cases r with
  | TooLarge => simp [rational_value,show ¬Fits (a.coefficient / b.coefficient) from vr]
  | Value q =>
    obtain ⟨vq,eq,fq⟩ := vr
    obtain ⟨v,hv,vv⟩ := rationals_multiply_ok vq hb.c
    rw [eq,hb.c_eq] at vv
    simp only [rational_value,bind_ok,hv,fq,true_and]
    cases v with
    | TooLarge =>
      have ne : a.coefficient / b.coefficient * b.constant ≠ a.constant := by
        intro he
        rw [he] at vv
        exact vv ha.within.2.2.1
      simp [ne]
    | Value t =>
      obtain ⟨vt,et,-⟩ := vv
      obtain ⟨s,hs,vs⟩ := spec_imp_exists (rationals_same_spec vt.wf ha.c.wf)
      rw [Rational.eq_iff vt.wf ha.c.wf] at vs
      change s = true ↔ Rational.toQ t = Rational.toQ x.constant at vs
      rw [et,ha.c_eq] at vs
      obtain ⟨c,hc,vc⟩ := rationals_is_zero_ok hb.c.wf
      rw [hb.c_eq] at vc
      simp only [bind_ok,hs,vs,hc,vc]
      by_cases he : a.coefficient / b.coefficient * b.constant = a.constant
      · simp only [he,true_and,ite_true]
        by_cases h0 : b.constant = 0
        · obtain ⟨u,hu,vu⟩ := rationals_is_zero_ok hb.basis.wf
          rw [hb.basis_eq] at vu
          by_cases hd : d = 0
          · simp [Ir.Quadratic.value,h0,hu,vu,hd]
          have pos : 0 < d := lt_of_le_of_ne hb.nonneg (Ne.symm hd)
          have hsqrt : Real.sqrt (d : ℝ) ≠ 0 := (Real.sqrt_pos.mpr (by exact_mod_cast pos)).ne'
          simp [Ir.Quadratic.value,h0,hu,vu,hd,vq,eq,hk,hsqrt]
        obtain ⟨root,hr,vr⟩ := spec_imp_exists (square_root_classification hb.basis)
        change RootResult (Rational.toQ y.radicand) root at vr
        rw [hb.basis_eq] at vr
        simp only [h0,ite_false,hr,bind_ok]
        cases root with
        | OutsideDomain => exact absurd vr (not_lt.mpr hb.nonneg)
        | Radical p =>
          have nz := Ir.Quadratic.value_ne_irrational hk vr.2.2.2
          simp [nz,vq,eq]
        | Rational f =>
          obtain ⟨_,vf,ef⟩ := vr
          change (Rational.toQ f : ℝ) = √(d : ℝ) at ef
          have vv : Rational.Valid f := vf
          have zero : b.value = 0 ↔ -b.constant / b.coefficient = Rational.toQ f := by
            rw [← Rat.cast_inj (α := ℝ),ef,Rat.cast_div,Rat.cast_neg,
              div_eq_iff (by exact_mod_cast hk)]
            unfold Ir.Quadratic.value
            rw [mul_comm (Real.sqrt _)]
            constructor <;> intro hx <;> linarith
          obtain ⟨neg,hneg,vneg,eneg⟩ := rationals_negate_ok hb.c
          obtain ⟨ratio,hdiv,vdiv⟩ := rationals_divide_ok vneg hb.k (hb.k_eq.symm ▸ hk)
          rw [eneg,hb.c_eq,hb.k_eq] at vdiv
          simp only [hneg,bind_ok,hdiv,zero]
          cases ratio with
          | TooLarge =>
            have ne : -b.constant / b.coefficient ≠ Rational.toQ f := by
              intro e
              exact vdiv (e.symm ▸ vv.fits)
            simp [ne,vq,eq]
          | Value r =>
            obtain ⟨valid,er,_⟩ := vdiv
            obtain ⟨same,call,iff⟩ := spec_imp_exists (rationals_same_spec valid.wf vv.wf)
            rw [Rational.eq_iff valid.wf vv.wf] at iff
            change same = true ↔ Rational.toQ r = Rational.toQ f at iff
            rw [er] at iff
            by_cases h : same = true
            · simp [call,h,iff.mp h]
            · simp [call,h,mt iff.mpr h,vq,eq]
      · simp [he]

abbrev divisionBudget (a b : Ir.Quadratic d) : Prop := a.divisionFits b

theorem divide_ok (ha : Rep x a) (hb : Rep y b) :
    Reduced (divide x y) (a.divisionResult b) (divisionBudget a b) := by
  have hc := proportional_ok ha hb
  simp only [divide,same ha hb,bind_ok,ite_true,divisionBudget,Ir.Quadratic.divisionFits]
  by_cases h : a.cancels b
  · obtain ⟨q,hq,vq,eq⟩ := hc.1 h
    obtain ⟨v,hv,rep⟩ := rational_ok vq hb
    rw [eq,← h.result] at rep
    simp only [hq,bind_ok,hv]
    exact ⟨fun _ => ⟨v,rfl,rep⟩,fun hn => (hn (.inl h)).elim⟩
  · simp only [hc.2 h,bind_ok,h,false_or,Ir.Quadratic.divisionResult,ite_false]
    exact conjugate_ok ha hb

theorem divide_scaled_unit {n : ℚ} (hn : Fits n)
    (hx : Rep x ((Ir.Quadratic.rational n).mul b)) (hy : Rep y b)
    (hd : 0 < d) (hk : b.coefficient ≠ 0)
    (hb : b.constant = 0 ∨ Irrational (Real.sqrt d)) :
    ∃ z, divide x y = ok (some z) ∧ Rep z (Ir.Quadratic.rational (d := d) n) := by
  obtain ⟨hc, he⟩ := Ir.Quadratic.cancel_scaled_unit n hn b hd hk hb
  obtain ⟨z, hz, rep⟩ := (divide_ok hx hy).1 (.inl hc)
  exact ⟨z, hz, he ▸ rep⟩

theorem divide_value (ha : Rep x a) (hb : Rep y b) {z : math.quadratic.Quadratic}
    (h : divide x y = ok (some z)) :
    b.value ≠ 0 ∧ Rep z (a.divisionResult b) ∧ (a.divisionResult b).value = a.value / b.value := by
  have result := divide_ok ha hb
  by_cases fits : divisionBudget a b
  · obtain ⟨w,hw,rep⟩ := result.1 fits
    rw [h,Result.ok.injEq,Option.some.injEq] at hw
    obtain ⟨nz,correct⟩ := Ir.Quadratic.divisionFits.correct ha.nonneg fits
    exact ⟨nz,hw.symm ▸ rep,correct⟩
  · rw [result.2 fits] at h
    simp only [Result.ok.injEq,reduceCtorEq] at h

/-- The order test used at a symbolic unit definition. Exhausting the
comparison budget is distinct from a nonpositive rate. -/
theorem scale_decision (ha : Rep x a) :
    (do
      let q ← math.rationals.zero
      let z ← rational q x
      less_or_equal x z) =
    decision (a.value ≤ 0) (compareBudget a (Ir.Quadratic.rational 0)) := by
  obtain ⟨q,hq,vq,eq⟩ := rationals_zero_ok
  obtain ⟨z,hz,vz⟩ := rational_ok vq ha
  rw [eq] at vz
  simp only [hq,hz,bind_ok,less_or_equal_ok ha vz,Ir.Quadratic.rational_value,
    Rat.cast_zero,compareBudget]

theorem root_scale_decision (ha : Rep x (Ir.Quadratic.root d)) (hd : 0 < d) :
    (do
      let q ← math.rationals.zero
      let z ← rational q x
      less_or_equal x z) = ok (some false) := by
  have zero := ha.within.2.2.1
  have one := ha.within.2.2.2
  change Fits 0 at zero
  change Fits 1 at one
  have neg : Fits (-1) := by simpa [Fits] using one
  have room : compareBudget (Ir.Quadratic.root d) (Ir.Quadratic.rational 0) := by
    refine ⟨?_, Or.inr ?_⟩
    · simp [budget, Ir.Quadratic.coefficientsFit, Ir.Quadratic.sub, Ir.Quadratic.rational, Ir.Quadratic.root, zero, neg]
    · simp [Ir.Quadratic.sub, Ir.Quadratic.rational, Ir.Quadratic.root, zero, one,
        ha.within.2.1]
  rw [scale_decision ha]
  simp [decision, room, hd]

end Lemma.Link.Quadratic
