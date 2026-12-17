module
public import Specification.Ir.Biquadratic
public import Proofs.Math.LinkQuadratic

/-! The two-root product uses the single-root operations for every coefficient.
An intermediate outside the exact limit prevents reduction. -/

@[expose] public section

namespace Lemma.Ir.Biquadratic

variable {d e : ℚ}

theorem pair_value (x : Quadratic d) (y : Quadratic e) (sub : Bool) :
    (pair x y sub).value = if sub then x.value - y.value else x.value + y.value := by
  cases sub <;>
    simp [pair,value,Quadratic.add_value,Quadratic.sub_value] <;>
    unfold Quadratic.value <;> ring

theorem mul_value (hd : 0 ≤ d) (he : 0 ≤ e) (x y : Biquadratic d e) :
    (x.mul y).value = x.value * y.value := by
  simp only [value,mul,Quadratic.add_value,Quadratic.mul_value hd,Quadratic.rational_value]
  linear_combination - (x.coefficient.value * y.coefficient.value) *
    Real.sq_sqrt (show (0 : ℝ) ≤ e by exact_mod_cast he)

theorem reduce_value {x : Biquadratic d e} (h : x.dropsSecond) :
    x.constant.value = x.value := by
  rcases h with hz|⟨hc,hk⟩
  · simp [value,hz]
  · simp [value,Quadratic.value,hc,hk]

end Lemma.Ir.Biquadratic

open Aeneas Aeneas.Std Result WP Lemma.Proofs
open Lemma.math.biquadratic

namespace Lemma.Link.Biquadratic

variable {d e : ℚ} {x y : math.biquadratic.Biquadratic} {a b : Ir.Biquadratic d e}

structure Rep (x : math.biquadratic.Biquadratic) (a : Ir.Biquadratic d e) : Prop where
  basis : Rational.Valid x.radicand
  nonneg : 0 ≤ e
  basis_eq : Rational.toQ x.radicand = e
  c : Quadratic.Rep x.constant a.constant
  k : Quadratic.Rep x.coefficient a.coefficient

theorem parts_ok (hx : Rep x a) :
    ∃ c k r, parts x = ok (c,k,r) ∧ Quadratic.Rep c a.constant ∧
      Quadratic.Rep k a.coefficient ∧ Rational.Valid r ∧ Rational.toQ r = e :=
  ⟨_,_,_,rfl,hx.c,hx.k,hx.basis,hx.basis_eq⟩

def Reduced (call : Result (Option math.biquadratic.Biquadratic))
    (v : Ir.Biquadratic d e) (p : Prop) : Prop :=
  (p → ∃ z, call = ok (some z) ∧ Rep z v) ∧ (¬p → call = ok none)

theorem pair_ok {r s : math.quadratic.Quadratic} {u : Ir.Quadratic d} {v : Ir.Quadratic e}
    (hu : Quadratic.Rep r u) (hv : Quadratic.Rep s v) (sub : Bool) :
    Reduced (pair r s sub) (Ir.Biquadratic.pair u v sub)
      (Quadratic.budget (Ir.Biquadratic.pair u v sub).constant) := by
  obtain ⟨off,ho,vo⟩ := Quadratic.rational_ok hv.c hu
  rw [hv.c_eq] at vo
  obtain ⟨k,hk,vk,ek⟩ := rationals_negate_ok hv.k
  rw [hv.k_eq] at ek
  simp only [pair,rational_clone_eq,bind_ok,ho,Quadratic.copy_ok,math.quadratic.radicand]
  cases sub
  · have op := Quadratic.add_ok hu vo
    constructor
    · intro fits
      obtain ⟨c,hc,vc⟩ := op.1 fits
      obtain ⟨t,ht,vt⟩ := Quadratic.rational_ok hv.k vc
      rw [hv.k_eq] at vt
      exact ⟨⟨c,t,s.radicand⟩,by simp [hc,ht],hv.basis,hv.nonneg,hv.basis_eq,vc,vt⟩
    · intro bad
      simp [op.2 bad]
  · have op := Quadratic.subtract_ok hu vo
    constructor
    · intro fits
      obtain ⟨c,hc,vc⟩ := op.1 fits
      obtain ⟨t,ht,vt⟩ := Quadratic.rational_ok vk vc
      rw [ek] at vt
      exact ⟨⟨c,t,s.radicand⟩,by simp [hc,hk,ht],hv.basis,hv.nonneg,hv.basis_eq,vc,vt⟩
    · intro bad
      simp [op.2 bad]

private def Stored (u : Ir.Quadratic d) (p : Prop) : Option math.quadratic.Quadratic → Prop
  | none => ¬p
  | some z => p ∧ Quadratic.Rep z u

private theorem store {u : Ir.Quadratic d} {p : Prop} {call}
    (h : Quadratic.Reduced call u p) :
    ∃ o, call = ok o ∧ Stored u p o := by
  by_cases hp : p
  · obtain ⟨z,hz,vz⟩ := h.1 hp
    exact ⟨some z,hz,hp,vz⟩
  · exact ⟨none,h.2 hp,hp⟩

private theorem sum_ok {u v : Ir.Quadratic d} {p q : Prop} {r s}
    (hu : Stored u p r) (hv : Stored v q s) :
    ∃ o, sum r s = ok o ∧ Stored (u.add v) (p ∧ q ∧ Quadratic.budget (u.add v)) o := by
  cases r <;> cases s <;> simp only [Stored] at hu hv
  · exact ⟨none,rfl,fun h => hu h.1⟩
  · exact ⟨none,rfl,fun h => hu h.1⟩
  · exact ⟨none,rfl,fun h => hv h.2.1⟩
  · obtain ⟨o,ho,vo⟩ := store (Quadratic.add_ok hu.2 hv.2)
    refine ⟨o,ho,?_⟩
    cases o <;> simpa [Stored,hu.1,hv.1] using vo

private theorem scale_ok {u : Ir.Quadratic d} {p : Prop} {r} (hu : Stored u p r)
    {t : math.rationals.Rational} (ht : Rational.Valid t) (et : Rational.toQ t = e) :
    ∃ o, scale r t = ok o ∧ Stored (u.mul (Ir.Quadratic.rational e))
      (p ∧ Quadratic.productBudget u (Ir.Quadratic.rational e)) o := by
  cases r <;> simp only [Stored] at hu
  · exact ⟨none,rfl,fun h => hu h.1⟩
  · obtain ⟨f,hf,vf⟩ := Quadratic.rational_ok ht hu.2
    rw [et] at vf
    obtain ⟨o,ho,vo⟩ := store (Quadratic.multiply_ok hu.2 vf)
    refine ⟨o,by simp [scale,rational_clone_eq,hf,ho],?_⟩
    cases o <;> simpa [Stored,hu.1] using vo

abbrev productBudget (a b : Ir.Biquadratic d e) : Prop := a.productFits b

theorem multiply_ok (ha : Rep x a) (hb : Rep y b) :
    Reduced (multiply x y) (a.mul b) (productBudget a b) := by
  obtain ⟨s,hs,vs⟩ := spec_imp_exists (rationals_same_spec ha.basis.wf hb.basis.wf)
  have he := vs.mpr ((Rational.eq_iff ha.basis.wf hb.basis.wf).mpr
    (ha.basis_eq.trans hb.basis_eq.symm))
  obtain ⟨cc,hcc,vcc⟩ := store (Quadratic.multiply_ok ha.c hb.c)
  obtain ⟨kk,hkk,vkk⟩ := store (Quadratic.multiply_ok ha.k hb.k)
  obtain ⟨t,ht,vt⟩ := scale_ok vkk ha.basis ha.basis_eq
  obtain ⟨c,hc,vc⟩ := sum_ok vcc vt
  obtain ⟨ck,hck,vck⟩ := store (Quadratic.multiply_ok ha.c hb.k)
  obtain ⟨kc,hkc,vkc⟩ := store (Quadratic.multiply_ok ha.k hb.c)
  obtain ⟨k,hk,vk⟩ := sum_ok vck vkc
  simp only [multiply,hs,he,ite_true,bind_ok,Quadratic.copy_ok,hcc,hkk,ht,hc,hck,hkc,hk,
    rational_clone_eq]
  cases c <;> cases k <;> simp only [Stored] at vc vk
  · exact ⟨fun h => (vc h.1).elim,fun _ => rfl⟩
  · exact ⟨fun h => (vc h.1).elim,fun _ => rfl⟩
  · exact ⟨fun h => (vk h.2).elim,fun _ => rfl⟩
  · exact ⟨fun _ => ⟨_,rfl,ha.basis,ha.nonneg,ha.basis_eq,vc.2,vk.2⟩,
      fun h => (h ⟨vc.1,vk.1⟩).elim⟩

theorem reduce_ok (ha : Rep x a) :
    Quadratic.Reduced (reduce x) a.constant a.dropsSecond := by
  obtain ⟨r,hr,vr⟩ := rationals_is_zero_ok ha.basis.wf
  obtain ⟨c,hc,vc⟩ := rationals_is_zero_ok ha.k.c.wf
  obtain ⟨k,hk,vk⟩ := rationals_is_zero_ok ha.k.k.wf
  rw [ha.basis_eq] at vr
  rw [ha.k.c_eq] at vc
  rw [ha.k.k_eq] at vk
  simp only [reduce,hr,hc,hk,bind_ok,vr,vc,vk,Ir.Biquadratic.dropsSecond]
  split_ifs <;> simp [Quadratic.Reduced, *, ha.c]

theorem reduce_preserves {z : math.quadratic.Quadratic} (ha : Rep x a)
    (hz : reduce x = ok (some z)) :
    Quadratic.Rep z a.constant ∧ a.constant.value = a.value := by
  by_cases drop : a.dropsSecond
  · obtain ⟨t,ht,vt⟩ := (reduce_ok ha).1 drop
    rw [hz,Result.ok.injEq,Option.some.injEq] at ht
    exact ⟨ht.symm ▸ vt, Ir.Biquadratic.reduce_value drop⟩
  · simp only [(reduce_ok ha).2 drop,Result.ok.injEq,reduceCtorEq] at hz

/-- Both mixed intermediates are represented exactly. The final reduction
succeeds precisely when the difference of the radicands fits. -/
theorem conjugates {r s : math.quadratic.Quadratic}
    (hd : Quadratic.Rep r (Ir.Quadratic.root d)) (he : Quadratic.Rep s (Ir.Quadratic.root e)) :
    ∃ plus minus, pair r s false = ok (some plus) ∧ pair r s true = ok (some minus) ∧
      (Ir.Fits (d-e) → ∃ p z, multiply plus minus = ok (some p) ∧ reduce p = ok (some z) ∧
        Quadratic.Rep z (Ir.Quadratic.rational (d := d) (d-e))) ∧
      (¬Ir.Fits (d-e) → multiply plus minus = ok none) := by
  have zero := hd.within.2.2.1
  have one := hd.within.2.2.2
  change Ir.Fits 0 at zero
  change Ir.Fits 1 at one
  have fd := hd.within.2.1
  have fe := he.within.2.1
  have neg (q : ℚ) : Ir.Fits (-q) ↔ Ir.Fits q := by
    rw [← inLimit_iff_fits, ← inLimit_iff_fits, fits_neg]
  obtain ⟨plus,hp,vp⟩ := (pair_ok hd he false).1 (by
    simp [Quadratic.budget,Ir.Quadratic.coefficientsFit,Ir.Biquadratic.pair,Ir.Quadratic.root,Ir.Quadratic.add,
      Ir.Quadratic.rational,zero,one])
  obtain ⟨minus,hm,vm⟩ := (pair_ok hd he true).1 (by
    simp [Quadratic.budget,Ir.Quadratic.coefficientsFit,Ir.Biquadratic.pair,Ir.Quadratic.root,Ir.Quadratic.sub,
      Ir.Quadratic.rational,zero,one])
  have prod := multiply_ok vp vm
  simp [productBudget,Ir.Biquadratic.productFits,Ir.Quadratic.productFits,Ir.Quadratic.coefficientsFit,Ir.Biquadratic.mul,
    Ir.Biquadratic.pair,Ir.Quadratic.root,Ir.Quadratic.add,Ir.Quadratic.sub,
    Ir.Quadratic.mul,Ir.Quadratic.rational,zero,one,fd,fe,neg,sub_eq_add_neg] at prod
  rw [sub_eq_add_neg]
  refine ⟨plus,minus,hp,hm,?_,prod.2⟩
  intro fits
  obtain ⟨p,h,v⟩ := prod.1 fits
  obtain ⟨z,hz,vz⟩ := (reduce_ok v).1 (by simp [Ir.Biquadratic.dropsSecond])
  exact ⟨p,z,h,hz,vz⟩

theorem different_bases {f g : ℚ} {v : Ir.Biquadratic f g} (ha : Rep x a) (hv : Rep y v)
    (diff : d ≠ f ∨ e ≠ g) : multiply x y = ok none := by
  obtain ⟨s,hs,vs⟩ := spec_imp_exists (rationals_same_spec ha.basis.wf hv.basis.wf)
  by_cases eq : s = true
  · have eg := ha.basis_eq.symm.trans ((congrArg Rational.toQ (vs.mp eq)).trans hv.basis_eq)
    have df := diff.resolve_right (not_not.mpr eg)
    simp only [multiply,hs,eq,bind_ok,ite_true,Quadratic.copy_ok,
      (Quadratic.different_bases ha.c hv.c df).2.2,
      (Quadratic.different_bases ha.k hv.k df).2.2,
      (Quadratic.different_bases ha.c hv.k df).2.2,
      (Quadratic.different_bases ha.k hv.c df).2.2,scale,sum]
  · simp [multiply,hs,eq]

theorem square_sum_two_three {r s : math.quadratic.Quadratic}
    (hd : Quadratic.Rep r (Ir.Quadratic.root 2)) (he : Quadratic.Rep s (Ir.Quadratic.root 3)) :
    ∃ plus p, pair r s false = ok (some plus) ∧ multiply plus plus = ok (some p) ∧
      Rep p (⟨⟨5,0⟩,⟨0,2⟩⟩ : Ir.Biquadratic 2 3) ∧ reduce p = ok none := by
  obtain ⟨plus,hp,vp⟩ := (pair_ok hd he false).1 (by unfold Quadratic.budget Ir.Quadratic.coefficientsFit Ir.Fits; decide +kernel)
  obtain ⟨p,h,v⟩ := (multiply_ok vp vp).1 (by
    unfold productBudget Ir.Biquadratic.productFits Ir.Quadratic.productFits Ir.Quadratic.coefficientsFit Ir.Fits
    repeat' apply And.intro
    all_goals decide +kernel)
  norm_num [Ir.Biquadratic.mul,Ir.Biquadratic.pair,Ir.Quadratic.add,Ir.Quadratic.mul,
    Ir.Quadratic.root,Ir.Quadratic.rational] at v
  exact ⟨plus,p,hp,h,v,(reduce_ok v).2 (by norm_num [Ir.Biquadratic.dropsSecond])⟩

end Lemma.Link.Biquadratic
