module
public import Proofs.Math.TowerSign
public import Proofs.Math.RadicalTrace
public import Proofs.Math.OrderTower
public import Proofs.Math.ApproximateElementary

@[expose] public section

open Aeneas Aeneas.Std Result WP Lemma.Proofs Lemma.Proofs.Approximate
open Lemma.Ir.RadicalOrder
open Lemma.math.radical_order

namespace Lemma.Link.RadicalOrder

/-- The product of two stored radicands can occupy twice the input width. -/
private theorem root_component {d : math.rationals.Rational} (hd : WorkNumber 2048 d)
    (pos : 0 ≤ Rational.value d) :
    ∃ r, math.quadratic.square_root d = ok r ∧
      match r with
      | .Rational q => WorkNumber 2048 q ∧ Rational.value q = component √(Rational.value d : ℝ)
      | .Radical _ => component √(Rational.value d : ℝ) = 0
      | .OutsideDomain => False := by
  obtain ⟨neg,hneg,eneg⟩ := spec_imp_exists (is_negative_spec hd.wf)
  have no : ¬ neg = true := fun h => (not_lt.mpr pos) (eneg.mp h)
  obtain ⟨a,ha,va,_,ea⟩ := spec_imp_exists (work_parts hd)
  obtain ⟨x,hx,vx⟩ := spec_imp_exists (exact_square_root_spec (va.numerator.mono (by decide)))
  obtain ⟨y,hy,vy⟩ := spec_imp_exists (exact_square_root_spec (va.denominator.mono (by decide)))
  simp only [math.quadratic.square_root,hneg,bind_ok,ite_eq_right no,ha,hx,hy]
  have mag : (Rational.value d : ℝ) = magnitude a := by
    rw [← magnitude_rat, ea, abs_of_nonneg pos]
  have zero (h : ¬ ((∃ n, n ^ 2 = Natural.value a.numerator) ∧
      ∃ m, m ^ 2 = Natural.value a.denominator)) :
      component √(Rational.value d : ℝ) = 0 := by
    apply component_root pos
    rw [mag]
    exact irrational_sqrt_of va.wf h
  cases x with
  | none => exact ⟨_,rfl,zero fun h => vx h.1⟩
  | some n =>
    cases y with
    | none => exact ⟨_,rfl,zero fun h => vy h.2⟩
    | some m =>
      obtain ⟨hn,en⟩ := vx
      obtain ⟨hm,em⟩ := vy
      have positive := va.wf.pos
      rw [← em] at positive
      have pm : 0 < Natural.value m := Nat.pos_of_ne_zero (by intro h; simp [h] at positive)
      have ln := va.numerator.le hn ((Nat.le_self_pow two_ne_zero _).trans_eq en)
      have lm := va.denominator.le hm ((Nat.le_self_pow two_ne_zero _).trans_eq em)
      obtain ⟨r,hr,vr,er⟩ := spec_imp_exists (ratio_spec false ln lm pm (by decide))
      refine ⟨.Rational r,by simp [math.quadratic.square_root_of,hr],⟨vr,?_⟩,?_⟩
      · have cop := Nat.Coprime.of_dvd_left ⟨_,en.symm.trans (sq _)⟩ va.wf.coprime
        have both := Nat.Coprime.of_dvd_right ⟨_,em.symm.trans (sq _)⟩ cop
        obtain ⟨num,den⟩ := signed_num_den false pm both
        unfold WithinLimbs
        rw [er,num,den]
        exact ⟨by simpa using ln.lt,lm.lt⟩
      · have h := sqrt_of_roots en em
        change _ = √(magnitude a) at h
        rw [er,signed_false,mag,← h,component_rat]

variable {k : ℕ} {d e : ℚ}

private theorem term {x y : math.rationals.Rational} (hx : WorkNumber k x)
    (hy : WorkNumber 2048 y) (pos : 0 ≤ Rational.value y) (room : k + 2048 ≤ 50000000) :
    ∃ r, rational_term x y = ok r ∧ WorkNumber (k + 2048) r ∧
      Rational.value r = component ((Rational.value x : ℝ) * √(Rational.value y : ℝ)) := by
  obtain ⟨z,hz,vz,ez⟩ := rationals_zero_ok
  change Rational.value z = 0 at ez
  have zero := widen (Operand.work vz) (by omega : 1024 ≤ k + 2048)
  obtain ⟨b,hb,eb⟩ := rationals_is_zero_ok hx.wf
  change b = true ↔ Rational.value x = 0 at eb
  simp only [rational_term,hb,bind_ok,component_mul]
  split
  next h => exact ⟨z,hz,zero,by rw [eb.mp h,zero_mul,ez]⟩
  obtain ⟨r,hr,vr⟩ := root_component hy pos
  rw [hr,bind_ok]
  cases r with
  | OutsideDomain => cases vr
  | Radical _ => exact ⟨z,hz,zero,by rw [vr,mul_zero,ez]⟩
  | Rational q =>
    obtain ⟨v,hv,okv,ev⟩ := hx.mul vr.1 room
    exact ⟨v,hv,okv,by rw [ev,vr.2]⟩

private theorem part_room {n : ℕ} (h : 4*k + 3*n + 3 ≤ 50000000) :
    k + (k + n) ≤ 50000000 ∧ (k + n) + (k + n) ≤ 50000000 ∧
    k + (k + n) + 1 + (k + n + (k + n) + 1) ≤ 50000000 ∧
    k + (k + n) + 1 + (k + n + (k + n) + 1) + 1 ≤ 4*k + 3*n + 3 := by
  omega

private theorem part {x : math.biquadratic.Biquadratic} (h : W2 d e k x)
    (room : 4*k + 6147 ≤ 50000000) :
    ∃ r, rational_part x = ok r ∧ WorkNumber (4*k + 6147) r ∧
      Rational.value r = component (two x) := by
  have a : 0 ≤ Rational.value x.constant.radicand := by
    change 0 ≤ Rational.toQ _; rw [h.c.eq]; exact h.c.pos
  have b : 0 ≤ Rational.value x.radicand := by
    change 0 ≤ Rational.toQ _; rw [h.eq]; exact h.pos
  obtain ⟨hlow,hhigh,hsum,hwiden⟩ := part_room (n := 2048) room
  have small : k + 2048 ≤ 50000000 := le_trans (Nat.le_add_left _ k) hlow
  obtain ⟨u,hu,vu,eu⟩ := term h.c.b (widen (Operand.work h.c.basis) (by decide)) a small
  obtain ⟨l,hl,vl,el⟩ := h.c.c.add vu hlow
  obtain ⟨v,hv,vv,ev⟩ := term h.b.c (widen (Operand.work h.basis) (by decide)) b small
  obtain ⟨y,hy,vy,ey⟩ := (Operand.work h.c.basis).mul (Operand.work h.basis) (by decide)
  obtain ⟨w,hw,vw,ew⟩ := term h.b.b vy (by rw [ey]; exact mul_nonneg a b) small
  obtain ⟨r,hr,vr,er⟩ := vv.add vw hhigh
  obtain ⟨q,hq,vq,eq⟩ := vl.add vr hsum
  refine ⟨q,?_,widen vq hwiden,?_⟩
  · simp only [rational_part,hu,hl,hv,hy,hw,hr,hq,bind_ok]
  have same := h.b.eq.trans h.c.eq.symm
  simp only [two,one,same]
  rw [eq,el,er,eu,ev,ew,ey,Rat.cast_mul,Real.sqrt_mul (by exact_mod_cast a)]
  simp only [Rational.toQ,add_mul,mul_assoc,map_add,component_rat]

private theorem lift_work {x : math.biquadratic.Biquadratic} (h : W2 d e 1024 x)
    {r : math.rationals.Rational} (v : WorkNumber 10243 r) :
    ∃ b, math.radical_order.lift r x = ok b ∧ W2 d e 10243 b ∧
      two b = (Rational.value r : ℝ) := by
  obtain ⟨z,hz,vz,ez⟩ := rationals_zero_ok
  have zero := widen (Operand.work vz) (by decide : 1024 ≤ 10243)
  refine ⟨⟨⟨r,z,x.constant.radicand⟩,⟨z,z,x.constant.radicand⟩,x.radicand⟩,?_,
    ⟨⟨v,zero,h.c.basis,h.c.eq,h.c.pos⟩,⟨zero,zero,h.c.basis,h.c.eq,h.c.pos⟩,
      h.basis,h.eq,h.pos⟩,?_⟩
  · simp only [math.radical_order.lift,math.quadratic.rational,hz,rational_clone_eq,bind_ok]
  change Rational.value z = 0 at ez
  simp [two,one,ez,Rational.toQ]

/-- The rational component is the only candidate, including for dependent bases. -/
theorem rational_remainder {x : math.biquadratic.Biquadratic} (h : W2 d e 1024 x) :
    ∃ a b c o, rational_part x = ok a ∧ Rational.Wf a ∧
      math.radical_order.lift a x = ok b ∧ second.sub x b = ok c ∧ second.sign c = ok o ∧
      (o = .Equal ↔ two x = (Rational.value a : ℝ)) ∧
      (∀ q : ℚ, two x = q → Rational.value a = q) := by
  obtain ⟨a,ha,va,ea⟩ := part h (by decide)
  obtain ⟨b,hb,vb,eb⟩ := lift_work h va
  obtain ⟨c,hc,vc,ec⟩ := h.sub vb (by decide)
  obtain ⟨o,ho,ord⟩ := w2_sign (vc.mono (by decide))
  refine ⟨a,b,c,o,ha,va.wf,hb,hc,ho,?_,?_⟩
  · rw [ec,eb] at ord
    cases o <;> simp only [OrderOf] at ord
    · exact iff_of_false (by intro h; cases h) (by linarith)
    · exact iff_of_true rfl (sub_eq_zero.mp ord)
    · exact iff_of_false (by intro h; cases h) (by linarith)
  · intro q e
    rw [ea,e,component_rat]

theorem key_value {x : math.biquadratic.Biquadratic} (h : W2 d e 1024 x) :
    ∃ a b, key x = ok (a,b) ∧ Rational.Wf a ∧ Rational.Wf b ∧
      Rational.value a = component (two x) ∧
      Rational.value b = component ((two x - component (two x)) ^ 2) := by
  obtain ⟨a,ha,va,ea⟩ := part h (by decide)
  obtain ⟨l,hl,vl,el⟩ := lift_work h va
  obtain ⟨c,hc,vc,ec⟩ := h.sub vl (by decide)
  obtain ⟨s,hs,vs,es⟩ := vc.mul vc (by decide)
  obtain ⟨b,hb,vb,eb⟩ := part vs (by decide)
  refine ⟨a,b,?_,va.wf,vb.wf,ea,?_⟩
  · simp only [key,ha,rational_clone_eq,hl,hc,hs,hb,bind_ok]
  rw [eb,es,ec,el,ea,sq]

theorem as_rational_spec {x : math.biquadratic.Biquadratic} (h : W2 d e 1024 x) :
    ∃ r, as_rational x = ok r ∧
      match r with
      | some q => Rational.Wf q ∧ (Rational.value q : ℝ) = two x
      | none => ¬ ∃ q : ℚ, (q : ℝ) = two x := by
  obtain ⟨a,b,c,o,ha,va,hb,hc,ho,ord,uniq⟩ := rational_remainder h
  have rat : (∃ q : ℚ, (q : ℝ) = two x) → o = .Equal := by
    rintro ⟨q,hq⟩
    apply ord.mpr
    rw [uniq q hq.symm]
    exact hq.symm
  simp only [as_rational,ha,rational_clone_eq,hb,hc,ho,bind_ok]
  cases o with
  | Equal => exact ⟨_,rfl,va,(ord.mp rfl).symm⟩
  | Less | Greater => exact ⟨_,rfl,fun h => by cases rat h⟩

end Lemma.Link.RadicalOrder
