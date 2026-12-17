module
public import Proofs.Math.QuadraticSign
public import Proofs.Math.Biquadratic

@[expose] public section

open Aeneas Aeneas.Std Result WP Lemma.Proofs
open Lemma.math.radical_order

namespace Lemma.Link.RadicalOrder

private structure WorkQuad (v : math.quadratic.Quadratic) {d : ℚ} (a : Ir.Quadratic d)
    (k l : ℕ) : Prop where
  constant : WorkNumber k v.constant
  coefficient : WorkNumber l v.coefficient
  basis : Rational.Valid v.radicand
  c : Rational.value v.constant = a.constant
  b : Rational.value v.coefficient = a.coefficient
  eq : Rational.value v.radicand = d

variable {d e : ℚ} {u v : math.quadratic.Quadratic} {a b : Ir.Quadratic d}

private theorem first_square (h : Quadratic.Rep u a) :
    ∃ r, first.mul u u = ok r ∧ WorkQuad r (a.mul a) 5121 4097 := by
  have x := Operand.work h.c
  have y := Operand.work h.k
  obtain ⟨m,hm,vm,em⟩ := y.mul y (by decide)
  obtain ⟨p,hp,vp,ep⟩ := x.mul x (by decide)
  obtain ⟨q,hq,vq,eq⟩ := vm.mul (Operand.work h.basis) (by decide)
  obtain ⟨c,hc,vc,ec⟩ := vp.add vq (by decide)
  obtain ⟨s,hs,vs,es⟩ := x.mul y (by decide)
  obtain ⟨t,ht,vt,et⟩ := y.mul x (by decide)
  obtain ⟨k,hk,vk,ek⟩ := vs.add vt (by decide)
  have ex : Rational.value u.constant = a.constant := h.c_eq
  have ey : Rational.value u.coefficient = a.coefficient := h.k_eq
  have ed : Rational.value u.radicand = d := h.basis_eq
  refine ⟨⟨c,k,u.radicand⟩,?_,vc,vk,h.basis,?_,?_,ed⟩
  · simp only [first.mul,hm,hp,hq,hc,hs,ht,hk,rational_clone_eq,bind_ok]
  · simp only [ec,ep,eq,em,ex,ey,ed,Ir.Quadratic.mul]
  · simp only [ek,es,et,ex,ey,Ir.Quadratic.mul]

private theorem weighted_difference (x : WorkQuad u a 5121 4097)
    (y : WorkQuad v b 5121 4097) {z : math.rationals.Rational}
    (hz : Rational.Valid z) (ez : Rational.value z = e) (hd : 0 ≤ d) :
    Correct (do
      let t ← first.scale v z
      let r ← first.sub u t
      first.sign r) (a.value - b.value * (e : ℝ)) := by
  obtain ⟨m,hm,vm,em⟩ := y.constant.mul (Operand.work hz) (by decide)
  obtain ⟨n,hn,vn,en⟩ := y.coefficient.mul (Operand.work hz) (by decide)
  obtain ⟨c,hc,vc,ec⟩ := x.constant.sub vm (by decide)
  obtain ⟨k,hk,vk,ek⟩ := x.coefficient.sub vn (by decide)
  have sign := first_work (v := ⟨c,k,u.radicand⟩) vc vk x.basis (x.eq.symm ▸ hd) (by decide)
  simp only [first.scale, first.sub, hm, hn, hc, hk, rational_clone_eq, bind_ok]
  simp only [ec,ek,em,en,x.c,x.b,y.c,y.b,x.eq,ez,Rat.cast_sub,Rat.cast_mul] at sign
  convert sign using 1
  unfold Ir.Quadratic.value
  ring

theorem biquadratic_sign {v : math.biquadratic.Biquadratic} {q : Ir.Biquadratic d e}
    (h : Biquadratic.Rep v q) : Correct (second.sign v) q.value := by
  apply second_sign (by exact_mod_cast h.nonneg) _ (quadratic_sign h.c) (quadratic_sign h.k)
  · obtain ⟨p,hp,vp⟩ := first_square h.c
    obtain ⟨r,hr,vr⟩ := first_square h.k
    have H := weighted_difference vp vr h.basis (e := e) h.basis_eq h.c.nonneg
    simpa only [hp,hr,bind_ok,Ir.Quadratic.mul_value h.c.nonneg] using H
  · obtain ⟨z,hz,ez⟩ := rationals_is_zero_ok h.basis.wf
    rw [h.basis_eq] at ez
    rw [hz]
    congr 1
    apply Bool.eq_iff_iff.mpr
    simp [ez]

end Lemma.Link.RadicalOrder
