module
public import Proofs.Math.TowerSign
public import Proofs.Math.Biquadratic

/-! Interpretation of the difference constructed by the Rust comparator. -/
@[expose] public section

open Aeneas Aeneas.Std Result WP Lemma.Proofs
open Lemma.math.radical_order

namespace Lemma.Link.RadicalOrder

variable {d e f g : ℚ} {x y : math.biquadratic.Biquadratic}
  {a : Ir.Biquadratic d e} {b : Ir.Biquadratic f g}

private theorem quad_work {u : math.quadratic.Quadratic} {r : Ir.Quadratic d}
    (h : Quadratic.Rep u r) : W1 d 1024 u ∧ one u = r.value :=
  ⟨⟨Operand.work h.c,Operand.work h.k,h.basis,h.basis_eq,h.nonneg⟩,
    by simp only [one,h.c_eq,h.k_eq,h.basis_eq,Ir.Quadratic.value]⟩

theorem pair_work (h : Biquadratic.Rep x a) : W2 d e 1024 x ∧ two x = a.value :=
  ⟨⟨(quad_work h.c).1,(quad_work h.k).1,h.basis,h.basis_eq,h.nonneg⟩,
    by simp only [two,(quad_work h.c).2,(quad_work h.k).2,h.basis_eq,Ir.Biquadratic.value]⟩

private theorem lifted {q : math.rationals.Rational} (hq : Rational.Valid q)
    (hx : Biquadratic.Rep x a) :
    ∃ w, math.radical_order.lift q x = ok w ∧
      Biquadratic.Rep w (⟨.rational (Rational.toQ q), .rational 0⟩ : Ir.Biquadratic d e) ∧
      two w = (Rational.toQ q : ℝ) := by
  obtain ⟨z,hz,vz,ez⟩ := rationals_zero_ok
  obtain ⟨i,hi,vi⟩ := Quadratic.rational_ok hq hx.c
  obtain ⟨j,hj,vj⟩ := Quadratic.rational_ok vz hx.c
  rw [ez] at vj
  refine ⟨⟨i,j,x.radicand⟩, ?_, ⟨hx.basis,hx.nonneg,hx.basis_eq,vi,vj⟩, ?_⟩
  · simp only [math.radical_order.lift, hi, hz, hj, rational_clone_eq, bind_ok]
  simp [two, one, vi.c_eq, vi.k_eq, vj.c_eq, vj.k_eq, Ir.Quadratic.rational]

private theorem subtract_value {u : math.quadratic.Quadratic} {r : Ir.Quadratic f}
    (hx : Biquadratic.Rep x a) (hu : Quadratic.Rep u r) :
    ∃ z, math.radical_order.subtract x u = ok z ∧ W3 d e f 2049 z ∧
      three z = a.value - r.value := by
  obtain ⟨i,hi,vi,-⟩ := lifted hu.c hx
  obtain ⟨vx,ex⟩ := pair_work hx
  obtain ⟨vj,ei⟩ := pair_work vi
  obtain ⟨j,hj,wj,ej⟩ := vx.sub vj (by decide)
  rw [ex,ei] at ej
  obtain ⟨k,hk,vk,ek⟩ := rationals_negate_ok hu.k
  obtain ⟨m,hm,vm,em⟩ := lifted vk hx
  refine ⟨⟨j,m,u.radicand⟩, ?_,
    ⟨wj,(pair_work vm).1.mono (by decide),hu.basis,hu.basis_eq,hu.nonneg⟩, ?_⟩
  · simp only [math.radical_order.subtract, rational_clone_eq, hi, hj, hk, hm, bind_ok]
  simp [three, ej, em, ek, hu.c_eq, hu.k_eq, hu.basis_eq, Ir.Biquadratic.value,
    Ir.Quadratic.value, Ir.Quadratic.rational]
  ring

/-- Each operand may use its own pair of roots. No root independence or
comparison budget for a stored result is required to form the difference. -/
theorem compare_difference (hx : Biquadratic.Rep x a) (hy : Biquadratic.Rep y b) :
    ∃ w, math.radical_order.compare x y = math.radical_order.sign w ∧
      four w = a.value - b.value ∧ Correct (sign w) (four w) := by
  obtain ⟨i,hi,wi,ei⟩ := subtract_value hx hy.c
  obtain ⟨z,hz,vz,ez⟩ := rationals_zero_ok
  obtain ⟨j,hj,vj,-⟩ := lifted vz hx
  obtain ⟨k,hk,wk,ek⟩ := subtract_value vj hy.k
  refine ⟨⟨i,k,y.radicand⟩, ?_, ?_,
    four_sign wi wk hy.basis (by rw [hy.basis_eq]; exact hy.nonneg)⟩
  · simp only [math.radical_order.compare, hi, hz, hj, hk, rational_clone_eq, bind_ok]
  simp [four, ei, ek, hy.basis_eq, ez, Ir.Biquadratic.value, Ir.Quadratic.rational,
    Ir.Quadratic.value]
  ring

end Lemma.Link.RadicalOrder
