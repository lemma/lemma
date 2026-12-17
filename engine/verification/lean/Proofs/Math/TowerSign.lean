module
public import Proofs.Math.OrderTower

@[expose] public section
open Aeneas Aeneas.Std Result Lemma.Proofs
open Lemma.math.radical_order

namespace Lemma.Link.RadicalOrder

variable {d e f : ℚ}

private theorem zero_test {q : math.rationals.Rational} (h : Rational.Valid q) :
    math.rationals.is_zero q = ok (decide ((Rational.toQ q : ℝ) = 0)) := by
  obtain ⟨z,hz,ez⟩ := rationals_is_zero_ok h.wf
  rw [hz]
  congr 1
  apply Bool.eq_iff_iff.mpr
  simpa [Rational.toQ] using ez

private theorem w1_sign {x : math.quadratic.Quadratic} (h : W1 d 10421179 x) :
    Correct (first.sign x) (one x) :=
  first_work h.c h.b h.basis (by change 0 ≤ Rational.toQ _; rw [h.eq]; exact h.pos) (by decide)

theorem w2_sign {x : math.biquadratic.Biquadratic} (h : W2 d e 1302263 x) :
    Correct (second.sign x) (two x) := by
  have pos : 0 ≤ (Rational.toQ x.radicand : ℝ) := by rw [h.eq]; exact_mod_cast h.pos
  apply second_sign pos (zero_test h.basis)
    (w1_sign (h.c.mono (by decide))) (w1_sign (h.b.mono (by decide)))
  obtain ⟨p,hp,vp,ep⟩ := h.c.mul h.c (by decide)
  obtain ⟨q,hq,vq,eq⟩ := h.b.mul h.b (by decide)
  obtain ⟨t,ht,vt,et⟩ := vq.scale h.basis (by decide)
  obtain ⟨r,hr,vr,er⟩ := vp.sub vt (by decide)
  simp only [hp,hq,ht,hr,bind_ok,← ep,← eq,← et,← er]
  exact w1_sign vr

private theorem w3_sign {x : Third} (h : W3 d e f 80943 x) :
    Correct (third.sign x) (three x) := by
  have pos : 0 ≤ (Rational.toQ x.radicand : ℝ) := by rw [h.eq]; exact_mod_cast h.pos
  apply third_sign pos (zero_test h.basis)
    (w2_sign (h.c.mono (by decide))) (w2_sign (h.b.mono (by decide)))
  obtain ⟨p,hp,vp,ep⟩ := h.c.mul h.c (by decide)
  obtain ⟨q,hq,vq,eq⟩ := h.b.mul h.b (by decide)
  obtain ⟨t,ht,vt,et⟩ := vq.scale h.basis (by decide)
  obtain ⟨r,hr,vr,er⟩ := vp.sub vt (by decide)
  simp only [hp,hq,ht,hr,bind_ok,← ep,← eq,← et,← er]
  exact w2_sign vr

theorem four_sign {x : Difference} (c : W3 d e f 2049 x.constant)
    (b : W3 d e f 2049 x.coefficient) (h : Rational.Valid x.radicand)
    (pos : 0 ≤ Rational.toQ x.radicand) : Correct (sign x) (four x) := by
  apply difference_sign (by exact_mod_cast pos : 0 ≤ (Rational.toQ x.radicand : ℝ))
    (zero_test h) (w3_sign (c.mono (by decide))) (w3_sign (b.mono (by decide)))
  obtain ⟨p,hp,vp,ep⟩ := c.mul c (by decide)
  obtain ⟨q,hq,vq,eq⟩ := b.mul b (by decide)
  obtain ⟨t,ht,vt,et⟩ := vq.scale h (by decide)
  obtain ⟨r,hr,vr,er⟩ := vp.sub vt (by decide)
  simp only [hp,hq,ht,hr,bind_ok,← ep,← eq,← et,← er]
  exact w3_sign vr

end Lemma.Link.RadicalOrder
