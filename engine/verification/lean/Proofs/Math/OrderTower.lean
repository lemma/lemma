module
public import Proofs.Math.QuadraticSign
public import Proofs.Math.Biquadratic

/-! Bounds on scratch rationals in the four-root comparison. A product at
each level forms two lower products and can scale one by a stored radicand.
The extra limb covers addition before reduction. -/
@[expose] public section

open Aeneas Aeneas.Std Result Lemma.Proofs
open Lemma.math.radical_order

namespace Lemma.Link.RadicalOrder

noncomputable def one (x : math.quadratic.Quadratic) : ℝ :=
  Rational.toQ x.constant + (Rational.toQ x.coefficient : ℝ) * √(Rational.toQ x.radicand : ℝ)

noncomputable def two (x : math.biquadratic.Biquadratic) : ℝ :=
  one x.constant + one x.coefficient * √(Rational.toQ x.radicand : ℝ)

noncomputable def three (x : Third) : ℝ :=
  two x.constant + two x.coefficient * √(Rational.toQ x.radicand : ℝ)

noncomputable def four (x : Difference) : ℝ :=
  three x.constant + three x.coefficient * √(Rational.toQ x.radicand : ℝ)

variable {k l : ℕ} {d e f : ℚ}

theorem widen {x : math.rationals.Rational} (h : WorkNumber k x) (le : k ≤ l) :
    WorkNumber l x := by
  have pow : Lemma.Proofs.base ^ k ≤ Lemma.Proofs.base ^ l :=
    Nat.pow_le_pow_right (by decide) le
  exact ⟨h.wf,h.size.1.trans_le pow,h.size.2.trans_le pow⟩

structure W1 (d : ℚ) (k : ℕ) (u : math.quadratic.Quadratic) : Prop where
  c : WorkNumber k u.constant
  b : WorkNumber k u.coefficient
  basis : Rational.Valid u.radicand
  eq : Rational.toQ u.radicand = d
  pos : 0 ≤ d

structure W2 (d e : ℚ) (k : ℕ) (u : math.biquadratic.Biquadratic) : Prop where
  c : W1 d k u.constant
  b : W1 d k u.coefficient
  basis : Rational.Valid u.radicand
  eq : Rational.toQ u.radicand = e
  pos : 0 ≤ e

structure W3 (d e f : ℚ) (k : ℕ) (u : Third) : Prop where
  c : W2 d e k u.constant
  b : W2 d e k u.coefficient
  basis : Rational.Valid u.radicand
  eq : Rational.toQ u.radicand = f
  pos : 0 ≤ f

private theorem product_value (x y u v : ℝ) {a : ℝ} (ha : 0 ≤ a) :
    x*u + y*v*a + (x*v + y*u)*√a = (x + y*√a)*(u + v*√a) := by
  linear_combination -y*v * Real.sq_sqrt ha

def productWidth (n : ℕ) := n + (n + 1024) + 1

private theorem product_room {n : ℕ} (h : productWidth n ≤ 50000000) :
    n ≤ 50000000 ∧ n + 1024 ≤ 50000000 ∧ n + n + 1 ≤ 50000000 ∧
    n + n + 1 ≤ productWidth n := by
  unfold productWidth at *
  omega

namespace W1
variable {x y : math.quadratic.Quadratic}

theorem mono (a : W1 d k x) (le : k ≤ l) : W1 d l x :=
  ⟨widen a.c le, widen a.b le, a.basis,a.eq,a.pos⟩

theorem add (a : W1 d k x) (b : W1 d l y)
    (room : k + l + 1 ≤ 50000000) :
    ∃ r, first.add x y = ok r ∧ W1 d (k + l + 1) r ∧
      one r = one x + one y := by
  obtain ⟨c,hc,vc,ec⟩ := a.c.add b.c (by clear * - room; omega)
  obtain ⟨r,hb,vb,eb⟩ := a.b.add b.b (by clear * - room; omega)
  refine ⟨⟨c,r,x.radicand⟩, ?_, ⟨vc,vb,a.basis,a.eq,a.pos⟩, ?_⟩
  · simp only [first.add,hc,hb,rational_clone_eq,bind_ok]
  simp only [one,a.eq,b.eq]
  simp only [ec,eb,Rational.toQ,Rat.cast_add]
  ring

theorem sub (a : W1 d k x) (b : W1 d l y)
    (room : k + l + 1 ≤ 50000000) :
    ∃ r, first.sub x y = ok r ∧ W1 d (k + l + 1) r ∧
      one r = one x - one y := by
  obtain ⟨c,hc,vc,ec⟩ := a.c.sub b.c (by clear * - room; omega)
  obtain ⟨r,hb,vb,eb⟩ := a.b.sub b.b (by clear * - room; omega)
  refine ⟨⟨c,r,x.radicand⟩, ?_, ⟨vc,vb,a.basis,a.eq,a.pos⟩, ?_⟩
  · simp only [first.sub,hc,hb,rational_clone_eq,bind_ok]
  simp only [one,a.eq,b.eq]
  simp only [ec,eb,Rational.toQ,Rat.cast_sub]
  ring

theorem scale (a : W1 d k x) {z : math.rationals.Rational} (b : Rational.Valid z)
    (room : k + 1024 ≤ 50000000) :
    ∃ r, first.scale x z = ok r ∧ W1 d (k + 1024) r ∧
      one r = one x * (Rational.toQ z : ℝ) := by
  obtain ⟨c,hc,vc,ec⟩ := a.c.mul (Operand.work b) (by clear * - room; omega)
  obtain ⟨r,hb,vb,eb⟩ := a.b.mul (Operand.work b) (by clear * - room; omega)
  refine ⟨⟨c,r,x.radicand⟩, ?_, ⟨vc,vb,a.basis,a.eq,a.pos⟩, ?_⟩
  · simp only [first.scale,hc,hb,rational_clone_eq,bind_ok]
  simp only [one,ec,eb,Rational.toQ,Rat.cast_mul]
  ring

theorem mul (a : W1 d k x) (b : W1 d l y)
    (room : productWidth (k + l) ≤ 50000000) :
    ∃ r, first.mul x y = ok r ∧ W1 d (productWidth (k + l)) r ∧
      one r = one x * one y := by
  obtain ⟨lo,scaled,sum,le⟩ := product_room room
  obtain ⟨m,hm,vm,em⟩ := a.b.mul b.b lo
  obtain ⟨p,hp,vp,ep⟩ := a.c.mul b.c lo
  obtain ⟨q,hq,vq,eq⟩ := vm.mul (Operand.work a.basis) scaled
  obtain ⟨c,hc,vc,ec⟩ := vp.add vq (Nat.le_of_succ_le room)
  obtain ⟨s,hs,vs,es⟩ := a.c.mul b.b lo
  obtain ⟨t,ht,vt,et⟩ := a.b.mul b.c lo
  obtain ⟨r,hr,vr,er⟩ := vs.add vt (Nat.le_of_succ_le sum)
  refine ⟨⟨c,r,x.radicand⟩, ?_,
    ⟨vc,widen vr le,a.basis,a.eq,a.pos⟩, ?_⟩
  · simp only [first.mul,hm,hp,hq,hc,hs,ht,hr,rational_clone_eq,bind_ok]
  have same := b.eq.trans a.eq.symm
  have pos : 0 ≤ (Rational.toQ x.radicand : ℝ) := by rw [a.eq]; exact_mod_cast a.pos
  simp only [one,same]
  simp only [ec,er,ep,eq,em,es,et,Rational.toQ,Rat.cast_add,Rat.cast_mul]
  exact product_value _ _ _ _ pos

end W1

namespace W2
variable {x y : math.biquadratic.Biquadratic}

theorem mono (a : W2 d e k x) (le : k ≤ l) : W2 d e l x :=
  ⟨W1.mono a.c le, W1.mono a.b le, a.basis,a.eq,a.pos⟩

theorem add (a : W2 d e k x) (b : W2 d e l y)
    (room : k + l + 1 ≤ 50000000) :
    ∃ r, second.add x y = ok r ∧ W2 d e (k + l + 1) r ∧
      two r = two x + two y := by
  obtain ⟨c,hc,vc,ec⟩ := a.c.add b.c (by clear * - room; omega)
  obtain ⟨r,hb,vb,eb⟩ := a.b.add b.b (by clear * - room; omega)
  refine ⟨⟨c,r,x.radicand⟩, ?_, ⟨vc,vb,a.basis,a.eq,a.pos⟩, ?_⟩
  · simp only [second.add,hc,hb,rational_clone_eq,bind_ok]
  simp only [two,ec,eb,a.eq,b.eq]
  ring

theorem sub (a : W2 d e k x) (b : W2 d e l y)
    (room : k + l + 1 ≤ 50000000) :
    ∃ r, second.sub x y = ok r ∧ W2 d e (k + l + 1) r ∧
      two r = two x - two y := by
  obtain ⟨c,hc,vc,ec⟩ := a.c.sub b.c (by clear * - room; omega)
  obtain ⟨r,hb,vb,eb⟩ := a.b.sub b.b (by clear * - room; omega)
  refine ⟨⟨c,r,x.radicand⟩, ?_, ⟨vc,vb,a.basis,a.eq,a.pos⟩, ?_⟩
  · simp only [second.sub,hc,hb,rational_clone_eq,bind_ok]
  simp only [two,ec,eb,a.eq,b.eq]
  ring

theorem scale (a : W2 d e k x) {z : math.rationals.Rational} (b : Rational.Valid z)
    (room : k + 1024 ≤ 50000000) :
    ∃ r, second.scale x z = ok r ∧ W2 d e (k + 1024) r ∧
      two r = two x * (Rational.toQ z : ℝ) := by
  obtain ⟨c,hc,vc,ec⟩ := a.c.scale b (by clear * - room; omega)
  obtain ⟨r,hb,vb,eb⟩ := a.b.scale b (by clear * - room; omega)
  refine ⟨⟨c,r,x.radicand⟩, ?_, ⟨vc,vb,a.basis,a.eq,a.pos⟩, ?_⟩
  · simp only [second.scale,hc,hb,rational_clone_eq,bind_ok]
  simp only [two,ec,eb]
  ring

theorem mul (a : W2 d e k x) (b : W2 d e l y)
    (room : productWidth (productWidth (k + l)) ≤ 50000000) :
    ∃ r, second.mul x y = ok r ∧ W2 d e (productWidth (productWidth (k + l))) r ∧
      two r = two x * two y := by
  obtain ⟨lo,scaled,sum,le⟩ := product_room room
  obtain ⟨m,hm,vm,em⟩ := a.b.mul b.b lo
  obtain ⟨p,hp,vp,ep⟩ := a.c.mul b.c lo
  obtain ⟨q,hq,vq,eq⟩ := vm.scale a.basis scaled
  obtain ⟨c,hc,vc,ec⟩ := vp.add vq room
  obtain ⟨s,hs,vs,es⟩ := a.c.mul b.b lo
  obtain ⟨t,ht,vt,et⟩ := a.b.mul b.c lo
  obtain ⟨r,hr,vr,er⟩ := vs.add vt sum
  refine ⟨⟨c,r,x.radicand⟩, ?_,
    ⟨vc,W1.mono vr le,a.basis,a.eq,a.pos⟩, ?_⟩
  · simp only [second.mul,hm,hp,hq,hc,hs,ht,hr,rational_clone_eq,bind_ok]
  have same := b.eq.trans a.eq.symm
  have pos : 0 ≤ (Rational.toQ x.radicand : ℝ) := by rw [a.eq]; exact_mod_cast a.pos
  simp only [two,same,ec,er,ep,eq,em,es,et]
  exact product_value _ _ _ _ pos

end W2

namespace W3
variable {x y : Third}

theorem mono (a : W3 d e f k x) (le : k ≤ l) : W3 d e f l x :=
  ⟨W2.mono a.c le, W2.mono a.b le, a.basis,a.eq,a.pos⟩

theorem sub (a : W3 d e f k x) (b : W3 d e f l y)
    (room : k + l + 1 ≤ 50000000) :
    ∃ r, third.sub x y = ok r ∧ W3 d e f (k + l + 1) r ∧
      three r = three x - three y := by
  obtain ⟨c,hc,vc,ec⟩ := a.c.sub b.c (by clear * - room; omega)
  obtain ⟨r,hb,vb,eb⟩ := a.b.sub b.b (by clear * - room; omega)
  refine ⟨⟨c,r,x.radicand⟩, ?_, ⟨vc,vb,a.basis,a.eq,a.pos⟩, ?_⟩
  · simp only [third.sub,hc,hb,rational_clone_eq,bind_ok]
  simp only [three,ec,eb,a.eq,b.eq]
  ring

theorem scale (a : W3 d e f k x) {z : math.rationals.Rational} (b : Rational.Valid z)
    (room : k + 1024 ≤ 50000000) :
    ∃ r, third.scale x z = ok r ∧ W3 d e f (k + 1024) r ∧
      three r = three x * (Rational.toQ z : ℝ) := by
  obtain ⟨c,hc,vc,ec⟩ := a.c.scale b (by clear * - room; omega)
  obtain ⟨r,hb,vb,eb⟩ := a.b.scale b (by clear * - room; omega)
  refine ⟨⟨c,r,x.radicand⟩, ?_, ⟨vc,vb,a.basis,a.eq,a.pos⟩, ?_⟩
  · simp only [third.scale,hc,hb,rational_clone_eq,bind_ok]
  simp only [three,ec,eb]
  ring

theorem mul (a : W3 d e f k x) (b : W3 d e f l y)
    (room : productWidth (productWidth (productWidth (k + l))) ≤ 50000000) :
    ∃ r, third.mul x y = ok r ∧ W3 d e f (productWidth (productWidth (productWidth (k + l)))) r ∧
      three r = three x * three y := by
  obtain ⟨lo,scaled,sum,le⟩ := product_room room
  obtain ⟨m,hm,vm,em⟩ := a.b.mul b.b lo
  obtain ⟨p,hp,vp,ep⟩ := a.c.mul b.c lo
  obtain ⟨q,hq,vq,eq⟩ := vm.scale a.basis scaled
  obtain ⟨c,hc,vc,ec⟩ := vp.add vq room
  obtain ⟨s,hs,vs,es⟩ := a.c.mul b.b lo
  obtain ⟨t,ht,vt,et⟩ := a.b.mul b.c lo
  obtain ⟨r,hr,vr,er⟩ := vs.add vt sum
  refine ⟨⟨c,r,x.radicand⟩, ?_,
    ⟨vc,W2.mono vr le,a.basis,a.eq,a.pos⟩, ?_⟩
  · simp only [third.mul,hm,hp,hq,hc,hs,ht,hr,rational_clone_eq,bind_ok]
  have same := b.eq.trans a.eq.symm
  have pos : 0 ≤ (Rational.toQ x.radicand : ℝ) := by rw [a.eq]; exact_mod_cast a.pos
  simp only [three,same,ec,er,ep,eq,em,es,et]
  exact product_value _ _ _ _ pos

end W3
end Lemma.Link.RadicalOrder
