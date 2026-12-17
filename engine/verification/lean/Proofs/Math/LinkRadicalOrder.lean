module
public import Proofs.Math.RadicalOrder
public import Proofs.Heap.Bind
public import Proofs.Math.Naturals

@[expose] public section

open Aeneas Aeneas.Std Result Lemma.Proofs Lemma.Ir.RadicalOrder
open Lemma.math.radical_order

namespace Lemma.Link.RadicalOrder

def Correct (r : Result math.orders.Order) (x : ℝ) : Prop :=
  ∃ o, r = ok o ∧ OrderOf x 0 o

private def ordering : math.orders.Order → Ordering
  | .Less => .lt
  | .Equal => .eq
  | .Greater => .gt

private theorem describes {x : ℝ} {a : math.orders.Order} :
    OrderOf x 0 a ↔ Describes (ordering a) x := by cases a <;> rfl

private theorem descent {x y d : ℝ} (hd : 0 ≤ d)
    {a b s : math.orders.Order}
    (hx : OrderOf x 0 a) (hy : OrderOf y 0 b) (hs : OrderOf (x*x - y*y*d) 0 s) :
    Describes (if d = 0 then ordering a else combine (ordering a) (ordering b) (ordering s))
      (x + y * √d) :=
  sign_rule hd (describes.mp hx) (describes.mp hy) (describes.mp hs)

private theorem reversed {s : math.orders.Order} {x : ℝ}
    (h : Describes (ordering s).swap x) : Correct (reverse s) x := by
  cases s <;> exact ⟨_,rfl,h⟩

private theorem direct {s : math.orders.Order} {x : ℝ}
    (h : Describes (ordering s) x) : Correct (ok s) x :=
  ⟨_,rfl,describes.mpr h⟩

theorem first_sign {v : math.quadratic.Quadratic} {x y d : ℝ} (hd : 0 ≤ d)
    (hz : math.rationals.is_zero v.radicand = ok (decide (d = 0)))
    (ha : Correct (base.sign v.constant) x)
    (hb : Correct (base.sign v.coefficient) y)
    (hs : Correct (do
      let p ← base.mul v.constant v.constant
      let q ← base.mul v.coefficient v.coefficient
      let t ← base.mul q v.radicand
      let diff ← base.sub p t
      base.sign diff) (x*x - y*y*d)) :
    Correct (first.sign v) (x + y * √d) := by
  obtain ⟨a,asign,ax⟩ := ha
  obtain ⟨b,bsign,by'⟩ := hb
  obtain ⟨s,square,ss⟩ := hs
  have result := descent hd ax by' ss
  unfold first.sign
  by_cases zero : d = 0
  · rw [ite_eq_left zero] at result
    simpa only [asign, hz, bind_ok, decide_eq_true zero, ite_true] using direct result
  rw [ite_eq_right zero] at result
  obtain ⟨p,hp,square⟩ := (HeapSpec.bind_eq_ok ..).mp square
  obtain ⟨q,hq,square⟩ := (HeapSpec.bind_eq_ok ..).mp square
  obtain ⟨t,ht,square⟩ := (HeapSpec.bind_eq_ok ..).mp square
  obtain ⟨diff,hsub,square⟩ := (HeapSpec.bind_eq_ok ..).mp square
  cases a <;> cases b <;>
    simp only [asign,hz,bind_ok,decide_eq_false zero,Bool.false_eq_true,ite_false,
      bsign,hp,hq,ht,hsub,square,ite_true]
  all_goals first | exact direct result | exact reversed result

theorem second_sign {v : math.biquadratic.Biquadratic} {x y d : ℝ} (hd : 0 ≤ d)
    (hz : math.rationals.is_zero v.radicand = ok (decide (d = 0)))
    (ha : Correct (first.sign v.constant) x)
    (hb : Correct (first.sign v.coefficient) y)
    (hs : Correct (do
      let p ← first.mul v.constant v.constant
      let q ← first.mul v.coefficient v.coefficient
      let t ← first.scale q v.radicand
      let diff ← first.sub p t
      first.sign diff) (x*x - y*y*d)) :
    Correct (second.sign v) (x + y * √d) := by
  obtain ⟨a,asign,ax⟩ := ha
  obtain ⟨b,bsign,by'⟩ := hb
  obtain ⟨s,square,ss⟩ := hs
  have result := descent hd ax by' ss
  unfold second.sign
  by_cases zero : d = 0
  · rw [ite_eq_left zero] at result
    simpa only [asign, hz, bind_ok, decide_eq_true zero, ite_true] using direct result
  rw [ite_eq_right zero] at result
  obtain ⟨p,hp,square⟩ := (HeapSpec.bind_eq_ok ..).mp square
  obtain ⟨q,hq,square⟩ := (HeapSpec.bind_eq_ok ..).mp square
  obtain ⟨t,ht,square⟩ := (HeapSpec.bind_eq_ok ..).mp square
  obtain ⟨diff,hsub,square⟩ := (HeapSpec.bind_eq_ok ..).mp square
  cases a <;> cases b <;>
    simp only [asign,hz,bind_ok,decide_eq_false zero,Bool.false_eq_true,ite_false,
      bsign,hp,hq,ht,hsub,square,ite_true]
  all_goals first | exact direct result | exact reversed result

theorem third_sign {v : Third} {x y d : ℝ} (hd : 0 ≤ d)
    (hz : math.rationals.is_zero v.radicand = ok (decide (d = 0)))
    (ha : Correct (second.sign v.constant) x)
    (hb : Correct (second.sign v.coefficient) y)
    (hs : Correct (do
      let p ← second.mul v.constant v.constant
      let q ← second.mul v.coefficient v.coefficient
      let t ← second.scale q v.radicand
      let diff ← second.sub p t
      second.sign diff) (x*x - y*y*d)) :
    Correct (third.sign v) (x + y * √d) := by
  obtain ⟨a,asign,ax⟩ := ha
  obtain ⟨b,bsign,by'⟩ := hb
  obtain ⟨s,square,ss⟩ := hs
  have result := descent hd ax by' ss
  unfold third.sign
  by_cases zero : d = 0
  · rw [ite_eq_left zero] at result
    simpa only [asign, hz, bind_ok, decide_eq_true zero, ite_true] using direct result
  rw [ite_eq_right zero] at result
  obtain ⟨p,hp,square⟩ := (HeapSpec.bind_eq_ok ..).mp square
  obtain ⟨q,hq,square⟩ := (HeapSpec.bind_eq_ok ..).mp square
  obtain ⟨t,ht,square⟩ := (HeapSpec.bind_eq_ok ..).mp square
  obtain ⟨diff,hsub,square⟩ := (HeapSpec.bind_eq_ok ..).mp square
  cases a <;> cases b <;>
    simp only [asign,hz,bind_ok,decide_eq_false zero,Bool.false_eq_true,ite_false,
      bsign,hp,hq,ht,hsub,square,ite_true]
  all_goals first | exact direct result | exact reversed result

theorem difference_sign {v : Difference} {x y d : ℝ} (hd : 0 ≤ d)
    (hz : math.rationals.is_zero v.radicand = ok (decide (d = 0)))
    (ha : Correct (third.sign v.constant) x)
    (hb : Correct (third.sign v.coefficient) y)
    (hs : Correct (do
      let p ← third.mul v.constant v.constant
      let q ← third.mul v.coefficient v.coefficient
      let t ← third.scale q v.radicand
      let diff ← third.sub p t
      third.sign diff) (x*x - y*y*d)) :
    Correct (sign v) (x + y * √d) := by
  obtain ⟨a,asign,ax⟩ := ha
  obtain ⟨b,bsign,by'⟩ := hb
  obtain ⟨s,square,ss⟩ := hs
  have result := descent hd ax by' ss
  unfold sign
  by_cases zero : d = 0
  · rw [ite_eq_left zero] at result
    simpa only [asign, hz, bind_ok, decide_eq_true zero, ite_true] using direct result
  rw [ite_eq_right zero] at result
  obtain ⟨p,hp,square⟩ := (HeapSpec.bind_eq_ok ..).mp square
  obtain ⟨q,hq,square⟩ := (HeapSpec.bind_eq_ok ..).mp square
  obtain ⟨t,ht,square⟩ := (HeapSpec.bind_eq_ok ..).mp square
  obtain ⟨diff,hsub,square⟩ := (HeapSpec.bind_eq_ok ..).mp square
  cases a <;> cases b <;>
    simp only [asign,hz,bind_ok,decide_eq_false zero,Bool.false_eq_true,ite_false,
      bsign,hp,hq,ht,hsub,square,ite_true]
  all_goals first | exact direct result | exact reversed result

end Lemma.Link.RadicalOrder
