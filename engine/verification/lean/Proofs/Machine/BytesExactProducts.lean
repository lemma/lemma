module
public import Proofs.Machine.BytesWideRatio

/-! Cross products are bounded before GCD cancellation. Keep the two operands
in their generated order, including the reciprocal on division. -/

@[expose] public section

open Aeneas Aeneas.Std Result ControlFlow Lemma.Link Lemma.Link.HeapSpec Lemma.Proofs
open Lemma.math.naturals

namespace Lemma.Machine.GlobalBytes

open Lemma.math.rationals (Rational Parts Exact Small within cross denominators)

def ProductRatio (s : Bool) (a b c d : Natural) (e : Exact) :=
  ∃ n m q, LimbBytes.ProductSpace a b n ∧ LimbBytes.ProductSpace c d m ∧
    Reduction 2048 s n m q ∧ within q = ok e

theorem productRatio {s a b c d e} (ha : LimbsWithin 1024 a) (hb : LimbsWithin 1024 b)
    (hc : LimbsWithin 1024 c) (hd : LimbsWithin 1024 d)
    (pc : 0 < Natural.value c) (pd : 0 < Natural.value d)
    (call : (do
      let n ← multiply a b
      let m ← multiply c d
      let q ← math.rationals.ratio s n m
      within q) = ok e) : ProductRatio s a b c d e := by
  obtain ⟨n,num,call⟩ := (bind_eq_ok ..).mp call
  obtain ⟨m,den,call⟩ := (bind_eq_ok ..).mp call
  obtain ⟨q,red,call⟩ := (bind_eq_ok ..).mp call
  obtain ⟨left,ln,-⟩ := sizedProduct ha hb (by decide) num
  obtain ⟨right,lm,val⟩ := sizedProduct hc hd (by decide) den
  exact ⟨n,m,q,left,right,reduction ln lm (by rw [val]; exact Nat.mul_pos pc pd) (by decide) red,call⟩

def MultiplyPath (a b : Rational) (e : Exact) :=
  math.rationals.multiply a b = ok e ∧
  match a,b with
  | .Small x,.Small y => ∃ i j n d q,
      math.rationals.magnitude_of x.numerator = ok i ∧ math.rationals.magnitude_of y.numerator = ok j ∧
      math.wide.product i j = ok n ∧ denominators x y = ok d ∧
      WideReduction ((x.numerator < 0#i128) != (y.numerator < 0#i128)) n d q ∧ within q = ok e
  | _,_ => ∃ x y, PartsRead a x ∧ PartsRead b y ∧ math.rationals.multiply_parts x y = ok e ∧
      ProductRatio (x.negative != y.negative) x.numerator y.numerator x.denominator y.denominator e

theorem multiplyPath {a b e} (ha : Operand a) (hb : Operand b)
    (call : math.rationals.multiply a b = ok e) : MultiplyPath a b e := by
  refine ⟨call,?_⟩
  cases a <;> cases b
  · obtain ⟨i,l,call⟩ := (bind_eq_ok ..).mp call
    obtain ⟨j,r,call⟩ := (bind_eq_ok ..).mp call
    obtain ⟨n,num,call⟩ := (bind_eq_ok ..).mp call
    obtain ⟨d,den,call⟩ := (bind_eq_ok ..).mp call
    obtain ⟨q,red,call⟩ := (bind_eq_ok ..).mp call
    exact ⟨i,j,n,d,q,l,r,num,den,wideReduction red,call⟩
  all_goals
    obtain ⟨x,l,call⟩ := (bind_eq_ok ..).mp call
    obtain ⟨y,r,call⟩ := (bind_eq_ok ..).mp call
    obtain ⟨left,hx⟩ := partsRead ha l
    obtain ⟨right,hy⟩ := partsRead hb r
    have red := call
    simp only [math.rationals.multiply_parts, math.rationals.product_for_order, Std.bind_assoc] at red
    exact ⟨x,y,left,right,call,productRatio hx.numerator hy.numerator hx.denominator
      hy.denominator hx.wf.pos hy.wf.pos red⟩

def DividePath (a b : Rational) (e : Exact) :=
  math.rationals.divide a b = ok e ∧
  match a,b with
  | .Small x,.Small y => ∃ n d q, cross x y = ok n ∧ cross y x = ok d ∧
      WideReduction ((x.numerator < 0#i128) != (y.numerator < 0#i128)) n d q ∧ within q = ok e
  | _,_ => ∃ x y, PartsRead a x ∧ PartsRead b y ∧ math.rationals.divide_parts x y = ok e ∧
      ProductRatio (x.negative != y.negative) x.numerator y.denominator x.denominator y.numerator e

theorem nonzeroParts {b y} (hb : Operand b) (nz : Rational.value b ≠ 0)
    (read : PartsRead b y) : 0 < Natural.value y.numerator := by
  apply Nat.pos_of_ne_zero
  intro zero
  apply nz
  rw [← read.2.1.value hb.wf]
  exact read.2.1.wf.zero_iff.mpr zero

theorem dividePath {a b e} (ha : Operand a) (hb : Operand b) (nz : Rational.value b ≠ 0)
    (call : math.rationals.divide a b = ok e) : DividePath a b e := by
  refine ⟨call,?_⟩
  cases a <;> cases b
  · obtain ⟨n,num,call⟩ := (bind_eq_ok ..).mp call
    obtain ⟨d,den,call⟩ := (bind_eq_ok ..).mp call
    obtain ⟨q,red,call⟩ := (bind_eq_ok ..).mp call
    exact ⟨n,d,q,num,den,wideReduction red,call⟩
  all_goals
    obtain ⟨x,l,call⟩ := (bind_eq_ok ..).mp call
    obtain ⟨y,r,call⟩ := (bind_eq_ok ..).mp call
    obtain ⟨left,hx⟩ := partsRead ha l
    obtain ⟨right,hy⟩ := partsRead hb r
    exact ⟨x,y,left,right,call,productRatio hx.numerator hy.denominator hx.denominator
      hy.numerator hx.wf.pos (nonzeroParts hb nz right) call⟩

end Lemma.Machine.GlobalBytes
