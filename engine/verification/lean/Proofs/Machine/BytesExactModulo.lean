module
public import Proofs.Machine.BytesExactProducts
public import Proofs.Math.RationalsPower

/-! Floored remainder only copies and subtracts for a nonzero remainder
with opposite signs. The product used for division may be twice the input size. -/

@[expose] public section

open Aeneas Aeneas.Std Result ControlFlow Lemma.Link Lemma.Link.HeapSpec Lemma.Proofs
open Lemma.math.naturals

namespace Lemma.Machine.GlobalBytes

open Lemma.math.rationals (Rational Parts Exact Small within cross denominators)

def FloorRest (same : Bool) (r d x : Natural) :=
  math.rationals.floored same r d = ok x ∧
  if same then x = r else ∃ test, is_zero r = ok test ∧
    if test then x = r else LimbBytes.SubSpace d r x

theorem floorRest {same r d x} (hd : LimbsWithin 2048 d)
    (call : math.rationals.floored same r d = ok x) : FloorRest same r d x := by
  refine ⟨call,?_⟩
  unfold math.rationals.floored at call
  split_ifs at call ⊢
  · exact (Result.ok_injective call).symm
  obtain ⟨test,check,call⟩ := (bind_eq_ok ..).mp call
  refine ⟨test,check,?_⟩
  split_ifs at call ⊢
  · exact (Result.ok_injective call).symm
  exact LimbBytes.subSpace (hd.length.trans (by decide)) call

def ModuloPartsPath (x y : Parts) (e : Exact) :=
  math.rationals.modulo_parts x y = ok e ∧ ∃ d n z r m q,
    LimbBytes.ProductSpace y.numerator x.denominator d ∧
    LimbBytes.ProductSpace x.numerator y.denominator n ∧ LimbBytes.DivisionSpace n d z ∧
    FloorRest (x.negative = y.negative) z.remainder d r ∧
    LimbBytes.ProductSpace x.denominator y.denominator m ∧ Reduction 2048 y.negative r m q ∧
    within q = ok e

theorem moduloPartsPath {x y e} (hx : Parts.Operand x) (hy : Parts.Operand y)
    (nz : 0 < Natural.value y.numerator) (call : math.rationals.modulo_parts x y = ok e) :
    ModuloPartsPath x y e := by
  refine ⟨call,?_⟩
  unfold math.rationals.modulo_parts at call
  obtain ⟨d,divisor,call⟩ := (bind_eq_ok ..).mp call
  obtain ⟨n,num,call⟩ := (bind_eq_ok ..).mp call
  obtain ⟨z,div,call⟩ := (bind_eq_ok ..).mp call
  obtain ⟨r,rest,call⟩ := (bind_eq_ok ..).mp call
  obtain ⟨m,den,call⟩ := (bind_eq_ok ..).mp call
  obtain ⟨q,red,call⟩ := (bind_eq_ok ..).mp call
  obtain ⟨first,hd,vd⟩ := sizedProduct hy.numerator hx.denominator (by decide) divisor
  obtain ⟨second,hn,-⟩ := sizedProduct hx.numerator hy.denominator (by decide) num
  have pos : 0 < Natural.value d := by rw [vd]; exact Nat.mul_pos nz hx.wf.pos
  obtain ⟨path,-,hr,lt⟩ := sizedDivision hn hd.wf pos (by decide) div
  have size := (spec_at (floored_spec _ hr hd lt) rest).1
  obtain ⟨third,hm,vm⟩ := sizedProduct hx.denominator hy.denominator (by decide) den
  exact ⟨d,n,z,r,m,q,first,second,path,floorRest hd rest,third,
    reduction size hm (by rw [vm]; exact Nat.mul_pos hx.wf.pos hy.wf.pos) (by decide) red,call⟩

def ModuloPath (a b : Rational) (e : Exact) :=
  math.rationals.modulo a b = ok e ∧
  match a,b with
  | .Small x,.Small y => ∃ d n z r m q, cross y x = ok d ∧ cross x y = ok n ∧
      math.wide.divide n d = ok z ∧
      math.rationals.floored_wide ((x.numerator < 0#i128) = (y.numerator < 0#i128)) z.remainder d = ok r ∧
      denominators x y = ok m ∧ WideReduction (y.numerator < 0#i128) r m q ∧ within q = ok e
  | _,_ => ∃ x y, PartsRead a x ∧ PartsRead b y ∧ ModuloPartsPath x y e

theorem moduloPath {a b e} (ha : Operand a) (hb : Operand b) (nz : Rational.value b ≠ 0)
    (call : math.rationals.modulo a b = ok e) : ModuloPath a b e := by
  refine ⟨call,?_⟩
  cases a <;> cases b
  · obtain ⟨d,divisor,call⟩ := (bind_eq_ok ..).mp call
    obtain ⟨n,num,call⟩ := (bind_eq_ok ..).mp call
    obtain ⟨z,div,call⟩ := (bind_eq_ok ..).mp call
    obtain ⟨r,rest,call⟩ := (bind_eq_ok ..).mp call
    obtain ⟨m,den,call⟩ := (bind_eq_ok ..).mp call
    obtain ⟨q,red,call⟩ := (bind_eq_ok ..).mp call
    exact ⟨d,n,z,r,m,q,divisor,num,div,rest,den,wideReduction red,call⟩
  all_goals
    obtain ⟨x,l,call⟩ := (bind_eq_ok ..).mp call
    obtain ⟨y,r,call⟩ := (bind_eq_ok ..).mp call
    obtain ⟨left,hx⟩ := partsRead ha l
    obtain ⟨right,hy⟩ := partsRead hb r
    exact ⟨x,y,left,right,moduloPartsPath hx hy (nonzeroParts hb nz right) call⟩

end Lemma.Machine.GlobalBytes
