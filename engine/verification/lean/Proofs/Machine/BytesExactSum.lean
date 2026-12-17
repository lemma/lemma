module
public import Proofs.Machine.BytesExactProducts

/-! Both cross products and the common denominator precede the sign test.
Equal opposite magnitudes return zero without a subtraction or a GCD. -/

@[expose] public section

open Aeneas Aeneas.Std Result ControlFlow Lemma.Link Lemma.Link.HeapSpec Lemma.Proofs
open Lemma.math.naturals

namespace Lemma.Machine.GlobalBytes

open Lemma.math.rationals (Rational Parts Exact Small within cross denominators)

def DifferenceRatio (s : Bool) (a b d : Natural) (q : Rational) :=
  ∃ n, LimbBytes.SubSpace a b n ∧ Reduction 2048 s n d q

theorem differenceRatio {s a b d q} (ha : LimbsWithin 2048 a) (hb : LimbsWithin 2048 b)
    (hd : LimbsWithin 2048 d) (pos : 0 < Natural.value d) (le : Natural.value b ≤ Natural.value a)
    (call : (do
      let n ← subtract a b
      math.rationals.ratio s n d) = ok q) : DifferenceRatio s a b d q := by
  obtain ⟨n,diff,red⟩ := (bind_eq_ok ..).mp call
  have hn := (spec_at (subtract_sized ha hb.wf le) diff).1
  exact ⟨n,LimbBytes.subSpace (ha.length.trans (by decide)) diff,reduction hn hd pos (by decide) red⟩

def SignedSum (s : Bool) (a : Natural) (t : Bool) (b d : Natural) (q : Rational) :=
  math.rationals.sum s a t b d = ok q ∧
  if s = t then ∃ n, LimbBytes.AddSpace a b n ∧ Reduction 2049 s n d q
  else ∃ o, math.naturals.compare a b = ok o ∧ match o with
    | .Less => DifferenceRatio t b a d q
    | .Greater => DifferenceRatio s a b d q
    | .Equal => math.rationals.zero = ok q

theorem signedSum {s a t b d q} (ha : LimbsWithin 2048 a) (hb : LimbsWithin 2048 b)
    (hd : LimbsWithin 2048 d) (pos : 0 < Natural.value d)
    (call : math.rationals.sum s a t b d = ok q) : SignedSum s a t b d q := by
  refine ⟨call,?_⟩
  unfold math.rationals.sum at call
  split_ifs at call ⊢
  · obtain ⟨n,plus,red⟩ := (bind_eq_ok ..).mp call
    obtain ⟨path,hn⟩ := sizedAdd ha hb (by decide) plus
    exact ⟨n,path,reduction hn (hd.mono (by decide)) pos (by decide) red⟩
  obtain ⟨o,cmp,call⟩ := (bind_eq_ok ..).mp call
  have ord := spec_at (compare_natural_spec ha.wf hb.wf) cmp
  refine ⟨o,cmp,?_⟩
  cases o with
  | Less => exact differenceRatio hb ha hd pos (Nat.le_of_lt ord) call
  | Greater => exact differenceRatio ha hb hd pos (Nat.le_of_lt ord) call
  | Equal => exact call

def WideSum (s : Bool) (a : math.wide.Wide) (t : Bool) (b d : math.wide.Wide) (q : Rational) :=
  math.rationals.sum_wide s a t b d = ok q ∧
  if s = t then ∃ n, math.wide.add a b = ok n ∧ WideReduction s n d q
  else ∃ o, math.wide.compare a b = ok o ∧ match o with
    | .Less => ∃ n, math.wide.subtract b a = ok n ∧ WideReduction t n d q
    | .Greater => ∃ n, math.wide.subtract a b = ok n ∧ WideReduction s n d q
    | .Equal => math.rationals.zero = ok q

theorem wideSum {s a t b d q} (call : math.rationals.sum_wide s a t b d = ok q) :
    WideSum s a t b d q := by
  refine ⟨call,?_⟩
  unfold math.rationals.sum_wide at call
  split_ifs at call ⊢
  case' neg =>
    obtain ⟨o,cmp,call⟩ := (bind_eq_ok ..).mp call
    refine ⟨o,cmp,?_⟩
    cases o
    case Equal => exact call
  all_goals
    obtain ⟨n,op,red⟩ := (bind_eq_ok ..).mp call
    exact ⟨n,op,wideReduction red⟩

def SumPartsPath (x y : Parts) (t : Bool) (e : Exact) :=
  math.rationals.sum_parts x y t = ok e ∧ ∃ a b d q,
    LimbBytes.ProductSpace x.numerator y.denominator a ∧
    LimbBytes.ProductSpace y.numerator x.denominator b ∧
    LimbBytes.ProductSpace x.denominator y.denominator d ∧
    SignedSum x.negative a t b d q ∧ within q = ok e

theorem sumPartsPath {x y t e} (hx : Parts.Operand x) (hy : Parts.Operand y)
    (call : math.rationals.sum_parts x y t = ok e) : SumPartsPath x y t e := by
  refine ⟨call,?_⟩
  unfold math.rationals.sum_parts at call
  simp only [math.rationals.sum_for_order, Std.bind_assoc] at call
  obtain ⟨a,left,call⟩ := (bind_eq_ok ..).mp call
  obtain ⟨b,right,call⟩ := (bind_eq_ok ..).mp call
  obtain ⟨d,den,call⟩ := (bind_eq_ok ..).mp call
  obtain ⟨q,sum,call⟩ := (bind_eq_ok ..).mp call
  obtain ⟨l,ha,-⟩ := sizedProduct hx.numerator hy.denominator (by decide) left
  obtain ⟨r,hb,-⟩ := sizedProduct hy.numerator hx.denominator (by decide) right
  obtain ⟨m,hd,val⟩ := sizedProduct hx.denominator hy.denominator (by decide) den
  exact ⟨a,b,d,q,l,r,m,signedSum ha hb hd (by rw [val]; exact Nat.mul_pos hx.wf.pos hy.wf.pos) sum,call⟩

def SumPath (a b : Rational) (flip : Bool) (e : Exact) :=
  math.rationals.sum_signed a b flip = ok e ∧
  match a,b with
  | .Small x,.Small y => ∃ l r d q, cross x y = ok l ∧ cross y x = ok r ∧ denominators x y = ok d ∧
      WideSum (x.numerator < 0#i128) l ((y.numerator < 0#i128) != flip) r d q ∧ within q = ok e
  | _,_ => ∃ y x, PartsRead b y ∧ PartsRead a x ∧ SumPartsPath x y (y.negative != flip) e

theorem sumPath {a b flip e} (ha : Operand a) (hb : Operand b)
    (call : math.rationals.sum_signed a b flip = ok e) : SumPath a b flip e := by
  refine ⟨call,?_⟩
  cases a <;> cases b
  · obtain ⟨l,left,call⟩ := (bind_eq_ok ..).mp call
    obtain ⟨r,right,call⟩ := (bind_eq_ok ..).mp call
    obtain ⟨d,den,call⟩ := (bind_eq_ok ..).mp call
    obtain ⟨q,sum,call⟩ := (bind_eq_ok ..).mp call
    exact ⟨l,r,d,q,left,right,den,wideSum sum,call⟩
  all_goals
    obtain ⟨y,r,call⟩ := (bind_eq_ok ..).mp call
    obtain ⟨x,l,call⟩ := (bind_eq_ok ..).mp call
    obtain ⟨left,hx⟩ := partsRead ha l
    obtain ⟨right,hy⟩ := partsRead hb r
    exact ⟨y,x,right,left,sumPartsPath hx hy call⟩

end Lemma.Machine.GlobalBytes
