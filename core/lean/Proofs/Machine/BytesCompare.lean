module
public import Proofs.Machine.BytesDigits
public import Proofs.Heap.Same
public import Proofs.Machine.BytesNatural
public import Proofs.Math.RationalsArith

/-! Scalar order compares small numbers directly. Otherwise parts owns
two fresh limb vectors per argument and like signs need two products. -/

@[expose] public section

open Lemma.Link.HeapSpec Aeneas Aeneas.Std Result Lemma.Proofs Lemma.Link Lemma.math.rationals

namespace Lemma.Machine.GlobalBytes

def CrossProducts (a b : math.rationals.Parts) (o : math.orders.Order) :=
  compare_magnitudes a b = ok o ∧ ∃ x y,
    LimbBytes.ProductSpace a.numerator b.denominator x ∧
    LimbBytes.ProductSpace b.numerator a.denominator y ∧
    math.naturals.compare x y = ok o

theorem crossProducts {a b o} (ha : Parts.Operand a) (hb : Parts.Operand b)
    (call : compare_magnitudes a b = ok o) : CrossProducts a b o := by
  refine ⟨call,?_⟩
  unfold compare_magnitudes at call
  obtain ⟨x,left,call⟩ := (bind_eq_ok ..).mp call
  obtain ⟨y,right,call⟩ := (bind_eq_ok ..).mp call
  have product := fun {u v w} (hu : LimbsWithin 1024 u) (hv : LimbsWithin 1024 v)
      (mul : math.naturals.multiply u v = ok w) =>
    LimbBytes.productSpace ((Nat.add_le_add hu.length hv.length).trans (show 1024+1024 ≤ graphLimit by decide))
      ((Nat.add_le_add hu.length hv.length).trans (show 1024+1024 ≤ Usize.max by scalar_tac)) mul
  exact ⟨x,y,product ha.numerator hb.denominator left,product hb.numerator ha.denominator right,call⟩

def PartsRead (x : math.rationals.Rational) (p : math.rationals.Parts) :=
  parts x = ok p ∧ PartsOf x p ∧
    LimbBytes.Space p.numerator.limbs ∧ LimbBytes.Space p.denominator.limbs ∧ PartsBuffers x p

theorem partsRead {x p} (valid : Operand x) (call : parts x = ok p) :
    PartsRead x p ∧ Parts.Operand p := by
  obtain ⟨q,eq,op,rep,-⟩ := spec_imp_exists (parts_operand valid)
  cases Result.ok_injective (call.symm.trans eq)
  exact ⟨⟨call,rep,graphRoomOf (op.numerator.length.trans (by decide)) (by decide),
    graphRoomOf (op.denominator.length.trans (by decide)) (by decide),partsBuffers call⟩,op⟩

def ComparePath (x y : math.rationals.Rational) (o : math.orders.Order) :=
  match x,y with
  | .Small a,.Small b => compare_small a b = ok o
  | _,_ => ∃ a b, PartsRead x a ∧ PartsRead y b ∧ compare_parts a b = ok o ∧
      if a.negative then (if b.negative then CrossProducts b a o else o = math.orders.Order.Less)
      else (if b.negative then o = math.orders.Order.Greater else CrossProducts a b o)

theorem comparePath {x y o} (hx : Operand x) (hy : Operand y)
    (call : math.rationals.compare x y = ok o) : ComparePath x y o := by
  cases x <;> cases y <;> try exact call
  all_goals
    obtain ⟨a,left,call⟩ := (bind_eq_ok ..).mp call
    obtain ⟨b,right,call⟩ := (bind_eq_ok ..).mp call
    obtain ⟨pa,ha⟩ := partsRead hx left
    obtain ⟨pb,hb⟩ := partsRead hy right
    refine ⟨a,b,pa,pb,call,?_⟩
    unfold compare_parts at call
    split_ifs at call ⊢ <;> first | exact crossProducts hb ha call | exact crossProducts ha hb call
                                  | exact (Result.ok_injective call).symm

end Lemma.Machine.GlobalBytes
