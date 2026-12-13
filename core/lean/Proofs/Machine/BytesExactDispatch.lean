module
public import Proofs.Machine.BytesExactSum
public import Proofs.Machine.BytesExactModulo
public import Proofs.Machine.BytesPrimitiveDimensions

/-! Keep the divisor guard, the selected operation, and its returned exact
value even if the dimension or exactness check rejects it. -/

@[expose] public section

open Aeneas Aeneas.Std Result ControlFlow Lemma.Link Lemma.Link.HeapSpec Lemma.Proofs
open Lemma.math.naturals

namespace Lemma.Machine.GlobalBytes

open Lemma.math.rationals (Rational)


def QuotientPath (k : primitives.Kind) (d : Option Narrow) (a b : Rational) (out : primitives.Applied) :=
  primitives.quotient k d a b = ok out ∧ ∃ zero, math.rationals.is_zero b = ok zero ∧
    if zero then primitives.by_zero = ok out else
      ∃ e, DividePath a b e ∧ primitives.exact k d e = ok out

theorem quotientPath {k d a b out} (ha : Operand a) (hb : Operand b)
    (call : primitives.quotient k d a b = ok out) : QuotientPath k d a b out := by
  refine ⟨call,?_⟩
  unfold primitives.quotient at call
  obtain ⟨zero,test,call⟩ := (bind_eq_ok ..).mp call
  refine ⟨zero,test,?_⟩
  split_ifs at call ⊢ with h
  · exact call
  obtain ⟨e,run,call⟩ := (bind_eq_ok ..).mp call
  exact ⟨e,dividePath ha hb (mt (spec_at (is_zero_rational_spec hb.wf) test).mpr h) run,call⟩

def RemainderPath (a b : Rational) (out : primitives.Applied) :=
  primitives.remainder a b = ok out ∧ ∃ zero, math.rationals.is_zero b = ok zero ∧
    if zero then primitives.by_zero = ok out else
      ∃ e, ModuloPath a b e ∧ primitives.exact .Num (some (alloc.vec.Vec.new _)) e = ok out

theorem remainderPath {a b out} (ha : Operand a) (hb : Operand b)
    (call : primitives.remainder a b = ok out) : RemainderPath a b out := by
  refine ⟨call,?_⟩
  unfold primitives.remainder at call
  obtain ⟨zero,test,call⟩ := (bind_eq_ok ..).mp call
  refine ⟨zero,test,?_⟩
  split_ifs at call ⊢ with h
  · exact call
  obtain ⟨e,run,call⟩ := (bind_eq_ok ..).mp call
  exact ⟨e,moduloPath ha hb (mt (spec_at (is_zero_rational_spec hb.wf) test).mpr h) run,call⟩

def ComparedPath (op : ir.syntax.Op) (a b : Rational) (out : primitives.Applied) :=
  ∃ o, math.rationals.compare a b = ok o ∧ ComparePath a b o ∧ primitives.compared op o = ok out

theorem comparedPath {op a b out} (ha : Operand a) (hb : Operand b)
    (call : (do
      let o ← math.rationals.compare a b
      primitives.compared op o) = ok out) : ComparedPath op a b out := by
  obtain ⟨o,cmp,call⟩ := (bind_eq_ok ..).mp call
  exact ⟨o,cmp,comparePath ha hb cmp,call⟩

def RatioArithmetic (op : ir.syntax.Op) (a b : Rational) (out : primitives.Applied) : Prop :=
  match op with
  | .Add | .Sub => ∃ e, SumPath a b (match op with | .Sub => true | _ => false) e ∧
      primitives.exact .Ratio (some (alloc.vec.Vec.new _)) e = ok out
  | .Mul => ∃ e, MultiplyPath a b e ∧ primitives.exact .Ratio (some (alloc.vec.Vec.new _)) e = ok out
  | .Div => QuotientPath .Ratio (some (alloc.vec.Vec.new _)) a b out
  | .Lt | .Le | .Gt | .Ge | .Is => ComparedPath op a b out
  | _ => True

theorem ratioArithmetic {op a b out} (ha : Operand a) (hb : Operand b)
    (call : primitives.ratios op a b = ok out) : RatioArithmetic op a b out := by
  cases op <;> try exact True.intro
  case Add | Sub =>
    obtain ⟨e,run,call⟩ := (bind_eq_ok ..).mp call
    exact ⟨e,sumPath ha hb run,call⟩
  case Mul =>
    obtain ⟨e,run,call⟩ := (bind_eq_ok ..).mp call
    exact ⟨e,multiplyPath ha hb run,call⟩
  case Div => exact quotientPath ha hb call
  all_goals exact comparedPath ha hb call

def MixedProduct (d : Factors) (a b : Rational) (out : primitives.Applied) :=
  ∃ v e, primitives.copied d = ok v ∧ MultiplyPath a b e ∧ primitives.exact .Num (some v) e = ok out

theorem mixedProduct {d a b out} (ha : Operand a) (hb : Operand b)
    (call : (do
      let v ← primitives.copied d
      let e ← math.rationals.multiply a b
      primitives.exact .Num (some v) e) = ok out) : MixedProduct d a b out := by
  obtain ⟨v,copy,call⟩ := (bind_eq_ok ..).mp call
  obtain ⟨e,mul,call⟩ := (bind_eq_ok ..).mp call
  exact ⟨v,e,copy,multiplyPath ha hb mul,call⟩

end Lemma.Machine.GlobalBytes
