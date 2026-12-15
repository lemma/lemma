module
public import Proofs.Machine.BytesPrimitiveDimensions
public import Proofs.Machine.BytesScalar
public import Proofs.Machine.BytesExactInputs

/-! Direct scalar allocations. The clone has separate numerator and denominator
buffers. Positive steps retain the rounded quotient and its reduction. -/

@[expose] public section

open Aeneas Aeneas.Std Result Lemma.Link Lemma.Link.HeapSpec Lemma.Proofs

namespace Lemma.Machine.GlobalBytes

def ClonePath (q : math.rationals.Rational) :=
  math.rationals.Rational.Insts.CoreCloneClone.clone q = ok q ∧ RationalRoom q ∧
  match q with
  | .Small _ => True
  | .Large p => PushRoom p.numerator.limbs.val.length wordBytes ∧
      PushRoom p.denominator.limbs.val.length wordBytes ∧
      math.rationals.Parts.Insts.CoreCloneClone.clone p = ok p ∧
      LimbCopy p.numerator ∧ LimbCopy p.denominator

theorem clonePath {q} (room : RationalRoom q) : ClonePath q := by
  refine ⟨rational_clone_eq _,room,?_⟩
  cases q with
  | Small => trivial
  | Large p =>
    obtain ⟨-,-,num,den⟩ := room
    exact ⟨pushRoom num.1 (by decide),pushRoom den.1 (by decide),parts_clone_eq _,
      ⟨natural_clone_eq _,num⟩,natural_clone_eq _,den⟩

abbrev ratioDimension := Array.to_slice (Std.Array.empty (Usize × I64))

def StepFault (k : primitives.Kind) (d : Factors) (step : math.rationals.Rational)
    (out : primitives.Applied) :=
  ClonePath step ∧ ∃ v sc, primitives.scalar k step = ok sc ∧
    out = .Fault (.StepNotPositive ⟨sc,v⟩) ∧
    match k with
    | .Num => primitives.copied d = ok v ∧ CopiedPath d
    | .Ratio => v = alloc.vec.Vec.new _ ∧ GraphRoom v.val.length dimBytes

def SteppedPath (k : primitives.Kind) (d : Factors) (rd : primitives.Rounding)
    (a step : math.rationals.Rational) (out : primitives.Applied) :=
  primitives.stepped k d rd a step = ok out ∧
  ∃ zero, math.rationals.is_zero step = ok zero ∧
    if zero then StepFault k d step out
    else ∃ neg, math.rationals.is_negative step = ok neg ∧
      if neg then StepFault k d step out
      else ∃ x v, (match rd with
        | .Nearest => math.rationals.round a step
        | .Down => math.rationals.floor a step
        | .Up => math.rationals.ceiling a step) = ok x ∧
        (match rd with
        | .Nearest => RoundPath .Nearest a step x
        | .Down => RoundPath .Down a step x
        | .Up => RoundPath .Up a step x) ∧
        primitives.copied d = ok v ∧ CopiedPath d ∧ primitives.exact k (some v) x = ok out

theorem steppedPath {k d rd a step out} (size : (d : Factors).val.length ≤ 2^32)
    (left : Operand a) (right : Operand step) (room : RationalRoom step)
    (call : primitives.stepped k d rd a step = ok out) :
    SteppedPath k d rd a step out := by
  refine ⟨call,?_⟩
  unfold primitives.stepped at call
  obtain ⟨zero,test,call⟩ := (bind_eq_ok ..).mp call
  refine ⟨zero,test,?_⟩
  simp only [rational_clone_eq,bind_ok] at call
  split at call
  case' isFalse no =>
    rw [ite_eq_right no]
    obtain ⟨neg,sign,call⟩ := (bind_eq_ok ..).mp call
    refine ⟨neg,sign,?_⟩
    split at call
    case isFalse pos =>
      rw [ite_eq_right pos]
      obtain ⟨x,round,call⟩ := (bind_eq_ok ..).mp call
      obtain ⟨v,copy,call⟩ := (bind_eq_ok ..).mp call
      have nz := mt (spec_at (is_zero_rational_spec right.wf) test).mpr no
      refine ⟨x,v,round,?_,copy,copiedPath size,call⟩
      cases rd with
      | Nearest => exact roundPath (m := .Nearest) left right nz round
      | Down => exact roundPath (m := .Down) left right nz round
      | Up => exact roundPath (m := .Up) left right nz round
  all_goals
    rename_i yes
    rw [ite_eq_left yes]
    obtain ⟨v,make,call⟩ := (bind_eq_ok ..).mp call
    obtain ⟨sc,get,call⟩ := (bind_eq_ok ..).mp call
    refine ⟨clonePath room,v,sc,get,(Result.ok_injective call).symm,?_⟩
    cases k with
    | Num => exact ⟨make,copiedPath size⟩
    | Ratio => cases Result.ok_injective make; exact ⟨rfl,requestRoom (by simp) (by decide)⟩

def RoundingWork (op : ir.syntax.Op) (k : primitives.Kind) (d : Factors)
    (a step : math.rationals.Rational) (out : primitives.Applied) : Prop :=
  match op with
  | .Round => SteppedPath k d .Nearest a step out
  | .Floor => SteppedPath k d .Down a step out
  | .Ceil => SteppedPath k d .Up a step out
  | _ => True

def NumberWork (op : ir.syntax.Op) (a : math.rationals.Rational) (d : Factors)
    (out : primitives.Applied) :=
  primitives.number op a d = ok out ∧ ∃ one, math.rationals.one = ok one ∧ RationalRoom one ∧
    RoundingWork op .Num d a one out ∧ (op = .Abs → CopiedPath d ∧
      ∃ q v, AbsolutePath a q ∧ primitives.copied d = ok v ∧ primitives.made .Num q v = ok out) ∧
    (op = .ToRatio → core.slice.Slice.is_empty d = ok true → ClonePath a ∧ GraphRoom 0 dimBytes ∧
      primitives.made .Ratio a (alloc.vec.Vec.new _) = ok out)

theorem numberWork {op a d out} (ha : Operand a) (room : RationalRoom a) (size : (d : Factors).val.length ≤ 2^32)
    (call : primitives.number op a d = ok out) : NumberWork op a d out := by
  obtain ⟨one,make,valid,-⟩ := rationals_one_ok
  have unit := rationalRoom valid
  refine ⟨call,one,make,unit,?_,?_,?_⟩
  · simp only [primitives.number,make,bind_ok] at call
    cases op <;> first | exact True.intro | exact steppedPath size ha valid unit call
  · rintro rfl
    simp only [primitives.number,make,bind_ok] at call
    obtain ⟨q,abs,call⟩ := (bind_eq_ok ..).mp call
    obtain ⟨v,copy,call⟩ := (bind_eq_ok ..).mp call
    exact ⟨copiedPath size,q,v,absolutePath ha abs,copy,call⟩
  rintro rfl empty
  simp only [primitives.number,make,bind_ok,empty,↓reduceIte,rational_clone_eq] at call
  exact ⟨clonePath room,requestRoom (by decide) (by decide),call⟩

def RatioWork (op : ir.syntax.Op) (a : math.rationals.Rational) (out : primitives.Applied) :=
  primitives.ratio op a = ok out ∧ ∃ one, math.rationals.one = ok one ∧ RationalRoom one ∧
    RoundingWork op .Ratio ratioDimension a one out ∧ (op = .Abs → GraphRoom 0 dimBytes ∧
      ∃ q, AbsolutePath a q ∧ primitives.made .Ratio q (alloc.vec.Vec.new _) = ok out) ∧
    (op = .ToNumber → ClonePath a ∧ primitives.plain a = ok out)

theorem ratioWork {op a out} (ha : Operand a) (room : RationalRoom a)
    (call : primitives.ratio op a = ok out) : RatioWork op a out := by
  obtain ⟨one,make,valid,-⟩ := rationals_one_ok
  have unit := rationalRoom valid
  refine ⟨call,one,make,unit,?_,?_,?_⟩
  · simp only [primitives.ratio,make,lift,bind_ok] at call
    have size : ratioDimension.val.length ≤ 2^32 := by decide
    cases op <;> first | exact True.intro | exact steppedPath size ha valid unit call
  · rintro rfl
    simp only [primitives.ratio,make,bind_ok] at call
    obtain ⟨q,abs,call⟩ := (bind_eq_ok ..).mp call
    exact ⟨requestRoom (by decide) (by decide),q,absolutePath ha abs,call⟩
  rintro rfl
  simp only [primitives.ratio,make,bind_ok,rational_clone_eq] at call
  exact ⟨clonePath room,call⟩

end Lemma.Machine.GlobalBytes
