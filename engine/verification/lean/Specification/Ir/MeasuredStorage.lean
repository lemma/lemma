module
public import Specification.Ir.CompareStorage
public import Specification.Ir.ChunkStorage
public import Specification.Ir.Answers

/-! Storage of a measured number. -/
@[expose] public section

namespace Lemma.Ir.Execution

/-- An intern hit needs no space. On a miss, prepare the dimension,
then the large number's limbs if any, then the cell and its index. The
first refusal leaves all earlier cells and spans intact. -/
inductive MeasuredWrites (dimension magnitude cell : List Event → Prop) : List Event → Prop where
  | hit : MeasuredWrites dimension magnitude cell []
  | dimensionOnly {ds} : dimension ds → MeasuredWrites dimension magnitude cell ds
  | magnitudeOnly {ds ns} : dimension ds → magnitude ns →
      MeasuredWrites dimension magnitude cell (ds ++ ns)
  | insert {ds ns cs} : dimension ds → magnitude ns → cell cs →
      MeasuredWrites dimension magnitude cell (ds ++ ns ++ cs)

/-- Unit evaluation reads the sizes and computes the factors in order.
A supplied number also multiplies the product by the input magnitude.
Only one final amount or failure cause is stored. -/
inductive UnitWrites (read calculate store fault : List Event → Prop) : List Event → Prop where
  | readOnly {xs} : read xs → UnitWrites read calculate store fault xs
  | arithmetic {xs ys} : read xs → calculate ys → UnitWrites read calculate store fault (xs ++ ys)
  | value {xs ys zs} : read xs → calculate ys → store zs →
      UnitWrites read calculate store fault (xs ++ ys ++ zs)
  | violation {xs ys zs} : read xs → calculate ys → fault zs →
      UnitWrites read calculate store fault (xs ++ ys ++ zs)

/-- A unit operand contributes at most one frame. A violation, a
non-instance or a frame hit can leave the allocation history unchanged.
A refusal ends the prefix at the attempted frame. -/
inductive SizeFrameWrites (frame : List Event → Prop) : Nat → List Event → Prop where
  | empty {n} : SizeFrameWrites frame n []
  | next {n total front rest} : n < total → frame front → SizeFrameWrites frame n rest →
      SizeFrameWrites frame total (front ++ rest)

/-- The output buffer is reserved once, before looking up any frame. -/
def SizePlaceWrites (frame : List Event → Prop) (stride count : Nat) (events : List Event) : Prop :=
  ∃ rest, events = freshEvents count stride ++ rest ∧ SizeFrameWrites frame count rest

/-- A unit expression builds one column each for the expression IDs,
unit names, exponents, dimension terms and the initial places. The first
refusal ends the prefix. All columns have the same number of entries. -/
inductive UnitColumnWrites (n : Nat) : Nat → List Event → Prop where
  | none {k} : UnitColumnWrites n k []
  | column {k stride rest} : stride ≤ 16 → UnitColumnWrites n k rest →
      UnitColumnWrites n (k + 1) (freshEvents n stride ++ rest)

/-- First gather the instances, then their sizes. Either gather can
suspend. A strict violation stops before dimension and arithmetic work.
All intermediate writes, including those discarded on suspension,
belong to the same execution. -/
inductive UnitStepWrites (operands sizes gather merge dimension convert : List Event → Prop) :
    List Event → Prop where
  | operandsOnly {a} : operands a → UnitStepWrites operands sizes gather merge dimension convert a
  | frames {a} : sizes a → UnitStepWrites operands sizes gather merge dimension convert a
  | reads {a} : gather a → UnitStepWrites operands sizes gather merge dimension convert a
  | strict {a} : merge a → UnitStepWrites operands sizes gather merge dimension convert a
  | dimensions {a} : dimension a → UnitStepWrites operands sizes gather merge dimension convert a
  | arithmetic {a} : convert a → UnitStepWrites operands sizes gather merge dimension convert a
  | append {a b} : UnitStepWrites operands sizes gather merge dimension convert a →
      UnitStepWrites operands sizes gather merge dimension convert b →
      UnitStepWrites operands sizes gather merge dimension convert (a ++ b)

/-- A unit step can intern a frame per factor before it produces the
amount or the source of the first invalid arithmetic operation. -/
def UnitLayout (bits : Nat) (E : List Entry) (work : Nat) : Prop :=
  ∀ e ∈ E, ∀ factors, e.place.expr = .unit factors →
    (work + factors.length + 4) * 96 < 2 ^ (bits - 1) ∧
    max 65536 (work + factors.length + 1) * 16 < 2 ^ (bits - 1)

end Lemma.Ir.Execution
