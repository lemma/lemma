module
public import Specification.Ir.NaturalStorage
public import Specification.Ir.Primitives

/-! Storage for exact numeric order. Compact operands are compared in
registers. Reading a large operand requires its two magnitudes. Crossing
numerators and denominators can double the number of limbs. -/

@[expose] public section

namespace Lemma.Ir.Execution

def magnitudeLimbs : Nat := (Ir.bits + 31) / 32

abbrev ComparisonWrites := LimbWrites (2 * magnitudeLimbs)

/-- Multiplication and division form two products, then reduce their
ratio. At most one small operand needs conversion. Large operands are
borrowed. Each product can use twice the input width before reduction. -/
def ProductWrites (events : List Event) : Prop :=
  LimbWrites (2 * magnitudeLimbs + 2) events ∧
  events.length ≤ 4 + 4 + 16 + 14 * (32 * (2 * magnitudeLimbs))

/-- Cross multiplication uses two full numerators and a common
denominator. Adding the crossed numerators can carry into one more
limb. Opposite signs can cancel before fraction reduction. -/
def SumWrites (events : List Event) : Prop :=
  LimbWrites (2 * magnitudeLimbs + 3) events ∧
  events.length ≤ 4 + 6 + 2 + 16 + 14 * (32 * (2 * magnitudeLimbs + 1))

/-- The remainder uses a division and, for unlike signs, at most
one subtraction in addition to the three cross products. -/
def ModuloWrites (events : List Event) : Prop :=
  LimbWrites (2 * magnitudeLimbs + 2) events ∧
  events.length ≤ 4 + 6 + 7 + 2 + 16 + 14 * (32 * (2 * magnitudeLimbs))

/-- Rounding uses a division, a possible comparison of the doubled
remainder and a possible increment of the quotient. -/
def RoundedWrites (width : Nat) (events : List Event) : Prop :=
  LimbWrites (width + 2) events ∧ events.length ≤ 7 + 2 + 2

/-- Rounding to a step may convert two compact operands. The incremented
quotient is multiplied by the step numerator before reduction. -/
def StepWrites (events : List Event) : Prop :=
  LimbWrites (3 * magnitudeLimbs + 3) events ∧
  events.length ≤ 8 + 4 + 11 + 2 + 1 + 16 + 14 * (32 * (3 * magnitudeLimbs + 1))

/-- Integer powers use two natural powers of the same exponent.
Each compact operand requires at most four requests to expose its
parts. Larger operands are borrowed for the entire computation. -/
def PowerWrites (bits : Nat) (events : List Event) : Prop :=
  LimbWrites (2 * magnitudeLimbs) events ∧ events.length ≤ 8 + 2 * (1 + 4 * bits)

/-- Process the exponents in factor order. An overflow can stop a
power or the subsequent multiplication. No later factor is charged. -/
inductive UnitProductWrites : List Int → List Event → Prop where
  | empty : UnitProductWrites [] []
  | power {k : Int} {ks p} : PowerWrites k.natAbs.size p → UnitProductWrites (k :: ks) p
  | product {k : Int} {ks p m} : PowerWrites k.natAbs.size p → ProductWrites m →
      UnitProductWrites (k :: ks) (p ++ m)
  | next {k : Int} {ks p m rest} : PowerWrites k.natAbs.size p → ProductWrites m →
      UnitProductWrites ks rest → UnitProductWrites (k :: ks) (p ++ (m ++ rest))

/-- The input amount is multiplied by the product once, after all factors succeed. -/
inductive SuppliedProductWrites (ks : List Int) : List Event → Prop where
  | failed {events} : UnitProductWrites ks events → SuppliedProductWrites ks events
  | scale {events amount} : UnitProductWrites ks events → ProductWrites amount →
      SuppliedProductWrites ks (events ++ amount)

/-- A mismatched number of sizes needs no storage. A matching vector
is reserved once and each magnitude is read from the caller's heap. -/
inductive UnitSizeWrites (stride values expected : Nat) : List Event → Prop where
  | mismatch : values ≠ expected → UnitSizeWrites stride values expected []
  | read {events} : values = expected → ComparisonWrites events →
      UnitSizeWrites stride values expected (freshEvents expected stride ++ events)

/-- A sign change or a copy preserves both magnitudes. Inline numbers
stay inline. The two large magnitudes are copied in source order. -/
def magnitudeCopy (numerator denominator : Nat) : List Event :=
  freshEvents numerator 4 ++ freshEvents denominator 4

/-- Each merge has one slot per input exponent before any cancellation.
Scaling by zero immediately produces the empty dimension. -/
def mergeDimension (stride left right : Nat) : List Event :=
  freshEvents (left + right) stride

def scaleDimension (stride width : Nat) (exponent : Int) : List Event :=
  freshEvents (if exponent = 0 then 0 else width) stride

/-- A zero divisor returns its cause directly. Otherwise the calculation
supplies all requests after the result dimension has been prepared. -/
inductive DivisorWrites (zero : Prop) (calculation : List Event → Prop) : List Event → Prop where
  | zeroValue : zero → DivisorWrites zero calculation []
  | compute {xs} : ¬ zero → calculation xs → DivisorWrites zero calculation xs

/-- A nonpositive step is retained in the cause. A positive step is
used for rounding. Both results carry the dimension of the operand. -/
inductive SteppedWrites (stride width : Nat) (positive : Prop) (copy : List Event) :
    List Event → Prop where
  | invalid : ¬ positive → SteppedWrites stride width positive copy (freshEvents width stride ++ copy)
  | result {xs} : positive → StepWrites xs →
      SteppedWrites stride width positive copy (freshEvents width stride ++ xs)

/-- An operation on exact operands prepares at most one result
dimension. A rejected rounding step copies the supplied magnitude instead
of carrying out the division. Comparisons have no dimension output. -/
inductive PrimitiveWrites (stride width : Nat) : List Event → Prop where
  | immediate : PrimitiveWrites stride width []
  | copy {n xs} : n ≤ width → LimbWrites magnitudeLimbs xs → xs.length ≤ 2 →
      PrimitiveWrites stride width (freshEvents n stride ++ xs)
  | compare {xs} : ComparisonWrites xs → PrimitiveWrites stride width xs
  | sum {n xs} : n ≤ width → SumWrites xs →
      PrimitiveWrites stride width (freshEvents n stride ++ xs)
  | product {n xs} : n ≤ width → ProductWrites xs →
      PrimitiveWrites stride width (freshEvents n stride ++ xs)
  | quotient {n xs zero} : n ≤ width → DivisorWrites zero ProductWrites xs →
      PrimitiveWrites stride width (freshEvents n stride ++ xs)
  | remainder {xs zero} : DivisorWrites zero ModuloWrites xs →
      PrimitiveWrites stride width xs
  | round {n xs positive copy} : n ≤ width → LimbWrites magnitudeLimbs copy → copy.length ≤ 2 →
      SteppedWrites stride n positive copy xs → PrimitiveWrites stride width xs

/-- Exact operations retain their individual budgets. Approximation can
reserve wider limb buffers. Powers of quantities first scale at most one
dimension and then raise a rational to an integer power. -/
inductive OperationWrites (ordinary : Prop) (stride width : Nat) : List Event → Prop where
  | exact {xs} : PrimitiveWrites stride width xs → OperationWrites ordinary stride width xs
  | approximate {xs} : ¬ ordinary → LimbWrites 65536 xs → OperationWrites ordinary stride width xs
  | power {n xs} {exponent : Int} : ¬ ordinary → n ≤ width → PowerWrites exponent.natAbs.size xs →
      OperationWrites ordinary stride width (scaleDimension stride n exponent ++ xs)

/-- An exact operation cannot use the approximation budget. -/
theorem OperationWrites.ordinary {p : Prop} {stride width xs} (h : OperationWrites p stride width xs)
    (hp : p) : PrimitiveWrites stride width xs := by
  cases h with
  | exact small => exact small
  | approximate no _ | power no _ _ => exact (no hp).elim

theorem OperationWrites.restrict {p q : Prop} {stride width xs}
    (h : OperationWrites p stride width xs) (valid : q → p) :
    OperationWrites q stride width xs := by
  cases h with
  | exact e => exact .exact e
  | approximate no e => exact .approximate (no ∘ valid) e
  | power no n e => exact .power (no ∘ valid) n e

/-- Only powers and the nine unary real functions use the wider
arithmetic buffers. In particular every step of a sum or product
retains the exact bound, including the first step. -/
def ordinaryStep : Op → Prop
  | .pow | .sqrt | .exp | .log | .sin | .cos | .tan | .asin | .acos | .atan => False
  | _ => True

/-- A primitive reads either text, one number followed by its dimension,
or no payload. Compact numbers and empty dimensions require no buffers. -/
inductive OperandReads (stride text width : Nat) : List Event → Prop where
  | immediate : OperandReads stride text width []
  | words : OperandReads stride text width (freshEvents text 4)
  | numeric {xs} : LimbWrites magnitudeLimbs xs → xs.length ≤ 2 →
      OperandReads stride text width (xs ++ freshEvents width stride)

/-- Text length and equality read the original words. The dimension
buffer for a computed result never exceeds the input widths together.
Folds retain the accumulator and read only the next operand. -/
inductive ApplicationWrites (ordinary : Prop) (stride text width : Nat) : List Event → Prop where
  | immediate : ApplicationWrites ordinary stride text width []
  | unary {a n xs ys} : a ≤ width → n ≤ text → OperandReads stride n a xs →
      OperationWrites ordinary stride a ys → ApplicationWrites ordinary stride text width (xs ++ ys)
  | binary {a b n k xs ys zs} : a + b ≤ width → n ≤ text → k ≤ text →
      OperandReads stride n a xs → OperandReads stride k b ys →
      OperationWrites ordinary stride (a + b) zs →
      ApplicationWrites ordinary stride text width (xs ++ ys ++ zs)

inductive FoldApplication (stride width : Nat) : List Event → Prop where
  | start {xs} : ApplicationWrites True stride 0 width xs → FoldApplication stride width xs
  | next {a b xs ys} : a + b ≤ width → OperandReads stride 0 b xs →
      PrimitiveWrites stride (a + b) ys → FoldApplication stride width (xs ++ ys)

/-- A fold reads the original accumulator for its first step only.
Later steps borrow the previous result. A failure ends the prefix. -/
inductive FoldPrefix (stride width : Nat) : Nat → List Event → Prop where
  | empty {n} : FoldPrefix stride width n []
  | take {n xs ys} : FoldApplication stride width xs → FoldPrefix stride width n ys →
      FoldPrefix stride width (n + 1) (xs ++ ys)

end Lemma.Ir.Execution
