module
public import Specification.Ir.Syntax

/-! The values, instances, frames, places and outcomes of the IR.

A value holds thunks, a thunk holds a frame, and a frame holds an instance, so they are one family
of types. -/

@[expose] public section

namespace Lemma.Ir

/-- A part of the key of a value that a request may give: the label of a member, the name of
an application, or the position of a row. -/
inductive Segment where
  | label (l : Nat)
  | application (n : Nat)
  | position (j : Nat)
deriving DecidableEq

/-- The key of a value that a request may give. -/
abbrev Key := List Segment

/-! ## Limits -/

/-- The most bits of a numerator or a denominator. -/
def bits : Nat := 32768

/-- A rational within the limit of exact arithmetic. -/
def Fits (q : ℚ) : Prop := q.num.natAbs < 2 ^ bits ∧ q.den < 2 ^ bits

structure Quadratic (d : ℚ) where
  constant : ℚ
  coefficient : ℚ

structure Biquadratic (d e : ℚ) where
  constant : Quadratic d
  coefficient : Quadratic d

/-- Exact real scalars with one or two square roots, including their mixed term. -/
inductive Radical where
  | single (d : ℚ) (x : Quadratic d)
  | pair (d e : ℚ) (x : Biquadratic d e)

mutual

/-- A value. A definition is never a value: every application names its definition, so the IR is
first-order. -/
inductive Value where
  | bool (b : Bool)
  | num (q : ℚ)
  | radical (x : Radical) (dimension : Dimension)
  /-- An amount `q` of a measure. It carries no unit, no rate and no display unit: which unit an
  expression means is written in the expression. -/
  | amt (q : ℚ) (m : Meas)
  | text (points : List Nat)
  /-- Two values of one ordered kind or of one measure: from the first inclusive to the second
  exclusive. -/
  | range (lo hi : Value)
  | list (elements : List Thunk)
  | inst (i : Instance)
  /-- The rows of a table with keys: an instance and its key, a part each. A table without keys is a
  list of instances. -/
  | keyed (rows : List (Instance × List Value))

/-- A thunk: a ready value, or an expression with the frame it is evaluated in. A list or an instance
is a value even when some of its elements or members have none: they are evaluated by need. -/
inductive Thunk where
  | ready (v : Value)
  | pending (e : Expr) (f : Frame)

/-- An instance: a definition, a path, and the arguments that bind its members. -/
inductive Instance where
  | mk (definition : Nat) (path : Key) (arguments : List (Nat × Thunk))

/-- A frame: an instance, what its binders are bound to (a thunk, and its position in the list
it is an element of, and the list operator that binds it), and the member whose expression is evaluated in it (none for the size of a unit). -/
inductive Frame where
  | mk (instance_ : Instance) (bindings : List ((Thunk × Nat) × Expr)) (owner : Option Nat)

end

/-- The elements of a value that is a list, or a table with keys read as the list of its rows (`Ty.Sub.keyedList`):
a list is its elements, and a table is the instance of each row, in the order of its rows. -/
def Value.asList? : Value → Option (List Thunk)
  | .list ts => some ts
  | .keyed rows => some (rows.map fun r => Thunk.ready (.inst r.1))
  | _ => none

/-- A place: an expression in a frame. -/
structure Place where
  frame : Frame
  expr : Expr

/-- Why a primitive has no value (8). The requirement it is is fixed by the operator and the
operands (`Cause.requirement`). -/
inductive Cause where
  | beyondExact
  | divisionByZero
  | stepNotPositive (step : Value)
  | outsideDomain
  | precisionNotEnough

/-- What a violation is about: the path of the instance, the member (not known until the
`about` of the member fixes it), and the list elements that enclose it: the list operator that binds each (its expression) and the
position of the element. -/
structure Subject where
  path : Key
  member : Option Nat
  binders : List (Expr × Nat)

/-- The unmet requirements. -/
inductive Requirement where
  /-- Unmet when nothing is supplied and there is no fallback. -/
  | present
  /-- Unmet when a supplied value has not the shape of the type. -/
  | shape (ty : Ty)
  /-- Unmet by a division by zero. -/
  | divisorNotZero
  /-- Unmet when a rounding step is not positive. -/
  | stepPositive (step : Value)
  /-- Unmet when an operand is outside the domain of a function. -/
  | insideDomain (op : Op) (operands : List Value)
  /-- Unmet when a result is beyond exact arithmetic. -/
  | withinExactLimit (op : Op)
  /-- Unmet when the working precision cannot decide the result. -/
  | precisionEnough (op : Op) (operands : List Value)
  /-- Unmet when the size of a unit is not positive. -/
  | scalePositive (measure unit : Nat) (size : ℚ)
  /-- The exact size that failed the positivity check. -/
  | exactScalePositive (measure unit : Nat) (size : Value)
  /-- Unmet by `product`, `first` or `last` of an empty list. -/
  | listNotEmpty
  /-- Unmet when a `top` count is not a whole number of at least zero. -/
  | countWhole (count : Value)
  /-- Unmet when `find` or `lookup` finds nothing. -/
  | match_ (values : List Value)
  /-- Unmet when a key range contains no value. -/
  | keyContainsValue (r : Value)
  /-- Unmet when a key conflicts with the key of another row. -/
  | keysDistinct (k : List Value)
  /-- Unmet when the program raises the goal. -/
  | stated (goal : Nat) (values : List Value)

/-- A source of a violation: a subject and the requirement it does not meet. -/
structure Source where
  subject : Subject
  requirement : Requirement

/-- The outcome of an expression in a frame: a value, or a violation: its sources, in the
order they were first read, without duplicates, and not none. The place where a violation arose is
no part of it: it belongs to the explanation. -/
inductive Outcome where
  | val (v : Value)
  | violation (sources : List Source) (nonempty : sources ≠ [])

end Lemma.Ir
