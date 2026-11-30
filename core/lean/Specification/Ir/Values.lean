module
public import Specification.Ir.Syntax

/-! The values, instances, frames, places and outcomes of the IR (`CORE.md` 3.1, 3.2, 7.1).

A value holds thunks, a thunk holds a frame, and a frame holds an instance, so they are one family
of types. -/

@[expose] public section

namespace Lemma.Ir

/-- A part of the key of a value that a request may give (7.2): the label of a member, the name of
an application, or the position of a row. -/
inductive Segment where
  | label (l : Nat)
  | application (n : Nat)
  | position (j : Nat)
deriving DecidableEq

/-- The key of a value that a request may give. -/
abbrev Key := List Segment

mutual

/-- A value (3.1). -/
inductive Value where
  | bool (b : Bool)
  | num (q : ℚ)
  /-- An amount `q` of a measure. -/
  | amt (q : ℚ) (m : Meas)
  | text (points : List Nat)
  /-- Two values of one ordered kind or of one measure: from the first inclusive to the second
  exclusive. -/
  | range (lo hi : Value)
  | list (elements : List Thunk)
  | inst (i : Instance)
  /-- The rows of a table with keys: an instance and its key, a part each. -/
  | keyed (rows : List (Instance × List Value))

/-- A thunk (7.1): a ready value, or an expression with the frame it is evaluated in. -/
inductive Thunk where
  | ready (v : Value)
  | pending (e : Expr) (f : Frame)

/-- An instance (7.1): a definition, a path, and the arguments that bind its members. -/
inductive Instance where
  | mk (definition : Nat) (path : Key) (arguments : List (Nat × Thunk))

/-- A frame (7.1): an instance, what its binders are bound to (a thunk, and its position in the list
it is an element of, and the list operator that binds it), and the member whose expression is evaluated in it (none for the size of a unit). -/
inductive Frame where
  | mk (instance_ : Instance) (bindings : List ((Thunk × Nat) × Expr)) (owner : Option Nat)

end

/-- The elements of a value that is a list, or a table with keys read as the list of its rows (4.2,
7.10): a list is its elements, and a table is the instance of each row, in the order of its rows. -/
def Value.asList? : Value → Option (List Thunk)
  | .list ts => some ts
  | .keyed rows => some (rows.map fun r => Thunk.ready (.inst r.1))
  | _ => none

/-- A place (7.1): an expression in a frame. -/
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

/-- What a violation is about (3.2): the path of the instance, the member (not known until the
`about` of the member fixes it, 7.3), and the list elements that enclose it: the list operator that binds each (its expression) and the
position of the element. -/
structure Subject where
  path : Key
  member : Option Nat
  binders : List (Expr × Nat)

/-- The unmet requirements (3.2). -/
inductive Requirement where
  | present
  | shape (ty : Ty)
  | divisorNotZero
  | stepPositive (step : Value)
  | insideDomain (op : Op) (operands : List Value)
  | withinExactLimit (op : Op)
  | precisionEnough (op : Op) (operands : List Value)
  | scalePositive (measure unit : Nat) (size : ℚ)
  | listNotEmpty
  | countWhole (count : Value)
  | match_ (values : List Value)
  | keyContainsValue (r : Value)
  | keysDistinct (k k' : List Value)
  | stated (goal : Nat) (values : List Value)

/-- A source of a violation: a subject and the requirement it does not meet. -/
structure Source where
  subject : Subject
  requirement : Requirement

/-- The outcome of an expression in a frame (3.2): a value, or a violation: its sources, in the
order they were first read, without duplicates, and not none. -/
inductive Outcome where
  | val (v : Value)
  | violation (sources : List Source) (nonempty : sources ≠ [])

end Lemma.Ir
