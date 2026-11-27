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
  | date (micros : Int)
  | time (micros : Int)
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

/-- A frame (7.1): an instance and the thunks that its binders are bound to. -/
inductive Frame where
  | mk (instance_ : Instance) (binders : List Thunk)

end

/-- A place (7.1): an expression in a frame. -/
structure Place where
  frame : Frame
  expr : Expr

/-- Why there is no answer (3.2). The messages of the expression `veto` are the program's. -/
inductive Cause where
  | beyondExact
  | divisionByZero
  | stepNotPositive
  | outsideDomain
  | precisionNotEnough
  | scaleNotPositive
  | listEmpty
  | countNotWhole
  | noMatch
  | emptyKey
  | duplicateKey
  | wrongShape
  | notMicroseconds
  | dateOutOfRange
  | timeOutOfRange
  /-- A message that the program states. -/
  | program (message : Nat)

/-- The outcome of an expression in a frame (3.2): a value, no answer with the place that raised
it, or a value that is not there yet, with the keys that are open. -/
inductive Outcome where
  | val (v : Value)
  | veto (cause : Cause) (origin : Place)
  | open_ (keys : Set Key)

end Lemma.Ir
