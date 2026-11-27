module
public import Mathlib.Algebra.Order.Ring.Rat
public import Mathlib.Data.Finsupp.Basic
public import Mathlib.Data.Finset.Basic

/-! The types, the expressions and the programs of the IR (`CORE.md` 4, 5.1, 5.2).

This is the IR of `CORE.md` as it is now: one kind of expression, members, `given`, tables of
measures. Nothing here is evaluated; `Values.lean` has the values, and the rules of evaluation come
after them. -/

@[expose] public section

namespace Lemma.Ir

/-! ## Measures and dimensions (3.3) -/

/-- A dimension: whole exponents of measures that have a dimension of their own, of which finitely
many are not zero. The empty one is `0`. -/
abbrev Dimension := Nat →₀ Int

/-- What an amount is of (3.1): the ratio, or a dimension that is not empty. -/
inductive Meas where
  | ratio
  | dimension (d : Dimension)
deriving DecidableEq

/-- The measure of the duration, and that of the calendar period (3.3): the first two measures of a
program, each with a dimension of its own. -/
def durationMeasure : Nat := 0
def calendarMeasure : Nat := 1

/-- The dimension of the duration. -/
noncomputable def durationDimension : Dimension := Finsupp.single durationMeasure 1

/-! ## Types (4.1) -/

/-- What a range is of (4.1). -/
inductive RangeOf where
  | number
  | date
  | time
  | measure (m : Meas)
deriving DecidableEq

/-- The type of a part of a key (4.1). -/
inductive Part where
  | boolean
  | number
  | text
  | date
  | time
  | measure (m : Meas)
deriving DecidableEq

/-- The type of a part of a key, or of a range of two parts' kind (4.1). -/
inductive KeyPart where
  | plain (h : Part)
  | range (h : Part)
deriving DecidableEq

/-- The types of elements (4.1): what a list holds, and what a member has that is no list or table. -/
inductive Elem where
  | boolean
  | number
  | text
  | date
  | time
  | measure (m : Meas)
  | range (r : RangeOf)
  /-- An instance of one of some definitions. -/
  | inst (definitions : Finset Nat)
  /-- A row of the instance of the scope's frame (5.5). -/
  | row (definition : Nat)
deriving DecidableEq

/-- The types (4.1). -/
inductive Ty where
  | elem (e : Elem)
  | list (e : Elem)
  /-- A table with keys: instances of some definitions, by the keys they declare. -/
  | keyed (definitions : Finset Nat) (parts : List KeyPart)
deriving DecidableEq

/-! ## Expressions (5.2) -/

/-- The primitive operators (8.2). -/
inductive Op where
  | add | sub | mod | mul | div | pow
  | abs | round | floor | ceil
  | sqrt | sin | cos | tan | asin | acos | atan | log | exp
  | lt | le | gt | ge | is | not
  | toNumber | toRatio
  | textLength
deriving DecidableEq

/-- Ascending or descending (5.2). -/
inductive Direction where
  | asc
  | desc
deriving DecidableEq

/-- An expression (5.2). A binder is read by its position among the binders in scope. -/
inductive Expr where
  | boolean (b : Bool)
  | number (q : ℚ)
  /-- The code points of a text. -/
  | text (points : List Nat)
  /-- A date: whole microseconds from the origin (3.4). -/
  | date (micros : Int)
  /-- A time: the standing, in whole microseconds (3.4). -/
  | time (micros : Int)
  /-- The definition `given` (5.4), the whole expression of the member with this label: its
  constraints, each a condition over the binder that stands for the value and a message, and its
  fallback. -/
  | given (label : Nat) (constraints : List (Expr × Nat)) (fallback : Option Expr)
  /-- The instance of the frame. -/
  | self
  /-- A member of the instance of the frame, by its label. -/
  | member (label : Nat)
  /-- A binder, by its position in scope. -/
  | binder (k : Nat)
  /-- The projection of a member, with the definitions the operand may be an instance of and the
  type of the result. -/
  | project (e : Expr) (label : Nat) (definitions : Finset Nat) (ty : Ty)
  /-- An application of a definition, named, binding some of its members (5.3). -/
  | apply (definition name : Nat) (arguments : List (Nat × Expr))
  /-- One unit: each factor an instance, a measure, a unit of its table there, and an exponent. -/
  | unit (factors : List (Expr × Nat × Nat × Int))
  | prim (op : Op) (operands : List Expr)
  | range (lo hi : Expr)
  | lower (e : Expr)
  | upper (e : Expr)
  | within (x r : Expr)
  | and (operands : List Expr)
  | or (operands : List Expr)
  /-- The default, the branches in order, and the type: the last true branch wins. -/
  | choose (default : Expr) (branches : List (Expr × Expr)) (ty : Ty)
  | veto (message : Nat) (ty : Ty)
  | list (elements : List Expr)
  | append (l₁ l₂ : Expr)
  | map (l body : Expr)
  | filter (l cond : Expr)
  | sort (l key : Expr) (dir : Direction)
  | find (l cond : Expr)
  | any (l cond : Expr)
  | all (l cond : Expr)
  /-- A sum, with the type it stands for: the sum of an empty list is the zero of that type. -/
  | sum (l body : Expr) (ty : Elem)
  | product (l body : Expr)
  | top (l count : Expr)
  | first (l : Expr)
  | last (l : Expr)
  | unique (l : Expr)
  | index (l : Expr)
  | lookup (t : Expr) (keys : List Expr)

/-! ## Programs (5.1) -/

/-- A member: a label, a declared type and an expression. -/
structure MemberDecl where
  label : Nat
  ty : Ty
  expr : Expr

/-- A row of a table of units: the name of the unit, and its size. -/
structure UnitRow where
  name : Nat
  size : Expr

/-- The table of a measure that a definition holds (5.1). -/
structure Table where
  measure : Nat
  rows : List UnitRow

/-- A definition: its members, the members that are its key, in order, and its tables. -/
structure Definition where
  members : List MemberDecl
  key : List Nat
  tables : List Table

/-- A measure of the program (5.1): one with a dimension of its own, or one derived from measures,
each to a whole exponent. -/
inductive MeasureDecl where
  | own
  | derived (factors : List (Nat × Int))

/-- A program: its definitions, in order, its measures, and the root definition. -/
structure Program where
  definitions : List Definition
  measures : List MeasureDecl
  root : Nat

end Lemma.Ir
