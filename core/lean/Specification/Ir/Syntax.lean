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

/-! ## Types (4.1) -/

/-- What a range is of (4.1). -/
inductive RangeOf where
  | number
  | measure (m : Meas)
deriving DecidableEq

/-- The type of a part of a key (4.1). -/
inductive Part where
  | boolean
  | number
  | text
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
  | measure (m : Meas)
  | range (r : RangeOf)
  /-- An instance of one of some definitions. -/
  | inst (definitions : Finset Nat)
  /-- A row of the instance of the scope's frame (5.5). -/
  | row (definition : Nat)
deriving DecidableEq

/-- The type of an end of a range, as an element type. -/
def RangeOf.elem : RangeOf → Elem
  | .number => .number
  | .measure m => .measure m

/-- An element type that is no instance type. -/
def Elem.NoInstance : Elem → Prop
  | .inst _ => False
  | .row _ => False
  | _ => True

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
  /-- The external value of the member with this label (5.4), and its fallback. It is the whole
  expression of the member. -/
  | given (label : Nat) (fallback : Option Expr)
  /-- The instance of the frame. -/
  | self
  /-- A name: a member of the instance of the frame, by its label (5.2). -/
  | name (label : Nat)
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
  | member (x r : Expr)
  | and (operands : List Expr)
  | or (operands : List Expr)
  /-- The default, the branches in order, and the type: the last true branch wins. -/
  | choose (default : Expr) (branches : List (Expr × Expr)) (ty : Ty)
  /-- The program states a goal with arguments, and has no value: it stands for a value of the type
  (7.7). -/
  | violate (goal : Nat) (args : List Expr) (ty : Ty)
  /-- A list of these elements, with the type of an element it stands for. -/
  | list (elements : List Expr) (ty : Elem)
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
  /-- The size of the unit `u` of the measure `m` in the instance of the frame, once it is known to be
  greater than zero (7.11). It is no part of a program: only the places of the sizes that `unit` and
  a supplied amount read have it, in the size frame of an instance. -/
  | sizeOf (measure unit : Nat)

/-! ## Programs (5.1) -/

/-- A member: a label, a declared type, the member it is about (5.1), and an expression. A member
whose expression is `given` is about itself. -/
structure MemberDecl where
  label : Nat
  ty : Ty
  about : Nat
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
