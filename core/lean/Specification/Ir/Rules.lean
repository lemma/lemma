module
public import Specification.Ir.Primitives

/-! The rules of evaluation (`CORE.md` 7): the outcome of an expression in a frame.

`Eval c Φ e o` says that the expression `e` in the frame `Φ` has the outcome `o`, for the context
`c`: the program, the request and the working precision, with the annotations of the plan
(from which the ranking and the sites of instances follow). The rules compute nothing: a rule says which outcome
follows from the outcomes of the places it reads. A state that no rule covers is a failure of the
evaluating function, not an outcome (commitment 10); theorem 1 excludes it. -/

@[expose] public section

namespace Lemma.Ir

/-! ## The request (7.2) -/

/-- The units of the ratio (3.3). -/
inductive RatioUnit where
  | percent
  | permille

/-- The size of a unit of the ratio. -/
def RatioUnit.size : RatioUnit → ℚ
  | .percent => 1 / 100
  | .permille => 1 / 1000

/-- A request value (7.2): a boolean, a number or a text; an amount, a number with
the units it names, each in full: the path of an instance, a measure, a unit and an exponent; a range
of two values; a list of values; or a row count. -/
inductive ReqVal where
  | bool (b : Bool)
  | num (q : ℚ)
  | text (points : List Nat)
  | amount (n : ℚ) (factors : List (Key × Nat × Nat × Int))
  | ratio (n : ℚ) (u : RatioUnit)
  | range (a b : ReqVal)
  | list (items : List ReqVal)
  | rows (n : Nat)

/-! ## Annotations -/

/-- The evidence for an expression: a rank, a layer, a length and a total, and the evidence for its
parts, in the order of `Expr.parts`. The total bounds the sum of the lengths over all the frames of
the scope (6.3). -/
inductive Ann where
  | node (rank layer length total : Nat) (parts : List Ann)

instance : Inhabited Ann := ⟨.node 0 0 0 0 []⟩

def Ann.rank : Ann → Nat
  | .node r _ _ _ _ => r

def Ann.layer : Ann → Nat
  | .node _ l _ _ _ => l

def Ann.length : Ann → Nat
  | .node _ _ n _ _ => n

def Ann.total : Ann → Nat
  | .node _ _ _ t _ => t

def Ann.parts : Ann → List Ann
  | .node _ _ _ _ ps => ps

/-- The evidence of a program (6.2, 6.3): the tree of every member's expression, by the definition
and the label, and of the size of every unit, by the definition, the measure and the unit; and the
rank of every unit. -/
structure Annotations where
  member : Nat → Nat → Ann
  size : Nat → Nat → Nat → Ann
  unitRank : Nat → Nat → Nat → Nat

/-- What the plan makes of a program and its annotations (`Evidence.ofPlan`): the ranking of members
and units (6.2), the definition of the instance at a path, and the application of a name in a
definition (7.2). Nothing is given with a request or a context besides the annotations. -/
structure Evidence where
  /-- The rank of the `given` of a member: its definition and label. -/
  member : Nat → Nat → Nat
  /-- The rank of a unit: the definition, the measure and the unit. -/
  unit : Nat → Nat → Nat → Nat
  /-- The definition of the instance site at a path. -/
  site : Key → Option Nat
  /-- The application with a name in a definition: the member whose expression it is in (none for
  the size of a unit), and the expression. -/
  application : Nat → Nat → Option (Option Nat × Expr)

/-- What evaluation is of: a program, a request, the working precision, and the annotations of the
plan (6.2, 6.3). The evidence of the ranking and the sites is a function of the program and the
annotations (`Ctx.evidence`), not something a context is given. -/
structure Ctx where
  prog : Program
  req : Key → Option ReqVal
  δ : Precision
  ann : Annotations

/-! ## Accessors -/

def Instance.definition : Instance → Nat
  | .mk d _ _ => d

def Instance.path : Instance → Key
  | .mk _ p _ => p

def Instance.arguments : Instance → List (Nat × Thunk)
  | .mk _ _ a => a

/-- The argument that binds a member, if one does (5.3). -/
def Instance.argument (i : Instance) (l : Nat) : Option Thunk :=
  (i.arguments.find? (·.1 = l)).map (·.2)

/-- The frame of an instance, with no binder, for the expression of the member `l` (7.1). -/
def Instance.frame (i : Instance) (l : Nat) : Frame := .mk i [] (some l)

/-- The frame of an instance for the expression of a member, or of the size of a unit (7.1). -/
def Instance.frameOf (i : Instance) (o : Option Nat) : Frame := .mk i [] o

/-- The frame of an instance for the size of one of its units (7.11). -/
def Instance.sizeFrame (i : Instance) : Frame := .mk i [] none

def Frame.instance : Frame → Instance
  | .mk i _ _ => i

/-- The member whose expression is evaluated in the frame. -/
def Frame.owner : Frame → Option Nat
  | .mk _ _ l => l

/-- What the binders are bound to, with the positions of the elements. -/
def Frame.bound : Frame → List ((Thunk × Nat) × Expr)
  | .mk _ bs _ => bs

/-- The thunks the binders are bound to, the nearest first. -/
def Frame.binders (f : Frame) : List Thunk := f.bound.map (·.1.1)

/-- The positions of the list elements that the binders are bound to, the nearest first. -/
def Frame.positions (f : Frame) : List Nat := f.bound.map (·.1.2)

/-- The list operators that bind the binders (their expressions), the nearest first. -/
def Frame.operators (f : Frame) : List Expr := f.bound.map (·.2)

/-- The list elements that enclose a place: the operator that binds each and the position of the
element, the nearest first (3.2). -/
def Frame.enclosing (f : Frame) : List (Expr × Nat) := f.operators.zip f.positions

/-- The frame of an element: the same instance, and the binder bound to a thunk at a position of its
list (7.10). -/
def Frame.extend (f : Frame) (op : Expr) (t : Thunk) (j : Nat) : Frame :=
  .mk f.instance (((t, j), op) :: f.bound) f.owner

def Definition.member (D : Definition) (l : Nat) : Option MemberDecl :=
  D.members.find? (·.label = l)

/-- The size of the unit `u` in the table of the measure `m` that a definition holds (3.3). -/
def Definition.size (D : Definition) (m u : Nat) : Option Expr :=
  (D.tables.find? (·.measure = m)).bind fun t => (t.rows.find? (·.name = u)).map (·.size)

/-- The dimension of a measure of the program (3.3): its own, or the exponents of its factors. -/
noncomputable def Program.dimFuel (P : Program) : Nat → Nat → Dimension
  | 0, _ => 0
  | fuel + 1, m =>
    match P.measures[m]? with
    | none => 0
    | some .own => Finsupp.single m 1
    | some (.derived fs) => (fs.map fun f => f.2 • P.dimFuel fuel f.1).sum

noncomputable def Program.dim (P : Program) (m : Nat) : Dimension := P.dimFuel P.measures.length m

/-! ## Outcomes (3.2, 7.3) -/

/-- The member that an expression of a frame is about (5.1). -/
def Ctx.about (c : Ctx) (Φ : Frame) : Option Nat :=
  (c.prog.definitions[Φ.instance.definition]?).bind fun D =>
    Φ.owner.bind fun l => (D.member l).map (·.about)

/-- The subject of a violation raised at a place in a frame (3.2). -/
def Ctx.subject (c : Ctx) (Φ : Frame) : Subject := ⟨Φ.instance.path, c.about Φ, Φ.enclosing⟩

/-- A source is final when its requirement is not `present` (3.2). -/
def Source.IsFinal (s : Source) : Bool :=
  match s.requirement with
  | .present => false
  | _ => true

def Outcome.IsVal : Outcome → Bool
  | .val _ => true
  | _ => false

def Outcome.IsBool (b : Bool) : Outcome → Bool
  | .val (.bool x) => x == b
  | _ => false

/-- The outcome has no value. -/
def Outcome.NoValue (o : Outcome) : Prop := ∀ v, o ≠ .val v

def Outcome.value? : Outcome → Option Value
  | .val v => some v
  | _ => none

/-- The sources of an outcome: none for a value. -/
def Outcome.sources : Outcome → List Source
  | .val _ => []
  | .violation S _ => S

open Classical in
/-- The sources, in the order of first read, without duplicates (3.2). -/
noncomputable def Sources.dedup (ss : List Source) : List Source :=
  ss.foldl (fun acc s => if s ∈ acc then acc else acc ++ [s]) []

/-- The violation of some sources, when there is one (3.2). -/
noncomputable def violationOf (S : List Source) : Option Outcome :=
  if h : S = [] then none else some (.violation S h)

/-- The sources that the rule "all needed" gives (7.3): the final ones if there are any, otherwise
all. -/
def Sources.needed (ss : List Source) : List Source :=
  if ss.any Source.IsFinal then ss.filter Source.IsFinal else ss

/-- The sources that the rule "any may settle" gives (7.3): the `present` ones if there are any,
otherwise all. -/
def Sources.mayYet (ss : List Source) : List Source :=
  if ss.any (fun s => !s.IsFinal) then ss.filter (fun s => !s.IsFinal) else ss

/-- The violation of the operands that have none, by "all needed" (7.3). -/
noncomputable def Outcome.needed (os : List Outcome) : Option Outcome :=
  violationOf (Sources.needed (Sources.dedup (os.flatMap Outcome.sources)))

/-- The violation of the operands, by "any may settle" (7.3). -/
noncomputable def Outcome.mayYet (os : List Outcome) : Option Outcome :=
  violationOf (Sources.mayYet (Sources.dedup (os.flatMap Outcome.sources)))

/-- A strict operator (7.4): the operation on the values when every operand is one; otherwise the
violation of the operands that are, by "all needed". -/
noncomputable def strict (os : List Outcome) (f : List Value → Option Outcome) : Option Outcome :=
  if os.all Outcome.IsVal then (os.mapM Outcome.value?).bind f else Outcome.needed os

/-- What a strict operator is when an operand has no value, and the operation is not applied. -/
noncomputable def strictNoValue (os : List Outcome) : Option Outcome := Outcome.needed os

/-- `and` (absorbing `false`) and `or` (absorbing `true`), by their outcomes (7.5). -/
noncomputable def junction (absorbing : Bool) (os : List Outcome) : Option Outcome :=
  if os.any (Outcome.IsBool absorbing) then some (.val (.bool absorbing))
  else if os.all Outcome.IsVal then some (.val (.bool (!absorbing)))
  else Outcome.mayYet os

/-- The requirement that the primitive's cause is (8.2, 3.2), for an operator and its operands. -/
def Cause.requirement (op : Op) (vs : List Value) : Cause → Requirement
  | .beyondExact => .withinExactLimit op
  | .divisionByZero => .divisorNotZero
  | .stepNotPositive step => .stepPositive step
  | .outsideDomain => .insideDomain op vs
  | .precisionNotEnough => .precisionEnough op vs

/-- The violation that a rule raises: one source, about the member of the frame (7.3). -/
def Ctx.raise (c : Ctx) (Φ : Frame) (r : Requirement) : Outcome :=
  .violation [⟨c.subject Φ, r⟩] (by simp)

/-! ## Orders, keys and ranges (3.4, 7.10, 7.12) -/

/-- The order of two scalars of one ordered kind (8.1), and the key order of two texts and of two
booleans (8.1). -/
def Sc.cmp : Sc → Sc → Option Ordering
  | .num a, .num b => some (compare a b)
  | .ratio a, .ratio b => some (compare a b)
  | .bool a, .bool b => some (compare a b)
  | .text a, .text b => some (compare a b)
  | _, _ => none

/-- The scalar of a value: its operand value. -/
def scOf (v : Value) : Option Sc := (view v).map (·.1)

/-- The order of the operand values of two values. -/
def opCmp (a b : Value) : Option Ordering := do
  let x ← scOf a
  let y ← scOf b
  x.cmp y

/-- A range with its ends in order (7.12). -/
def orderedRange (a b : Value) : Value :=
  match opCmp a b with
  | some .gt => .range b a
  | _ => .range a b

/-- A part of a key matches a scalar: a range when it contains it, and any other when it is equal
to it (7.10). -/
def partMatches (part : Value) (x : Sc) : Prop :=
  match part with
  | .range lo hi =>
    ∃ l h, scOf lo = some l ∧ scOf hi = some h ∧ (l.cmp x = some .lt ∨ l.cmp x = some .eq) ∧
      x.cmp h = some .lt
  | v => scOf v = some x

/-- Two keys conflict when there are values that match both (7.10). -/
def Conflict (a b : List Value) : Prop :=
  ∃ vs : List Sc, List.Forall₂ partMatches a vs ∧ List.Forall₂ partMatches b vs

/-- The rows of a table are distinct when no two conflict. -/
def Distinct (rows : List (Instance × List Value)) : Prop :=
  rows.Pairwise fun r s => ¬ Conflict r.2 s.2

/-- A part that is a range contains no value. -/
def EmptyPart : Value → Prop
  | .range lo hi => ∃ l h, scOf lo = some l ∧ scOf hi = some h ∧ ¬ l.cmp h = some .lt
  | _ => False

/-! ## Units (3.3, 7.11) -/

open Classical in
/-- The product of the sizes of units to their exponents, as the primitives `pow` and `mul` give it,
in the order of the factors, from the accumulator: the first failing step, as the operator that
fails and its cause (7.11). -/
noncomputable def unitProduct : ℚ → List (ℚ × Int) → Except (Op × Cause) ℚ
  | acc, [] => .ok acc
  | acc, (s, k) :: rest =>
    if Fits (s ^ k) then
      (if Fits (acc * s ^ k) then unitProduct (acc * s ^ k) rest
        else .error (.mul, .beyondExact))
    else .error (.pow, .beyondExact)

open Classical in
/-- A supplied amount `n` of units: `n` times the finished product of the sizes, by the primitive
`mul` (7.8). -/
noncomputable def suppliedProduct (n : ℚ) (l : List (ℚ × Int)) : Except (Op × Cause) ℚ :=
  match unitProduct 1 l with
  | .ok p => if Fits (n * p) then .ok (n * p) else .error (.mul, .beyondExact)
  | .error e => .error e

end Lemma.Ir
