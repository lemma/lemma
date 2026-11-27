module
public import Specification.Ir.Primitives

/-! The rules of evaluation (`CORE.md` 7): the outcome of an expression in a frame.

`Eval c Φ e o` says that the expression `e` in the frame `Φ` has the outcome `o`, for the context
`c`: the program, the request and the working precision, with the evidence that a program is given
with (the ranking and the sites of instances). The rules compute nothing: a rule says which outcome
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

/-- A request value (7.2): a boolean, a number, a text, a date or a time; an amount, a number with
the units it names, each in full: the path of an instance, a measure, a unit and an exponent; a range
of two values; a list of values; or a row count. -/
inductive ReqVal where
  | bool (b : Bool)
  | num (q : ℚ)
  | text (points : List Nat)
  | date (n : Int)
  | time (n : Int)
  | amount (n : ℚ) (factors : List (Key × Nat × Nat × Int))
  | ratio (n : ℚ) (u : RatioUnit)
  | range (a b : ReqVal)
  | list (items : List ReqVal)
  | rows (n : Nat)

/-- What a program is given with besides itself, and the checker only checks: the ranking of
members and units (6.2), and the definition of the instance at a path, and the application of a
name in a definition (7.2). -/
structure Evidence where
  /-- The rank of the `given` of a member: its definition and label. -/
  member : Nat → Nat → Nat
  /-- The rank of a unit: the definition, the measure and the unit. -/
  unit : Nat → Nat → Nat → Nat
  /-- The definition of the instance site at a path. -/
  site : Key → Option Nat
  /-- The application with a name in a definition. -/
  application : Nat → Nat → Option Expr

/-- What evaluation is of: a program, a request, the working precision, and the evidence. -/
structure Ctx where
  prog : Program
  req : Key → Option ReqVal
  δ : Precision
  evidence : Evidence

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

/-- The frame of an instance, with no binder (7.1). -/
def Instance.frame (i : Instance) : Frame := .mk i []

def Frame.instance : Frame → Instance
  | .mk i _ => i

def Frame.binders : Frame → List Thunk
  | .mk _ bs => bs

/-- The frame of an element: the same instance, and the binder bound to a thunk (7.10). -/
def Frame.extend (f : Frame) (t : Thunk) : Frame := .mk f.instance (t :: f.binders)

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

def Outcome.IsVeto : Outcome → Bool
  | .veto .. => true
  | _ => false

def Outcome.IsOpen : Outcome → Bool
  | .open_ _ => true
  | _ => false

def Outcome.IsBool (b : Bool) : Outcome → Bool
  | .val (.bool x) => x == b
  | _ => false

/-- The outcome has no value. -/
def Outcome.NoValue (o : Outcome) : Prop := ∀ v, o ≠ .val v

def Outcome.value? : Outcome → Option Value
  | .val v => some v
  | _ => none

/-- The keys that some outcome is open for. -/
def openKeys (os : List Outcome) : Set Key := {k | ∃ ks, Outcome.open_ ks ∈ os ∧ k ∈ ks}

/-- A strict operator (7.4): the first veto; else, when some operand is open, open for the keys of
all; else the operation on the values. -/
noncomputable def strict (os : List Outcome) (f : List Value → Option Outcome) : Option Outcome :=
  match os.find? Outcome.IsVeto with
  | some v => some v
  | none =>
    if os.any Outcome.IsOpen then some (.open_ (openKeys os)) else (os.mapM Outcome.value?).bind f

/-- What a strict operator is when an operand has no value, and the operation is not applied. -/
noncomputable def strictNoValue (os : List Outcome) : Outcome :=
  match os.find? Outcome.IsVeto with
  | some v => v
  | none => .open_ (openKeys os)

/-- `and` (absorbing `false`) and `or` (absorbing `true`), by their outcomes (7.5). -/
noncomputable def junction (absorbing : Bool) (os : List Outcome) : Outcome :=
  if os.any (Outcome.IsBool absorbing) then .val (.bool absorbing)
  else if os.any Outcome.IsOpen then .open_ (openKeys os)
  else
    match os.find? Outcome.IsVeto with
    | some v => v
    | none => .val (.bool (!absorbing))

/-! ## Orders, keys and ranges (3.4, 7.10, 7.12) -/

/-- The order of two scalars of one ordered kind (8.1). -/
def Sc.cmp : Sc → Sc → Option Ordering
  | .num a, .num b => some (compare a b)
  | .ratio a, .ratio b => some (compare a b)
  | .date a, .date b => some (compare a b)
  | .time a, .time b => some (compare a b)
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
in the order of the factors: the first veto of a primitive. -/
noncomputable def unitProduct : ℚ → List (ℚ × Int) → Except Cause ℚ
  | acc, [] => .ok acc
  | acc, (s, k) :: rest =>
    if Fits (s ^ k) then
      (if Fits (acc * s ^ k) then unitProduct (acc * s ^ k) rest else .error .beyondExact)
    else .error .beyondExact

end Lemma.Ir
