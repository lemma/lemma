module
public import Specification.Ir.Primitives

/-! The rules of evaluation: the outcome of an expression in a frame.

`Step c M π rs o` says that the place `π` reads `rs` from the memo `M` and has outcome `o` in context
`c`: the program, the request and the working precision, with the annotations of the plan
(from which the ranking and the sites of instances follow). The rules compute nothing: a rule says which outcome
follows from the outcomes of the places it reads. A state that no rule covers is a failure of the
evaluating function, not an outcome; theorem 1 excludes it. -/

@[expose] public section

namespace Lemma.Ir

/-! ## The request -/

/-- The units of the ratio. -/
inductive RatioUnit where
  | percent
  | permille

/-- The size of a unit of the ratio. -/
def RatioUnit.size : RatioUnit → ℚ
  | .percent => 1 / 100
  | .permille => 1 / 1000

/-- A request value: a boolean, a number or a text; an amount, a number with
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

/-- The evidence for an expression: a rank, a layer, and the evidence for its parts, in the order of
`Expr.parts`. -/
inductive Ann where
  | node (rank layer : Nat) (parts : List Ann)

instance : Inhabited Ann := ⟨.node 0 0 []⟩

def Ann.rank : Ann → Nat
  | .node r _ _ => r

def Ann.layer : Ann → Nat
  | .node _ l _ => l

def Ann.parts : Ann → List Ann
  | .node _ _ ps => ps

/-- The evidence of a program: the tree of every member's expression, by the definition
and the label, and of the size of every unit, by the definition, the measure and the unit; and the
rank of every unit. -/
structure Annotations where
  member : Nat → Nat → Ann
  size : Nat → Nat → Nat → Ann
  unitRank : Nat → Nat → Nat → Nat

/-- What the plan makes of a program and its annotations (`Evidence.ofPlan`): the ranking of members
and units, the definition of the instance at a path, and the application of a name in a
definition. Nothing is given with a request or a context besides the annotations. -/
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
  rowArguments : Nat → Nat → List (Nat × Nat)

/-- What evaluation is of: a program, a request, the working precision, and the annotations of the
plan. The evidence of the ranking and the sites is a function of the program and the
annotations (`Ctx.evidence`), not something a context is given. Evaluation reads nothing else: no
system clock and no implicit value; the time of a computation is data, a member like any other. -/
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

/-- The argument that binds a member, if one does. -/
def Instance.argument (i : Instance) (l : Nat) : Option Thunk :=
  (i.arguments.find? (·.1 = l)).map (·.2)

/-- The frame of an instance, with no binder, for the expression of the member `l`. -/
def Instance.frame (i : Instance) (l : Nat) : Frame := .mk i [] (some l)

/-- The frame of an instance for the expression of a member, or of the size of a unit. -/
def Instance.frameOf (i : Instance) (o : Option Nat) : Frame := .mk i [] o

/-- The frame of an instance for the size of one of its units. -/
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
element, the nearest first. -/
def Frame.enclosing (f : Frame) : List (Expr × Nat) := f.operators.zip f.positions

/-- The frame of an element: the same instance, and the binder bound to a thunk at a position of its
list. -/
def Frame.extend (f : Frame) (op : Expr) (t : Thunk) (j : Nat) : Frame :=
  .mk f.instance (((t, j), op) :: f.bound) f.owner

def Definition.member (D : Definition) (l : Nat) : Option MemberDecl :=
  D.members.find? (·.label = l)

namespace RecursiveRows

def capture (D : Definition) (i : Instance) (args : List (Nat × Nat)) :
    List (Nat × Thunk) :=
  args.filterMap fun a => (D.member a.2).map fun m =>
    (a.1, Thunk.pending m.expr (i.frame a.2))

end RecursiveRows

def Program.rowArguments (P : Program) (d l : Nat) : List (Nat × Nat) :=
  ((P.definitions[d]?).bind (·.member l)).toList.flatMap (·.rowArguments)

def Program.rowInstance (P : Program) (i : Instance) (l r j : Nat) : Instance :=
  .mk r (i.path ++ [.label l, .position j]) ((P.definitions[i.definition]?).toList.flatMap
    fun D => RecursiveRows.capture D i (P.rowArguments i.definition l))

/-- The size of the unit `u` in the table of the measure `m` that a definition holds. -/
def Definition.size (D : Definition) (m u : Nat) : Option Expr :=
  (D.tables.find? (·.measure = m)).bind fun t => (t.rows.find? (·.name = u)).map (·.size)

/-- The dimension of a measure of the program: its own, or the exponents of its factors. -/
noncomputable def Program.dimFuel (P : Program) : Nat → Nat → Dimension
  | 0, _ => 0
  | fuel + 1, m =>
    match P.measures[m]? with
    | none => 0
    | some .own => Finsupp.single m 1
    | some (.derived fs) => (fs.map fun f => f.2 • P.dimFuel fuel f.1).sum

noncomputable def Program.dim (P : Program) (m : Nat) : Dimension := P.dimFuel P.measures.length m

/-! ## Outcomes -/

/-- The member that an expression of a frame is about. -/
def Ctx.about (c : Ctx) (Φ : Frame) : Option Nat :=
  (c.prog.definitions[Φ.instance.definition]?).bind fun D =>
    Φ.owner.bind fun l => (D.member l).map (·.about)

/-- The subject of a violation raised at a place in a frame. -/
def Ctx.subject (c : Ctx) (Φ : Frame) : Subject := ⟨Φ.instance.path, c.about Φ, Φ.enclosing⟩

/-- A source is final when its requirement is not `present`. -/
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

/-- A violation holds a `present` source. -/
def Outcome.HasPresent (o : Outcome) : Prop := ∃ s ∈ o.sources, s.requirement = .present

/-- Every source of the outcome is final. -/
def Outcome.AllFinal (o : Outcome) : Prop := ∀ s ∈ o.sources, s.IsFinal = true

/-- The Boolean decision at the outer outcome. A missing requirement leaves
the comparison unresolved, even when another requirement is final. -/
def Outcome.vetoStatus : Outcome → Option Bool
  | .val _ => some false
  | .violation ss _ => if ss.all Source.IsFinal then some true else none

/-- A resolved comparison returns a Boolean. Otherwise the operand carries
its original subjects and requirements through the comparison in order. -/
def Outcome.inspectVeto (o : Outcome) : Outcome :=
  match o.vetoStatus with
  | some b => .val (.bool b)
  | none => o

open Classical in
/-- The sources, in the order of first read, without duplicates. -/
noncomputable def Sources.dedup (ss : List Source) : List Source :=
  ss.foldl (fun acc s => if s ∈ acc then acc else acc ++ [s]) []

/-- The violation of some sources, when there is one. -/
noncomputable def violationOf (S : List Source) : Option Outcome :=
  if h : S = [] then none else some (.violation S h)

/-- The violation of some outcomes: every source they hold, in the order of first read, without
duplicates; none when every outcome is a value. -/
noncomputable def Outcome.combined (os : List Outcome) : Option Outcome :=
  violationOf (Sources.dedup (os.flatMap Outcome.sources))

/-- A strict operator: the operation on the values when every operand is one; otherwise the
violation of the operands. -/
noncomputable def strict (os : List Outcome) (f : List Value → Option Outcome) : Option Outcome :=
  if os.all Outcome.IsVal then (os.mapM Outcome.value?).bind f else Outcome.combined os

/-- What a strict operator is when an operand has no value, and the operation is not applied. -/
noncomputable def strictNoValue (os : List Outcome) : Option Outcome := Outcome.combined os

/-- `and` (absorbing `false`) and `or` (absorbing `true`), by their outcomes: the absorbing value
when an operand is it, otherwise the other value when every operand is a value, otherwise the
violation of the operands. -/
noncomputable def junction (absorbing : Bool) (os : List Outcome) : Option Outcome :=
  if os.any (Outcome.IsBool absorbing) then some (.val (.bool absorbing))
  else if os.all Outcome.IsVal then some (.val (.bool (!absorbing)))
  else Outcome.combined os

/-- The requirement that the primitive's cause is, for an operator and its operands. -/
def Cause.requirement (op : Op) (vs : List Value) : Cause → Requirement
  | .beyondExact => .withinExactLimit op
  | .divisionByZero => .divisorNotZero
  | .stepNotPositive step => .stepPositive step
  | .outsideDomain => .insideDomain op vs
  | .precisionNotEnough => .precisionEnough op vs

/-- The violation that a rule raises: one source, about the member of the frame. -/
def Ctx.raise (c : Ctx) (Φ : Frame) (r : Requirement) : Outcome :=
  .violation [⟨c.subject Φ, r⟩] (by simp)

/-! ## Orders, keys and ranges -/

/-- The order of two scalars of one ordered kind, and the key order of two texts and of two
booleans. -/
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

/-- A range with its ends in order. -/
def orderedRange (a b : Value) : Value :=
  match opCmp a b with
  | some .gt => .range b a
  | _ => .range a b

/-- A part of a key matches a scalar: a range when it contains it, and any other when it is equal
to it. -/
def partMatches (part : Value) (x : Sc) : Prop :=
  match part with
  | .range lo hi =>
    ∃ l h, scOf lo = some l ∧ scOf hi = some h ∧ (l.cmp x = some .lt ∨ l.cmp x = some .eq) ∧
      x.cmp h = some .lt
  | v => scOf v = some x

/-- Two keys conflict when there are values that match both. -/
def Conflict (a b : List Value) : Prop :=
  ∃ vs : List Sc, List.Forall₂ partMatches a vs ∧ List.Forall₂ partMatches b vs

/-- The rows of a table are distinct when no two conflict. -/
def Distinct (rows : List (Instance × List Value)) : Prop :=
  rows.Pairwise fun r s => ¬ Conflict r.2 s.2

/-- A part that is a range contains no value. -/
def EmptyPart : Value → Prop
  | .range lo hi => ∃ l h, scOf lo = some l ∧ scOf hi = some h ∧ ¬ l.cmp h = some .lt
  | _ => False

/-! ## Units -/

open Classical in
/-- The product of the sizes of units to their exponents, as the primitives `pow` and `mul` give it,
in the order of the factors, from the accumulator: the first failing step, as the operator that
fails and its cause. -/
noncomputable def unitProduct : ℚ → List (ℚ × Int) → Except (Op × Cause) ℚ
  | acc, [] => .ok acc
  | acc, (s, k) :: rest =>
    if Fits (s ^ k) then
      (if Fits (acc * s ^ k) then unitProduct (acc * s ^ k) rest
        else .error (.mul, .beyondExact))
    else .error (.pow, .beyondExact)

open Classical in
/-- A supplied amount `n` of units: `n` times the finished product of the sizes, by the primitive
`mul`. -/
noncomputable def suppliedProduct (n : ℚ) (l : List (ℚ × Int)) : Except (Op × Cause) ℚ :=
  match unitProduct 1 l with
  | .ok p => if Fits (n * p) then .ok (n * p) else .error (.mul, .beyondExact)
  | .error e => .error e

end Lemma.Ir
