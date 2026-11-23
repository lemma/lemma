import Generated.LemmaCore
import LemmaVerified.Library

/-! The rules of `CORE.md` as statements: what they say of the generated types. -/

open Aeneas Aeneas.Std Result

namespace Lemma.Rules

open answers programs planning

abbrev Kind := operators.Kind

deriving instance DecidableEq for Place, Message, VetoKind, Operator, Scope, Predicate, Provider
deriving instance DecidableEq for Amount, ListOperator, Each
deriving instance DecidableEq for operators.Kind, Branch, Argument, Binding, Origin
deriving instance DecidableEq for Site, Premise, Rejection, intake.Fault, intake.Owner

/-! ## Numbers (3.1, 8.2) -/

/-- The natural number that limbs of 32 bits are, the least first. -/
def limbs : List U32 → Nat
  | [] => 0
  | l :: ls => l.val + 2 ^ 32 * limbs ls

def natural (n : naturals.Natural) : Nat := limbs n.limbs.val

/-- The rational number that a representation stands for. -/
def rational (r : rationals.Rational) : ℚ :=
  (if r.negative then -1 else 1) * (natural r.numerator : ℚ) / (natural r.denominator : ℚ)

/-- No limb is there for nothing. -/
def Trimmed (n : naturals.Natural) : Prop := n.limbs.val.getLast? ≠ some 0#u32

/-- 8.2: the greatest number of bits of a numerator or a denominator. -/
def exactBits : Nat := 32768

/-- 8.2: the number has at most 32,768 bits. -/
def Within (n : Nat) : Prop := n < 2 ^ exactBits

/-- 8.2: the number is within the limit of exact arithmetic. -/
def Fits (q : ℚ) : Prop := Within q.num.natAbs ∧ Within q.den

/-- 3.1: the representation is of a number within the limit, in lowest terms. -/
structure Exact (r : rationals.Rational) : Prop where
  numerator : Trimmed r.numerator
  denominator : Trimmed r.denominator
  nonzero : natural r.denominator ≠ 0
  coprime : (natural r.numerator).Coprime (natural r.denominator)
  sign : natural r.numerator = 0 → r.negative = false
  within : Within (natural r.numerator) ∧ Within (natural r.denominator)

/-! ## Values (3.1) -/

mutual

/-- A value (3.1). -/
inductive Val where
  | boolean (b : Bool)
  | number (q : ℚ)
  | ratio (q : ℚ)
  /-- The instance of a frame. -/
  | instance (frame : Usize)
  | list (elements : List Thunk)

/-- An element of a list, or what a variable is bound to: a thunk (7.1). -/
inductive Thunk where
  | ready (v : Val)
  | place (p : Place)

end

def item : Item → Val
  | .Boolean b => .boolean b
  | .Number r => .number (rational r)
  | .Ratio r => .ratio (rational r)
  | .Instance i => .instance i

def element : Element → Thunk
  | .Ready i => .ready (item i)
  | .Place p => .place p

def val : Value → Val
  | .Item i => item i
  | .List es => .list (es.val.map element)

def bound : Bound → Thunk
  | .Ready v => .ready (val v)
  | .Place p => .place p

/-! ## Outcomes and analyses (3.2, 10.2), with key lists read as sets -/

/-- The reason of a veto (3.2). -/
inductive Why where
  | missing (keys : Set Place)
  | computation (message : Message)
  | invalidData (key : Place) (message : Usize)
  | user (message : Usize)

/-- An outcome (3.2). -/
inductive Out where
  | value (v : Val)
  | veto (why : Why)

/-- The set of the keys of a list. -/
def keys (v : alloc.vec.Vec Place) : Set Place := {k | k ∈ v.val}

def why : Reason → Why
  | .Missing ks => .missing (keys ks)
  | .Computation m => .computation m
  | .InvalidData k m => .invalidData k m
  | .User m => .user m

def out : Outcome → Out
  | .Value v => .value (val v)
  | .Veto r => .veto (why r)

/-- An analysis (10.2). -/
structure Reading where
  outcome : Out
  openKeys : Set Place
  askedKeys : Set Place

def reading (a : Analysis) : Reading := ⟨out a.outcome, keys a.«open», keys a.asked⟩

/-- 10.2: `A` is empty when the outcome is a value. -/
def analysis (o : Out) (K A : Set Place) : Reading :=
  match o with
  | .value _ => ⟨o, K, ∅⟩
  | .veto _ => ⟨o, K, A⟩

def settledValue (v : Val) : Reading := ⟨.value v, ∅, ∅⟩
def fixed (r : Why) : Reading := ⟨.veto r, ∅, ∅⟩

namespace Reading

def Settled (a : Reading) : Prop := a.openKeys = ∅

def isValue (a : Reading) : Prop := ∃ v, a.outcome = .value v

/-- A veto with a reason other than `missing`. -/
def hard (a : Reading) : Option Why :=
  match a.outcome with
  | .value _ => none
  | .veto (.missing _) => none
  | .veto r => some r

def missing (a : Reading) : Set Place :=
  match a.outcome with
  | .veto (.missing K) => K
  | _ => ∅

def isMissing (a : Reading) : Prop := ∃ K, a.outcome = .veto (.missing K)

def Definitive (a : Reading) : Prop := a.Settled ∧ a.hard ≠ none

def CanYield (a : Reading) : Prop := a.isValue ∨ a.askedKeys ≠ ∅

def askOrOpen (a : Reading) : Set Place :=
  match a.outcome with
  | .value _ => a.openKeys
  | .veto _ => a.askedKeys

def why? (a : Reading) : Option Why :=
  match a.outcome with
  | .value _ => none
  | .veto r => some r

def value? (a : Reading) : Option Val :=
  match a.outcome with
  | .value v => some v
  | .veto _ => none

end Reading

/-- The union of sets of a list. -/
def union (l : List (Set Place)) : Set Place := {k | ∃ s ∈ l, k ∈ s}

open Classical in
/-- 7.4: the outcome of a strict operator. -/
noncomputable def strictOut (ops : List Reading) (f : List Val → Out) : Out :=
  match (ops.filterMap Reading.hard).head? with
  | some r => .veto r
  | none =>
    if ∃ a ∈ ops, a.isMissing then .veto (.missing (union (ops.map Reading.missing)))
    else f (ops.filterMap Reading.value?)

open Classical in
/-- The operands that are read: up to and including the first that stops the walk. -/
noncomputable def readUntil (stops : Reading → Prop) : List Reading → List Reading
  | [] => []
  | a :: ops => if stops a then [a] else a :: readUntil stops ops

open Classical in
/-- Which of the operands that are read are demanded (10.1): those up to and including the
first that ends the demand. -/
noncomputable def demandUntil (ends : Reading → Prop) : List Reading → List Bool
  | [] => []
  | a :: ops => true :: if ends a then ops.map fun _ => false else demandUntil ends ops

/-- A settled veto with a reason other than `missing` stops a strict operator, and any veto
with a reason other than `missing` ends its demand. -/
def Reading.Hard (a : Reading) : Prop := a.hard ≠ none

open Classical in
/-- 10.2, `strict`. -/
noncomputable def strict (ops : List Reading) (f : List Val → Out) : Reading :=
  let rs := readUntil Reading.Definitive ops
  analysis (strictOut rs f) (union (rs.map Reading.openKeys))
    (if ∃ a ∈ rs, a.Definitive then ∅ else union (rs.map Reading.askOrOpen))

open Classical in
/-- 10.2, `branch`. -/
noncomputable def branch (c b d : Reading) : Reading :=
  if c.Settled then
    match c.outcome with
    | .value (.boolean true) => b
    | .value _ => d
    | .veto r => fixed r
  else
    analysis
      (match c.outcome with
        | .value (.boolean true) => b.outcome
        | .value _ => d.outcome
        | .veto r => .veto r)
      (c.openKeys ∪ b.openKeys ∪ d.openKeys)
      (if b.CanYield ∨ d.CanYield then
        c.openKeys ∪ (if b.CanYield then b.askedKeys else ∅)
          ∪ (if d.CanYield then d.askedKeys else ∅)
      else ∅)

/-- 7.5: the operand is the absorbing value. -/
def Reading.Absorbs (β : Bool) (a : Reading) : Prop := a.outcome = .value (.boolean β)

/-- 10.2: the operand is the absorbing value, and settled. -/
def Reading.Decides (β : Bool) (a : Reading) : Prop := a.Settled ∧ a.Absorbs β

open Classical in
/-- 7.5: the outcome of a junction with `β` absorbing. -/
noncomputable def junctionOut (β : Bool) (ops : List Reading) : Out :=
  if ∃ a ∈ ops, a.Absorbs β then .value (.boolean β)
  else match (ops.filterMap Reading.why?).head? with
    | some r => .veto r
    | none => .value (.boolean !β)

open Classical in
/-- 10.2, `junction`. -/
noncomputable def junction (β : Bool) (ops : List Reading) : Reading :=
  let rs := readUntil (Reading.Decides β) ops
  if ∃ a ∈ rs, a.Decides β then
    ⟨.value (.boolean β), ∅, ∅⟩
  else
    let K := union (rs.map Reading.openKeys)
    analysis (junctionOut β rs) K K

/-- 7.7 and 10.2, `probe`. -/
def probe (a : Reading) : Reading :=
  ⟨.value (.boolean (match a.outcome with | .value _ => false | .veto _ => true)),
    a.openKeys, ∅⟩

/-- 10.2, `dependent`, for an analysis whose outcome is a value and what is computed from it. -/
def dependent (a b : Reading) : Reading :=
  analysis b.outcome (a.openKeys ∪ b.openKeys) (a.openKeys ∪ b.askedKeys)

/-! ## Entries (7.1) -/

/-- The analysis of a place among entries. -/
noncomputable def analysisAt (entries : List Entry) (p : Place) : Reading :=
  match entries.find? (fun e => e.place = p) with
  | some e => reading e.analysis
  | none => fixed (.missing ∅)

/-- Entries read, as places with their demand. -/
def readPlaces (entries : List Entry) (reads : List Read) : List (Option Place × Bool) :=
  reads.map fun r => ((entries[r.entry.val]?).map (·.place), r.demanded)

/-! ## The program -/

/-- The definition whose instance the frames of a scope have (6.3). -/
def definitionOf : Scope → Option Usize
  | .Root => none
  | .Definition d => some d
  | .Provider d => some d
  | .Predicate d _ => some d
  | .Body _ d => some d

/-- The fields of a definition (5.1): its parameters, then its results. A field is its label, its
declared type and its term. -/
def fields (d : Definition) : List (Usize × Ty × Usize) :=
  d.parameters.val.map (fun x => (x.label, x.declared, x.term)) ++
    d.outlets.val.map (fun r => (r.label, r.declared, r.body))

/-- The first field with a label. -/
def fieldOf (d : Definition) (label : Usize) : Option (Usize × Ty × Usize) :=
  (fields d).find? (fun f => f.1 = label)

/-- The term that binds a parameter, if one does. -/
def argumentOf (arguments : List Argument) (x : Usize) : Option Usize :=
  (arguments.find? (fun a => a.parameter = x)).map (·.term)

/-- The term that binds an implicit parameter, if one does. -/
def providerOf (providers : List Provider) (g : Nat) : Option Usize :=
  (providers.find? (fun b => b.implicit.val = g)).map (·.term)

/-! ## Frames (5.4, 7.1, 7.2) -/

/-- 5.4: the providers, whose terms are in a frame, inside other bindings. -/
def bind (providers : List Provider) (frame : Usize) (outer : List Binding) : List Binding :=
  outer.mapIdx fun g b =>
    match providerOf providers g with
    | some term => .Place ⟨frame, term⟩
    | none => b

/-- 7.2: every implicit parameter has its root binding. -/
def rootBindings (p : Program) : List Binding := p.implicits.val.map fun _ => .Root

/-- 7.1, 7.9: the frames of an instance: that of its providers, then the instance frame. -/
structure IsInstance (p : Program) (frames : List Frame) (i : Usize) (d : Usize) (origin : Origin)
    (outer : List Binding) (part : Option Usize) : Prop where
  exists' : ∃ (definition : Definition) (k : Usize) (providers instance' : Frame),
    p.definitions.val[d.val]? = some definition ∧ i.val = k.val + 1 ∧
    frames[k.val]? = some providers ∧ frames[i.val]? = some instance' ∧
    providers.scope = definition.provider_scope ∧ instance'.scope = definition.scope ∧
    providers.instance = i ∧ instance'.instance = i ∧
    providers.origin = origin ∧ instance'.origin = origin ∧
    providers.part = part ∧ instance'.part = part ∧
    providers.implicits.val = outer ∧
    instance'.implicits.val = bind definition.providers.val k outer ∧
    providers.variables.val = [] ∧ instance'.variables.val = []

/-- 7.2: the frames of the root: that of the root binding terms, then those of the root
instance. -/
structure IsRoot (p : Program) (frames : List Frame) : Prop where
  root : ∃ f, frames[0]? = some f ∧ f.scope = 0#usize ∧ f.implicits.val = rootBindings p ∧
    f.part = some 0#usize ∧ f.variables.val = []
  instance' : IsInstance p frames 2#usize p.root .Root (rootBindings p) (some 1#usize)

/-- 7.8: the frame for the predicates of the parameter of a place. -/
def IsPredicate (frames : List Frame) (k : Usize) (place : Place) (scope : Usize) (v : Val) :
    Prop :=
  ∃ f instance' : Frame, frames[k.val]? = some f ∧ frames[place.frame.val]? = some instance' ∧
    f.scope = scope ∧ f.instance = place.frame ∧ f.origin = .Predicate place ∧
    f.implicits.val = instance'.implicits.val ∧ f.part = instance'.part ∧
    ∃ w, f.variables.val = [.Ready w] ∧ val w = v

/-- 7.8: the frames of the instances of the rows of the request value at a place. -/
def AreRows (p : Program) (frames : List Frame) (is : List Usize) (d : Usize) (place : Place)
    (outer : List Binding) (rows : List Usize) : Prop :=
  is.length = rows.length ∧ ∀ (j : Usize) (i : Usize) (n : Usize), is[j.val]? = some i →
    rows[j.val]? = some n → IsInstance p frames i d (.Row place j) outer (some n)

/-- 7.10: the frame for an element of the list operator at a place. -/
def IsElement (frames : List Frame) (k : Usize) (place : Place) (j : Usize) (scope : Usize)
    (e : Thunk) : Prop :=
  ∃ f caller : Frame, frames[k.val]? = some f ∧ frames[place.frame.val]? = some caller ∧
    f.scope = scope ∧ f.instance = caller.instance ∧ f.origin = .Element place j ∧
    f.implicits.val = caller.implicits.val ∧ f.part = caller.part ∧
    ∃ b, f.variables.val = caller.variables.val ++ [b] ∧ bound b = e

/-- 7.10: the frames for the elements of the list operator at a place. -/
def AreElements (frames : List Frame) (ks : List Usize) (place : Place) (scope : Usize)
    (es : List Thunk) : Prop :=
  ks.length = es.length ∧ ∀ (j : Usize) (k : Usize) (e : Thunk), ks[j.val]? = some k →
    es[j.val]? = some e → IsElement frames k place j scope e

/-! ## The rules of the terms (7 and 10.3)

Each gives the analysis of a place and what it reads, from the analyses of other places. -/

abbrev Analyses := Place → Reading

/-- A number within the limit, or the veto beyond it (8.2). -/
noncomputable def exact (kind : ℚ → Val) (q : ℚ) : Out :=
  open Classical in
  if Fits q then .value (kind q) else .veto (.computation .BeyondExact)

/-- A whole multiple of a step, or the veto of a step that is not positive (8.2). -/
noncomputable def stepped (kind : ℚ → Val) (round : ℚ → Int) (q step : ℚ) : Out :=
  open Classical in
  if 0 < step then exact kind (round (q / step) * step)
  else .veto (.computation .StepNotPositive)

/-- The nearest integer, an exact half away from zero (8.2). -/
def nearest (q : ℚ) : Int := if 0 ≤ q then ⌊q + 1 / 2⌋ else ⌈q - 1 / 2⌉

/-- A quotient, or the veto of a zero divisor (8.2). -/
noncomputable def divided (kind : ℚ → Val) (result : ℚ) (divisor : ℚ) : Out :=
  open Classical in
  if divisor = 0 then .veto (.computation .DivisionByZero) else exact kind result

/-- The operators on one kind of number (8.2): `kind` is the kind of the values. -/
noncomputable def arithmetic (kind : ℚ → Val) : Operator → ℚ → ℚ → Option Out
  | .Add, a, b => some (exact kind (a + b))
  | .Subtract, a, b => some (exact kind (a - b))
  | .Modulo, a, b => some (divided kind (a - b * ⌊a / b⌋) b)
  | .Round, a, b => some (stepped kind nearest a b)
  | .Floor, a, b => some (stepped kind Int.floor a b)
  | .Ceiling, a, b => some (stepped kind Int.ceil a b)
  | .Less, a, b => some (.value (.boolean (decide (a < b))))
  | .AtMost, a, b => some (.value (.boolean (decide (a ≤ b))))
  | .Greater, a, b => some (.value (.boolean (decide (b < a))))
  | .AtLeast, a, b => some (.value (.boolean (decide (b ≤ a))))
  | .Is, a, b => some (.value (.boolean (decide (a = b))))
  | _, _, _ => none

/-- The operators on one number (8.2). -/
noncomputable def single (kind : ℚ → Val) : Operator → ℚ → Option Out
  | .Absolute, a => some (.value (kind |a|))
  | .Round, a => some (stepped kind nearest a 1)
  | .Floor, a => some (stepped kind Int.floor a 1)
  | .Ceiling, a => some (stepped kind Int.ceil a 1)
  | _, _ => none

/-- 7.10: the first elements of a list, as many as a number says. -/
noncomputable def top (es : List Thunk) (q : ℚ) : Out :=
  open Classical in
  if ∃ n : ℕ, q = n then .value (.list (es.take q.num.toNat))
  else .veto (.computation .CountNotWhole)

/-- 8.2: a primitive applied to values; none where the operator table has no row. -/
noncomputable def apply : Operator → List Val → Option Out
  | .Append, [.list a, .list b] => some (.value (.list (a ++ b)))
  | .Top, [.list es, .number q] => some (top es q)
  | .Not, [.boolean b] => some (.value (.boolean !b))
  | .Is, [.boolean a, .boolean b] => some (.value (.boolean (a == b)))
  | .ToNumber, [.ratio a] => some (.value (.number a))
  | .ToRatio, [.number a] => some (.value (.ratio a))
  | .Multiply, [.ratio a, .ratio b] => some (exact .ratio (a * b))
  | .Multiply, [.number a, .number b] => some (exact .number (a * b))
  | .Multiply, [.number a, .ratio b] => some (exact .number (a * b))
  | .Multiply, [.ratio a, .number b] => some (exact .number (a * b))
  | .Divide, [.number a, .number b] => some (divided .number (a / b) b)
  | .Divide, [.number a, .ratio b] => some (divided .number (a / b) b)
  | .Divide, [.ratio a, .number b] => some (divided .ratio (a / b) b)
  | .Divide, [.ratio a, .ratio b] => some (divided .ratio (a / b) b)
  | op, [.number a, .number b] => arithmetic .number op a b
  | op, [.ratio a, .ratio b] => arithmetic .ratio op a b
  | op, [.number a] => single .number op a
  | op, [.ratio a] => single .ratio op a
  | _, _ => none

/-- 7.4, 7.11: a primitive with its operand places. -/
noncomputable def primitive (α : Analyses) (op : Operator) (operands : List Place) : Reading :=
  strict (operands.map α) fun vs => (apply op vs).getD (.veto (.missing ∅))

/-- The operands a walk reads, with their demand. -/
noncomputable def walkReads (α : Analyses) (stops ends : Reading → Prop)
    (operands : List Place) : List (Place × Bool) :=
  operands.zip (demandUntil ends (readUntil stops (operands.map α)))

noncomputable def primitiveReads (α : Analyses) (operands : List Place) : List (Place × Bool) :=
  walkReads α Reading.Definitive Reading.Hard operands

/-- 7.5: a junction with its operand places. -/
noncomputable def junctionOf (α : Analyses) (β : Bool) (operands : List Place) : Reading :=
  junction β (operands.map α)

noncomputable def junctionReads (α : Analyses) (β : Bool) (operands : List Place) :
    List (Place × Bool) :=
  walkReads α (Reading.Decides β) (Reading.Absorbs β) operands

/-- 7.6, 7.10: what a choice without a true branch is: its default, or no match. -/
def ending (α : Analyses) : Option Place → Reading
  | some d => α d
  | none => fixed (.computation .NoMatch)

def endingReads (d : Option Place) (w : Bool) : List (Place × Bool) :=
  match d with
  | some d => [(d, w)]
  | none => []

/-- 7.6: a choice, its branches from last to first. -/
noncomputable def choose (α : Analyses) : List (Place × Place) → Option Place → Reading
  | [], d => ending α d
  | (c, b) :: rest, d => branch (α c) (α b) (choose α rest d)

open Classical in
/-- 7.6, 10.1, 10.2: what a choice reads. `w` says whether evaluation gets this far. -/
noncomputable def chooseReads (α : Analyses) : List (Place × Place) → Option Place → Bool →
    List (Place × Bool)
  | [], d, w => endingReads d w
  | (c, b) :: rest, d, w =>
    let yes := (α c).outcome = .value (.boolean true)
    let no := ∃ v, (α c).outcome = .value v ∧ v ≠ .boolean true
    (c, w) ::
      if (α c).Settled then
        if yes then [(b, w)] else if no then chooseReads α rest d w else []
      else (b, w && decide yes) :: chooseReads α rest d (w && decide no)

/-- 7.7: a veto term. -/
def veto : VetoKind → Usize → Reading
  | .User, m => fixed (.user m)
  | .Computation, m => fixed (.computation (.Program m))

/-- The value of a request value that is no list (7.8). -/
def givenItem : GivenItem → Val
  | .Boolean b => .boolean b
  | .Number r => .number (rational r)
  | .Ratio r => .ratio (rational r)

/-- The instance that a term has as its value. -/
def instanceOf (a : Reading) : Option Usize :=
  match a.outcome with
  | .value (.instance i) => some i
  | _ => none

/-- The definition of the instance of a frame. -/
def definitionAt (p : Program) (frames : List Frame) (φ : Usize) : Option Definition := do
  let frame ← frames[φ.val]?
  let scope ← p.scopes.val[frame.scope.val]?
  let d ← definitionOf scope
  p.definitions.val[d.val]?

/-- What a parameter is before its predicates: its analysis, what it reads, and whether the
request gives its value. -/
structure Raw where
  reading : Reading
  reads : List (Place × Bool)
  provided : Bool

/-- 7.8: the argument that binds a parameter of the instance of a frame. -/
def argumentPlace (p : Program) (frame : Frame) (x : Usize) : Option Place :=
  match frame.origin with
  | .Application place =>
    match p.terms.val[place.term.val]? with
    | some node =>
      match node.term with
      | .Apply application =>
        (argumentOf application.arguments.val x).map (fun t => ⟨place.frame, t⟩)
      | _ => none
    | none => none
  | _ => none

/-- 7.8: the value that the request gives a parameter of the instance of a frame. -/
def provided (request : Request) (frame : Frame) (x : Usize) : Option Given := do
  let n ← frame.part
  let part ← request.parts.val[n.val]?
  let value ← part.values.val[x.val]?
  value

/-- 7.8: the cases of reading a parameter, before its predicates. -/
noncomputable def raw (p : Program) (request : Request) (α : Analyses) (frame : Frame)
    (parameter : Parameter) (place : Place) (x : Usize) : Raw :=
  let value : Place := ⟨place.frame, parameter.given⟩
  match argumentPlace p frame x with
  | some a => ⟨α a, [(a, true)], false⟩
  | none =>
    match provided request frame x with
    | some _ => ⟨α value, [(value, true)], true⟩
    | none =>
      match parameter.default with
      | some t => ⟨α ⟨place.frame, t⟩, [(⟨place.frame, t⟩, true)], false⟩
      | none => ⟨α value, [(value, true)], false⟩

/-- 4.1: the definition whose instances the rows of a list type are. -/
def rowDefinition (T : Ty) : Option Usize :=
  match T.list, T.base with
  | some _, .Row d => some d
  | some _, .Instance ds => match ds.val with
    | [d] => some d
    | _ => none
  | _, _ => none

/-- 7.8, 10.3: the place of the request value of a parameter. -/
def GivenRule (p : Program) (request : Request) (frames : List Frame) (place : Place) (x : Usize)
    (a : Reading) (reads : List (Place × Bool)) : Prop :=
  ∃ frame definition parameter, frames[place.frame.val]? = some frame ∧
    definitionAt p frames place.frame = some definition ∧
    definition.parameters.val[x.val]? = some parameter ∧ reads = [] ∧
    match provided request frame x with
    | some (.Item i) => a = settledValue (givenItem i)
    | some (.List is) => a = settledValue (.list (is.val.map fun i => .ready (givenItem i)))
    | some (.Rows rows) => ∃ d is, rowDefinition parameter.declared = some d ∧
        AreRows p frames is d place frame.implicits.val rows.val ∧
        a = settledValue (.list (is.map fun i => .ready (.instance i)))
    | none =>
      let key : Place := ⟨place.frame, parameter.term⟩
      if parameter.declared.list = none then a = ⟨.veto (.missing {key}), {key}, {key}⟩
      else a = settledValue (.list [])

/-- 7.8: the reason of a predicate that is false. -/
def refusal (place : Place) (provided : Bool) (message : Usize) : Why :=
  if provided then .invalidData place message else .computation (.Program message)

open Classical in
/-- 7.8 and 10.3: the check of a predicate. -/
noncomputable def check (r : Why) (a : Reading) : Reading :=
  if a.outcome = .value (.boolean false) then ⟨.veto r, a.openKeys, a.openKeys⟩ else a

/-- 7.8, 10.3: the place of a parameter. -/
def ParameterRule (p : Program) (request : Request) (frames : List Frame) (α : Analyses)
    (place : Place) (x : Usize) (a : Reading) (reads : List (Place × Bool)) : Prop :=
  ∃ frame definition parameter, frames[place.frame.val]? = some frame ∧
    definitionAt p frames place.frame = some definition ∧
    definition.parameters.val[x.val]? = some parameter ∧
    let r := raw p request α frame parameter place x
    (((∀ v, r.reading.outcome ≠ .value v) ∨ parameter.predicates.val = []) ∧
      a = r.reading ∧ reads = r.reads) ∨
    (∃ v k, r.reading.outcome = .value v ∧ parameter.predicates.val ≠ [] ∧
      IsPredicate frames k place parameter.scope v ∧
      let cs : List Place := parameter.predicates.val.map fun c => ⟨k, c.condition⟩
      let checks := parameter.predicates.val.map fun c =>
        check (refusal place r.provided c.message) (α ⟨k, c.condition⟩)
      a = dependent r.reading (strict checks fun _ => .value v) ∧
      reads = r.reads ++
        cs.zip (demandUntil Reading.Hard (readUntil Reading.Definitive checks)))

/-- 7.9: a projection. -/
def ProjectRule (p : Program) (frames : List Frame) (α : Analyses) (operand : Place)
    (label : Usize) (a : Reading) (reads : List (Place × Bool)) : Prop :=
  match instanceOf (α operand) with
  | none => a = α operand ∧ reads = [(operand, true)]
  | some i => ∃ definition f, definitionAt p frames i = some definition ∧
      fieldOf definition label = some f ∧
      a = dependent (α operand) (α ⟨i, f.2.2⟩) ∧
      reads = [(operand, true), (⟨i, f.2.2⟩, true)]

/-- 7.9: a read of another place. -/
def Follows (α : Analyses) (place : Place) (a : Reading) (reads : List (Place × Bool)) : Prop :=
  a = α place ∧ reads = [(place, true)]

/-- 7.9: the instance of an application. -/
def ApplyRule (p : Program) (request : Request) (frames : List Frame) (place : Place)
    (application : Application) (a : Reading) (reads : List (Place × Bool)) : Prop :=
  ∃ frame i, frames[place.frame.val]? = some frame ∧ a = settledValue (.instance i) ∧ reads = [] ∧
    IsInstance p frames i application.definition (.Application place)
      (bind application.providers.val place.frame frame.implicits.val)
      (do
        let n ← frame.part
        let part ← request.parts.val[n.val]?
        let child ← part.children.val[application.name.val]?
        child)

/-- 7.10: the key of a sort as a number. -/
def sortKey : Val → ℚ
  | .number q => q
  | .ratio q => q
  | _ => 0

open Classical in
/-- 7.10: an element among sorted ones, after those with an equal key. -/
noncomputable def insertElement (descending : Bool) (x : Val × Thunk) :
    List (Val × Thunk) → List (Val × Thunk)
  | [] => [x]
  | y :: ys =>
    if (if descending then sortKey y.1 < sortKey x.1 else sortKey x.1 < sortKey y.1) then
      x :: y :: ys
    else y :: insertElement descending x ys

/-- 7.10: elements sorted by their keys, those with equal keys in their order. -/
noncomputable def sortElements (descending : Bool) (es : List Thunk) (keys : List Val) :
    List Thunk :=
  ((keys.zip es).foldl (fun sorted x => insertElement descending x sorted) []).map (·.2)

open Classical in
/-- 7.10: the elements whose condition is true. -/
noncomputable def keepElements (es : List Thunk) (conditions : List Val) : List Thunk :=
  ((conditions.zip es).filter fun x => x.1 = .boolean true).map (·.2)

/-- 7.10: a left fold of a primitive. -/
noncomputable def foldOut (op : Operator) (first : Val) (vs : List Val) : Out :=
  vs.foldl (fun total v =>
    match total with
    | .value a => (apply op [a, v]).getD (.veto (.missing ∅))
    | .veto r => .veto r) (.value first)

/-- A number as a value. -/
def amount : Amount → ℚ → Val
  | .Number, q => .number q
  | .Ratio, q => .ratio q

/-- 7.10, 10.3: a list operator over the elements of its list: their places, the places of the
bodies, and of the elements. -/
noncomputable def eachOf (α : Analyses) (op : ListOperator) (es : List Thunk) (ks : List Usize)
    (body : Usize) : Reading × List (Place × Bool) :=
  let ps : List Place := ks.map (⟨·, body⟩)
  match op with
  | .Map => (settledValue (.list (ps.map .place)), [])
  | .Filter => (strict (ps.map α) fun vs => .value (.list (keepElements es vs)),
      primitiveReads α ps)
  | .Sort descending => (strict (ps.map α) fun vs => .value (.list (sortElements descending es vs)),
      primitiveReads α ps)
  | .Find y =>
    let cs : List (Place × Place) := ks.map fun k => (⟨k, body⟩, ⟨k, y⟩)
    (choose α cs none, chooseReads α cs none true)
  | .Junction β => (junctionOf α β ps, junctionReads α β ps)
  | .Sum kind => (strict (ps.map α) fun vs => foldOut .Add (amount kind 0) vs, primitiveReads α ps)
  | .Product kind => (strict (ps.map α) fun vs =>
      if vs = [] then .veto (.computation .ListEmpty) else foldOut .Multiply (amount kind 1) vs,
      primitiveReads α ps)

/-- 7.10, 10.3: a list operator at a place. -/
def EachRule (frames : List Frame) (α : Analyses) (place : Place) (each : Each) (a : Reading)
    (reads : List (Place × Bool)) : Prop :=
  let list : Place := ⟨place.frame, each.list⟩
  match (α list).outcome with
  | .value (.list es) => ∃ ks, AreElements frames ks place each.scope es ∧
      let r := eachOf α each.operator es ks each.body
      a = dependent (α list) r.1 ∧ reads = (list, true) :: r.2
  | _ => a = α list ∧ reads = [(list, true)]

/-- 7.9: a thunk that is forced. -/
def force (α : Analyses) : Thunk → Reading × List (Place × Bool)
  | .ready v => (settledValue v, [])
  | .place p => (α p, [(p, true)])

/-- 7.10, 10.3: the first or the last element of a list. -/
def EndRule (α : Analyses) (list : Place) (last : Bool) (a : Reading)
    (reads : List (Place × Bool)) : Prop :=
  match (α list).outcome with
  | .value (.list es) =>
    let r := match (if last then es.getLast? else es.head?) with
      | some e => force α e
      | none => (fixed (.computation .ListEmpty), [])
    a = dependent (α list) r.1 ∧ reads = (list, true) :: r.2
  | _ => a = α list ∧ reads = [(list, true)]

/-- 7 and 10.3: the rule of the term of a place. -/
noncomputable def Rule (p : Program) (request : Request) (frames : List Frame) (α : Analyses)
    (place : Place) (a : Reading) (reads : List (Place × Bool)) : Term → Prop
  | .Boolean b => a = settledValue (.boolean b) ∧ reads = []
  | .Number r => a = settledValue (.number (rational r)) ∧ reads = []
  | .Ratio r => a = settledValue (.ratio (rational r)) ∧ reads = []
  | .Parameter x => ParameterRule p request frames α place x a reads
  | .Read l => ∃ frame definition f, frames[place.frame.val]? = some frame ∧
      definitionAt p frames frame.instance = some definition ∧
      (fields definition)[l.val]? = some f ∧ Follows α ⟨frame.instance, f.2.2⟩ a reads
  | .Given x => GivenRule p request frames place x a reads
  | .Binder k => ∃ frame b, frames[place.frame.val]? = some frame ∧
      frame.variables.val[k.val]? = some b ∧ (a, reads) = force α (bound b)
  | .Implicit g => ∃ frame b, frames[place.frame.val]? = some frame ∧
      frame.implicits.val[g.val]? = some b ∧
      match b with
      | .Place place' => Follows α place' a reads
      | .Root => ∃ i, p.implicits.val[g.val]? = some i ∧ Follows α ⟨0#usize, i.root⟩ a reads
  | .Project e label _ => ProjectRule p frames α ⟨place.frame, e⟩ label a reads
  | .Apply application => ApplyRule p request frames place application a reads
  | .Primitive op es =>
    let ps := es.val.map (⟨place.frame, ·⟩)
    a = primitive α op ps ∧ reads = primitiveReads α ps
  | .Junction β es =>
    let ps := es.val.map (⟨place.frame, ·⟩)
    a = junctionOf α β ps ∧ reads = junctionReads α β ps
  | .Choose d bs =>
    let ps := (bs.val.map fun b =>
      (⟨place.frame, b.condition⟩, ⟨place.frame, b.body⟩)).reverse
    a = choose α ps (some ⟨place.frame, d⟩) ∧
      reads = chooseReads α ps (some ⟨place.frame, d⟩) true
  | .Veto k m => a = veto k m ∧ reads = []
  | .Probe e => a = probe (α ⟨place.frame, e⟩) ∧ reads = [(⟨place.frame, e⟩, true)]
  | .List es => a = settledValue (.list (es.val.map fun e => .place ⟨place.frame, e⟩)) ∧ reads = []
  | .Each each => EachRule frames α place each a reads
  | .End last list => EndRule α ⟨place.frame, list⟩ last a reads

/-- 7.1: an answer for a program, a request and the root places (7.2). -/
structure IsAnswer (p : Program) (request : Request) (answer : Answer) : Prop where
  root : IsRoot p answer.frames.val
  /-- Every place has at most one entry. -/
  once : (answer.entries.val.map (·.place)).Nodup
  /-- Every place an entry reads has an entry earlier in the sequence. -/
  before : ∀ i (h : i < answer.entries.val.length), ∀ r ∈ (answer.entries.val[i]).reads.val,
    r.entry.val < i
  /-- Every entry is what the rule of its term gives. -/
  ruled : ∀ e ∈ answer.entries.val, ∃ node frame,
    p.terms.val[e.place.term.val]? = some node ∧
    answer.frames.val[e.place.frame.val]? = some frame ∧ frame.scope = node.scope ∧
    ∃ reads, readPlaces answer.entries.val e.reads.val = reads.map (fun r => (some r.1, r.2)) ∧
      Rule p request answer.frames.val (analysisAt answer.entries.val) e.place
        (reading e.analysis) reads node.term
  /-- Every result of the root definition has an entry. -/
  outlets : ∀ d, p.definitions.val[p.root.val]? = some d →
    answer.outlets.val.length = d.outlets.val.length ∧
    ∀ (i : Nat) (o : Outlet), d.outlets.val[i]? = some o →
      ∃ n : Usize, answer.outlets.val[i]? = some n ∧
        (answer.entries.val[n.val]?).map (·.place) = some (⟨2#usize, o.body⟩ : Place)

/-! ## Types (4) -/

/-- 4.2: `≼` on what types are but for their lists. -/
inductive BaseFits : Base → Base → Prop
  | boolean : BaseFits .Boolean .Boolean
  | number : BaseFits .Number .Number
  | ratio : BaseFits .Ratio .Ratio
  | instance' {a b} : (∀ d ∈ a.val, d ∈ b.val) → BaseFits (.Instance a) (.Instance b)
  | row {d} : BaseFits (.Row d) (.Row d)
  | rowInstance {d b} : d ∈ b.val → BaseFits (.Row d) (.Instance b)

/-- 4.2: `≼` on the lengths of lists. -/
def ListFits : Option Usize → Option Usize → Prop
  | none, none => True
  | some n, some m => n.val ≤ m.val
  | _, _ => False

/-- 4.2: `T ≼ T'`. -/
def Subtype (a b : Ty) : Prop := ListFits a.list b.list ∧ BaseFits a.base b.base

def baseKind : Base → Option Kind
  | .Boolean => some .Boolean
  | .Number => some .Number
  | .Ratio => some .Ratio
  | .Instance _ => none
  | .Row _ => none

/-- The kind of a type that is a boolean or a scalar. -/
def kindOfType (T : Ty) : Option Kind := if T.list = none then baseKind T.base else none

/-- The type has no row. -/
def Rowless (T : Ty) : Prop := ∀ d, T.base ≠ .Row d

/-- 4.3: the type names definitions of the program, and rows of the definition only. -/
def WellFormedType (p : Program) (d : Option Usize) (T : Ty) : Prop :=
  match T.base with
  | .Instance ds => ∀ d ∈ ds.val, d.val < p.definitions.val.length
  | .Row d' => d = some d'
  | _ => True

/-- The type is an instance type. -/
def IsInstanceType (T : Ty) : Prop := T.list = none ∧ ∃ ds, T.base = .Instance ds

/-- The greatest length of the lists of a type. -/
def lengthOf (T : Ty) : Nat := match T.list with
  | some n => n.val
  | none => 0

/-- 4.2: the element type of a list type `≼` a type. -/
def ElementFits (a b : Ty) : Prop := a.list ≠ none ∧ b.list = none ∧ BaseFits a.base b.base

/-- 4.2: a type `≼` the element type of a list type. -/
def ItemFits (a b : Ty) : Prop := a.list = none ∧ b.list ≠ none ∧ BaseFits a.base b.base

/-! ## The premises of terms (6.1 to 6.3) -/

def HasScope (p : Program) (e : Usize) (scope : Usize) : Prop :=
  ∃ node, p.terms.val[e.val]? = some node ∧ node.scope = scope

def HasRankBelow (p : Program) (e : Usize) (rank : Usize) : Prop :=
  ∃ node, p.terms.val[e.val]? = some node ∧ node.rank.val < rank.val

/-- A rank and a layer (6.2). -/
structure Level where
  rank : Nat
  layer : Nat

def levelOf (node : Node) : Level := ⟨node.rank.val, node.layer.val⟩

def Level.Below (a b : Level) : Prop := a.rank < b.rank ∨ (a.rank = b.rank ∧ a.layer < b.layer)

def Level.AtMost (a b : Level) : Prop := a.rank < b.rank ∨ (a.rank = b.rank ∧ a.layer ≤ b.layer)

/-- 6.2: the term is below the level. -/
def IsBelow (p : Program) (e : Usize) (l : Level) : Prop :=
  ∃ node, p.terms.val[e.val]? = some node ∧ (levelOf node).Below l

/-- 6.2: what a variable is bound to is below this. -/
def variableLevel (v : Variable) : Level := ⟨v.rank.val, v.layer.val⟩

/-- 6.3: `Γ ⊢ e ≼ T`. -/
def HasType (p : Program) (e : Usize) (T : Ty) : Prop :=
  ∃ node, p.terms.val[e.val]? = some node ∧ Subtype node.ty T

def HasKind (p : Program) (e : Usize) (k : Kind) : Prop :=
  ∃ node, p.terms.val[e.val]? = some node ∧ kindOfType node.ty = some k

/-- The parts of a term (5.2). -/
def parts : Term → List Usize
  | .Project e _ _ => [e]
  | .Primitive _ es => es.val
  | .Junction _ es => es.val
  | .Choose d bs => d :: bs.val.flatMap (fun b => [b.condition, b.body])
  | .Probe e => [e]
  | .List es => es.val
  | .Each each => [each.list]
  | .End _ list => [list]
  | _ => []

/-- The definition of a scope, when both are of the program. -/
def scopeDefinition (p : Program) (scope : Usize) : Option Definition := do
  let s ← p.scopes.val[scope.val]?
  let d ← definitionOf s
  p.definitions.val[d.val]?

/-- The parameter whose place, or whose predicates, a scope is for. -/
def scopeParameter (p : Program) : Scope → Usize → Option Parameter
  | .Definition d, x => do
    let definition ← p.definitions.val[d.val]?
    definition.parameters.val[x.val]?
  | _, _ => none

/-- The variables of a scope. -/
def variablesOf (p : Program) (scope : Usize) : List Variable :=
  match p.variables.val[scope.val]? with
  | some vs => vs.val
  | none => []

/-- 6.1: arguments are terms of the scope, in the order of their parameters. -/
def ArgumentsScoped (p : Program) (callee : Definition) (scope : Usize)
    (arguments : List Argument) : Prop :=
  (∀ a ∈ arguments, HasScope p a.term scope ∧
    a.parameter.val < callee.parameters.val.length) ∧
  arguments.Pairwise (fun a b => a.parameter.val < b.parameter.val)

/-- 6.1: providers are terms of the scope, in the order of their implicit parameters. -/
def ProvidersScoped (p : Program) (scope : Usize) (providers : List Provider) : Prop :=
  (∀ b ∈ providers, HasScope p b.term scope ∧ b.implicit.val < p.implicits.val.length) ∧
  providers.Pairwise (fun a b => a.implicit.val < b.implicit.val)

/-- 6.1, 6.2: an application is of a definition listed before the one it is in, and its name is
its position in the list of its applications. -/
def ApplicationScoped (p : Program) (e : Usize) (scope : Scope) (application : Application) :
    Prop :=
  (∀ t d, scope ≠ .Body t d) ∧
  match definitionOf scope with
  | none => application.definition.val < p.definitions.val.length ∧
      p.applications.val[application.name.val]? = some e
  | some d => application.definition.val < d.val ∧ ∃ definition,
      p.definitions.val[d.val]? = some definition ∧
      definition.applications.val[application.name.val]? = some e

/-- 6.1: the body of a list operator has a scope of its own, with one variable more. The term
of the element of a `find` is that variable. -/
def EachScoped (p : Program) (e : Usize) (outer : Usize) (scope : Scope) (each : Each) : Prop :=
  (∃ d, definitionOf scope = some d ∧ p.scopes.val[each.scope.val]? = some (.Body e d)) ∧
  outer.val < each.scope.val ∧ HasScope p each.body each.scope ∧
  (variablesOf p each.scope).length = (variablesOf p outer).length + 1 ∧
  match each.operator with
  | .Find y => HasScope p y each.scope ∧ ∃ node k, p.terms.val[y.val]? = some node ∧
      node.term = .Binder k ∧ k.val = (variablesOf p outer).length
  | _ => True

/-- 6.1, for one term. -/
def Scoped (p : Program) (e : Usize) (node : Node) : Prop :=
  ∃ scope, p.scopes.val[node.scope.val]? = some scope ∧
  (∀ a ∈ parts node.term, HasScope p a node.scope) ∧
  match node.term with
  | .Parameter x => ∃ parameter, scopeParameter p scope x = some parameter ∧ parameter.term = e
  | .Read l => ∃ definition, scopeDefinition p node.scope = some definition ∧
      l.val < (fields definition).length
  | .Given x => ∃ parameter, scopeParameter p scope x = some parameter ∧ parameter.given = e
  | .Binder k => k.val < (variablesOf p node.scope).length
  | .Implicit g => g.val < p.implicits.val.length
  | .Project _ label ds => ∀ d ∈ ds.val, ∃ definition, p.definitions.val[d.val]? = some definition ∧
      fieldOf definition label ≠ none
  | .Apply application => ApplicationScoped p e scope application ∧
      ProvidersScoped p node.scope application.providers.val ∧
      ∃ callee, p.definitions.val[application.definition.val]? = some callee ∧
        ArgumentsScoped p callee node.scope application.arguments.val
  | .Veto _ m => m.val < p.messages.val
  | .Each each => EachScoped p e node.scope scope each
  | _ => True

/-- 6.2: providers have a lower rank than the implicit parameters they bind. -/
def ProvidersRanked (p : Program) (providers : List Provider) : Prop :=
  ∀ b ∈ providers, ∃ i, p.implicits.val[b.implicit.val]? = some i ∧ HasRankBelow p b.term i.rank

/-- 6.2: the rank of a field read in another instance: lower, or not higher in a row. -/
def HasFieldRank (p : Program) (e : Usize) (rank : Usize) (T : Ty) : Prop :=
  ∃ node, p.terms.val[e.val]? = some node ∧
    (node.rank.val < rank.val ∨ (¬ Rowless T ∧ node.rank = rank))

/-- 6.2: what the variables of the body of a list operator are bound to. -/
def EachRanked (p : Program) (node : Node) (each : Each) : Prop :=
  IsBelow p each.body (levelOf node) ∧
  (∀ (k : Nat) v w, (variablesOf p node.scope)[k]? = some v →
    (variablesOf p each.scope)[k]? = some w → (variableLevel v).AtMost (variableLevel w)) ∧
  (∃ list w, p.terms.val[each.list.val]? = some list ∧
    (variablesOf p each.scope)[(variablesOf p node.scope).length]? = some w ∧
    (levelOf list).AtMost (variableLevel w)) ∧
  match each.operator with
  | .Find y => IsBelow p y (levelOf node)
  | _ => True

/-- 6.2, for one term: what it reads is below it. -/
def Ranked (p : Program) (node : Node) : Prop :=
  (∀ a ∈ parts node.term, IsBelow p a (levelOf node)) ∧
  match node.term with
  | .Parameter x => ∃ scope parameter, p.scopes.val[node.scope.val]? = some scope ∧
      scopeParameter p scope x = some parameter ∧ parameter.rank.val ≤ node.rank.val ∧
      HasRankBelow p parameter.given parameter.rank ∧
      (∀ t, parameter.default = some t → HasRankBelow p t parameter.rank) ∧
      ∀ c ∈ parameter.predicates.val, IsBelow p c.condition (levelOf node)
  | .Read l => ∃ definition f, scopeDefinition p node.scope = some definition ∧
      (fields definition)[l.val]? = some f ∧ IsBelow p f.2.2 (levelOf node)
  | .Binder k => ∃ v, (variablesOf p node.scope)[k.val]? = some v ∧
      (variableLevel v).AtMost (levelOf node)
  | .Implicit g => ∃ i, p.implicits.val[g.val]? = some i ∧ i.rank.val < node.rank.val
  | .Project e label ds => ∃ operand, p.terms.val[e.val]? = some operand ∧
      ∀ d ∈ ds.val, ∃ definition f, p.definitions.val[d.val]? = some definition ∧
        fieldOf definition label = some f ∧ HasFieldRank p f.2.2 node.rank operand.ty
  | .Apply application => ProvidersRanked p application.providers.val ∧
      ∃ callee, p.definitions.val[application.definition.val]? = some callee ∧
        ∀ a ∈ application.arguments.val, ∃ parameter,
          callee.parameters.val[a.parameter.val]? = some parameter ∧
          HasRankBelow p a.term parameter.rank
  | .Each each => EachRanked p node each
  | _ => True

/-- The kinds with arithmetic. -/
def Numeric (k : Kind) : Prop := k = .Number ∨ k = .Ratio

/-- The kinds with an order. -/
def Ordered (k : Kind) : Prop := k = .Number ∨ k = .Ratio

/-- 8.2: the operator table. -/
inductive Row : Operator → List Kind → Kind → Prop
  | additive {op k} : op ∈ [Operator.Add, .Subtract, .Modulo] → Numeric k → Row op [k, k] k
  | product {k} : Numeric k → Row .Multiply [.Number, k] .Number
  | productRight : Row .Multiply [.Ratio, .Number] .Number
  | productRatio : Row .Multiply [.Ratio, .Ratio] .Ratio
  | quotient {k l} : Numeric k → Numeric l → Row .Divide [k, l] k
  | absolute {k} : Numeric k → Row .Absolute [k] k
  | rounding {op k} : op ∈ [Operator.Round, .Floor, .Ceiling] → Numeric k → Row op [k] k
  | stepping {op k} : op ∈ [Operator.Round, .Floor, .Ceiling] → Numeric k → Row op [k, k] k
  | ordering {op k} : op ∈ [Operator.Less, .AtMost, .Greater, .AtLeast] → Ordered k →
      Row op [k, k] .Boolean
  | is {k} : Row .Is [k, k] .Boolean
  | not : Row .Not [.Boolean] .Boolean
  | toNumber : Row .ToNumber [.Ratio] .Number
  | toRatio : Row .ToRatio [.Number] .Ratio

/-- 6.4, rule 6: a parameter of an instance type has a default term, or is bound. -/
def Provided (callee : Definition) (arguments : List Argument) : Prop :=
  ∀ (x : Usize) (parameter : Parameter), callee.parameters.val[x.val]? = some parameter →
    argumentOf arguments x ≠ none ∨ parameter.default ≠ none ∨
    ¬ IsInstanceType parameter.declared

/-- The providers have the types of the implicit parameters they bind (6.4). -/
def ProvidersTyped (p : Program) (providers : List Provider) : Prop :=
  ∀ b ∈ providers, ∃ i, p.implicits.val[b.implicit.val]? = some i ∧ HasType p b.term i.declared

/-- 6.3: a primitive, with the operator table (8.2), `++` and `top`. -/
def PrimitiveTyped (p : Program) (op : Operator) (es : List Usize) (T : Ty) : Prop :=
  match op with
  | .Append => ∃ a b n m, es = [a, b] ∧ p.terms.val[a.val]? = some n ∧
      p.terms.val[b.val]? = some m ∧ T.list ≠ none ∧ n.ty.list ≠ none ∧ m.ty.list ≠ none ∧
      BaseFits n.ty.base T.base ∧ BaseFits m.ty.base T.base ∧
      lengthOf n.ty + lengthOf m.ty ≤ lengthOf T
  | .Top => ∃ a b, es = [a, b] ∧ T.list ≠ none ∧ HasType p a T ∧ HasKind p b .Number
  | _ => ∃ ks k, List.Forall₂ (HasKind p) es ks ∧ Row op ks k ∧ kindOfType T = some k

def amountKind : Amount → Kind
  | .Number => .Number
  | .Ratio => .Ratio

/-- 6.3: a list operator, with the type of its list. -/
def OperatorTyped (p : Program) (op : ListOperator) (list : Ty) (body : Usize) (T : Ty) : Prop :=
  match op with
  | .Map => ∃ node, p.terms.val[body.val]? = some node ∧ ItemFits node.ty T ∧
      lengthOf list ≤ lengthOf T
  | .Filter => Subtype list T ∧ HasKind p body .Boolean
  | .Sort _ => Subtype list T ∧ ∃ k, Ordered k ∧ HasKind p body k
  | .Find y => HasType p y T ∧ HasKind p body .Boolean
  | .Junction _ => kindOfType T = some .Boolean ∧ HasKind p body .Boolean
  | .Sum kind => kindOfType T = some (amountKind kind) ∧ HasKind p body (amountKind kind)
  | .Product kind => kindOfType T = some (amountKind kind) ∧ HasKind p body (amountKind kind)

/-- 6.3: a list operator. Its variable is an element of its list. -/
def EachTyped (p : Program) (node : Node) (each : Each) : Prop :=
  ∃ list, p.terms.val[each.list.val]? = some list ∧ list.ty.list ≠ none ∧
    (∀ (k : Nat) v w, (variablesOf p node.scope)[k]? = some v →
      (variablesOf p each.scope)[k]? = some w → Subtype v.declared w.declared) ∧
    (∃ w, (variablesOf p each.scope)[(variablesOf p node.scope).length]? = some w ∧
      ElementFits list.ty w.declared) ∧
    OperatorTyped p each.operator list.ty each.body node.ty

/-- 6.3, for one term: it has the type it is written with. -/
def Typed (p : Program) (node : Node) : Prop :=
  match node.term with
  | .Boolean _ => kindOfType node.ty = some .Boolean
  | .Number r => kindOfType node.ty = some .Number ∧ Exact r
  | .Ratio r => kindOfType node.ty = some .Ratio ∧ Exact r
  | .Parameter x => ∃ scope parameter, p.scopes.val[node.scope.val]? = some scope ∧
      scopeParameter p scope x = some parameter ∧ Subtype parameter.declared node.ty
  | .Read l => ∃ definition f, scopeDefinition p node.scope = some definition ∧
      (fields definition)[l.val]? = some f ∧ Subtype f.2.1 node.ty
  | .Given x => ∃ scope parameter, p.scopes.val[node.scope.val]? = some scope ∧
      scopeParameter p scope x = some parameter ∧ Subtype parameter.declared node.ty
  | .Binder k => ∃ v, (variablesOf p node.scope)[k.val]? = some v ∧ Subtype v.declared node.ty
  | .Implicit g => ∃ i, p.implicits.val[g.val]? = some i ∧ Subtype i.declared node.ty
  | .Project e label ds =>
      (∃ operand, p.terms.val[e.val]? = some operand ∧ operand.ty.list = none ∧
        BaseFits operand.ty.base (.Instance ds)) ∧
      ∀ d ∈ ds.val, ∃ definition f, p.definitions.val[d.val]? = some definition ∧
        fieldOf definition label = some f ∧ Subtype f.2.1 node.ty ∧ Rowless node.ty
  | .Apply application =>
      (node.ty.list = none ∧ ∃ ds, node.ty.base = .Instance ds ∧
        application.definition ∈ ds.val) ∧
      ProvidersTyped p application.providers.val ∧
      ∃ callee, p.definitions.val[application.definition.val]? = some callee ∧
        Provided callee application.arguments.val ∧
        ∀ a ∈ application.arguments.val, ∃ parameter,
          callee.parameters.val[a.parameter.val]? = some parameter ∧
          Rowless parameter.declared ∧ HasType p a.term parameter.declared
  | .Primitive op es => PrimitiveTyped p op es.val node.ty
  | .Junction _ es => kindOfType node.ty = some .Boolean ∧ ∀ a ∈ es.val, HasKind p a .Boolean
  | .Choose d bs => HasType p d node.ty ∧
      ∀ b ∈ bs.val, HasKind p b.condition .Boolean ∧ HasType p b.body node.ty
  | .Veto _ _ => True
  | .Probe e => kindOfType node.ty = some .Boolean ∧ e.val < p.terms.val.length
  | .List es => node.ty.list ≠ none ∧ es.val.length ≤ lengthOf node.ty ∧
      ∀ e ∈ es.val, ∃ n, p.terms.val[e.val]? = some n ∧ ItemFits n.ty node.ty
  | .Each each => EachTyped p node each
  | .End _ list => ∃ n, p.terms.val[list.val]? = some n ∧ ElementFits n.ty node.ty

/-! ## The premises of definitions, implicit parameters and the root (5.1, 6.4) -/

def HasScopeKind (p : Program) (scope : Usize) (s : Scope) : Prop :=
  p.scopes.val[scope.val]? = some s

def ParameterScoped (p : Program) (definition : Definition) (d x : Usize)
    (parameter : Parameter) : Prop :=
  (∃ node, p.terms.val[parameter.term.val]? = some node ∧ node.scope = definition.scope ∧
    node.term = .Parameter x) ∧
  (∃ node, p.terms.val[parameter.given.val]? = some node ∧ node.scope = definition.scope ∧
    node.term = .Given x) ∧
  (∀ t, parameter.default = some t → HasScope p t definition.scope) ∧
  HasScopeKind p parameter.scope (.Predicate d x) ∧
  (variablesOf p parameter.scope).length = 1 ∧
  ∀ c ∈ parameter.predicates.val, HasScope p c.condition parameter.scope ∧
    c.message.val < p.messages.val

/-- The applications of a list are terms that its definition, or the root, has, and their names
are their positions. -/
def ApplicationsListed (p : Program) (applications : List Usize) (d : Option Usize) : Prop :=
  ∀ (i : Nat) (e : Usize), applications[i]? = some e → ∃ node scope application,
    p.terms.val[e.val]? = some node ∧ p.scopes.val[node.scope.val]? = some scope ∧
    definitionOf scope = d ∧ node.term = .Apply application ∧ application.name.val = i

def DefinitionScoped (p : Program) (d : Usize) (definition : Definition) : Prop :=
  HasScopeKind p definition.scope (.Definition d) ∧
  HasScopeKind p definition.provider_scope (.Provider d) ∧
  variablesOf p definition.scope = [] ∧ variablesOf p definition.provider_scope = [] ∧
  ((fields definition).map (·.1)).Nodup ∧
  (∀ (x : Usize) (parameter : Parameter), definition.parameters.val[x.val]? = some parameter →
    ParameterScoped p definition d x parameter) ∧
  (∀ o ∈ definition.outlets.val, HasScope p o.body definition.scope) ∧
  ProvidersScoped p definition.provider_scope definition.providers.val ∧
  ApplicationsListed p definition.applications.val (some d)

/-- 6.2: what the variable of the predicates of a parameter is bound to is below its value
rank. -/
def DefinitionRanked (p : Program) (definition : Definition) : Prop :=
  (∀ x ∈ definition.parameters.val, ∃ v, variablesOf p x.scope = [v] ∧ x.rank.val ≤ v.rank.val) ∧
  ProvidersRanked p definition.providers.val

/-- 6.4, for a parameter. -/
def ParameterTyped (p : Program) (d : Usize) (x : Parameter) : Prop :=
  WellFormedType p (some d) x.declared ∧
  (Rowless x.declared ∨ (x.declared.list ≠ none ∧ x.default = none)) ∧
  (∀ d', rowDefinition x.declared = some d' → ∃ callee,
    p.definitions.val[d'.val]? = some callee ∧ Provided callee []) ∧
  (∃ v, variablesOf p x.scope = [v] ∧ Subtype x.declared v.declared) ∧
  HasType p x.term x.declared ∧ HasType p x.given x.declared ∧
  (∀ t, x.default = some t → HasType p t x.declared) ∧
  ∀ c ∈ x.predicates.val, HasKind p c.condition .Boolean

def DefinitionTyped (p : Program) (d : Usize) (definition : Definition) : Prop :=
  (∀ x ∈ definition.parameters.val, ParameterTyped p d x) ∧
  (∀ o ∈ definition.outlets.val, WellFormedType p (some d) o.declared ∧
    HasType p o.body o.declared) ∧
  ProvidersTyped p definition.providers.val

def RootScoped (p : Program) : Prop :=
  p.scopes.val[0]? = some .Root ∧ p.variables.val.length = p.scopes.val.length ∧
  variablesOf p 0#usize = [] ∧ p.root.val < p.definitions.val.length ∧
  ApplicationsListed p p.applications.val none ∧
  ∀ (s : Usize) e d, p.scopes.val[s.val]? = some (.Body e d) → ∃ node each,
    p.terms.val[e.val]? = some node ∧ node.term = .Each each ∧ each.scope = s

def RootTyped (p : Program) : Prop :=
  ∃ definition, p.definitions.val[p.root.val]? = some definition ∧ Provided definition []

open Classical in
/-- The first of three premises that does not hold. -/
noncomputable def firstOf (scopes ranks types : Prop) : Option Premise :=
  if ¬ scopes then some .Scope else if ¬ ranks then some .Rank
  else if ¬ types then some .Type else none

/-- The premise that does not hold at a site, if one does not. -/
noncomputable def failing (p : Program) : Site → Option Premise
  | .Term e =>
    match p.terms.val[e.val]? with
    | some node => firstOf (Scoped p e node) (Ranked p node) (Typed p node)
    | none => none
  | .Definition d =>
    match p.definitions.val[d.val]? with
    | some definition => firstOf (DefinitionScoped p d definition)
        (DefinitionRanked p definition) (DefinitionTyped p d definition)
    | none => none
  | .Implicit g =>
    match p.implicits.val[g.val]? with
    | some i => firstOf (HasScope p i.root 0#usize) (HasRankBelow p i.root i.rank)
        (WellFormedType p none i.declared ∧ HasType p i.root i.declared)
    | none => none
  | .Program => firstOf (RootScoped p) True (RootTyped p)

/-! ## The bound (6.6) -/

/-- The definition that a term applies. -/
def appliedBy (p : Program) (e : Usize) : Option Usize := do
  let node ← p.terms.val[e.val]?
  match node.term with
  | .Apply application => some application.definition
  | _ => none

/-- The number of applications of a definition in a list of applications. -/
def applicationsOf (p : Program) (applications : List Usize) (d : Nat) : Nat :=
  (applications.filter fun e => (appliedBy p e).map (·.val) = some d).length

open Classical in
/-- 6.6: the rows of a request that are instances of a definition. -/
noncomputable def rowsOf (p : Program) (rows : Nat) (d : Nat) : Nat :=
  if ∃ definition ∈ p.definitions.val, ∃ x ∈ definition.parameters.val,
    (rowDefinition x.declared).map (·.val) = some d then rows else 0

/-- 6.6: the greatest number of instances of every definition, for a number of rows. One that is
not of the program has none. -/
def IsCount (p : Program) (rows : Nat) (instances : Nat → Nat) : Prop :=
  ∀ d, instances d =
    (if p.root.val = d then 1 else 0) + rowsOf p rows d + applicationsOf p p.applications.val d +
    ((List.finRange p.definitions.val.length).map fun d' =>
      if d < d'.val then
        instances d'.val * applicationsOf p (p.definitions.val[d']).applications.val d
      else 0).sum

/-- The number of terms of a scope. -/
def sizeOf (p : Program) (scope : Nat) : Nat :=
  (p.terms.val.filter fun node => node.scope.val = scope).length

/-- 6.6: the greatest number of frames of a scope, for that of every scope before it. -/
def framesOf (p : Program) (instances frames : Nat → Nat) (scope : Scope) : Nat :=
  match scope with
  | .Root => 1
  | .Definition d => instances d.val
  | .Provider d => instances d.val
  | .Predicate d _ => instances d.val
  | .Body e _ =>
    match p.terms.val[e.val]? with
    | some node => frames node.scope.val * (match node.term with
      | .Each each => match p.terms.val[each.list.val]? with
        | some list => lengthOf list.ty
        | none => 0
      | _ => 0)
    | none => 0

/-- 6.6: the greatest number of frames of every scope. -/
def IsFrames (p : Program) (instances frames : Nat → Nat) : Prop :=
  ∀ (s : Nat) scope, p.scopes.val[s]? = some scope → frames s = framesOf p instances frames scope

/-- 6.6: the bound, for a number of rows. -/
def IsBound (p : Program) (rows : Nat) (n : Nat) : Prop :=
  ∃ instances frames, IsCount p rows instances ∧ IsFrames p instances frames ∧
    n = ((List.range p.scopes.val.length).map fun s => frames s * (sizeOf p s + 1)).sum

/-! ## Acceptance (6.5, 6.6) -/

/-- 6.6: the number of operands or of branches of a term. -/
def width : Term → Nat
  | .Primitive _ es => es.val.length
  | .Junction _ es => es.val.length
  | .Choose _ bs => bs.val.length
  | .List es => es.val.length
  | _ => 0

/-- 6.6: the program is not larger than a program can be. -/
structure Sized (p : Program) : Prop where
  terms : p.terms.val.length ≤ 1048576
  scopes : p.scopes.val.length ≤ 1048576
  definitions : p.definitions.val.length ≤ 1048576
  implicits : p.implicits.val.length ≤ 1048576
  widths : ∀ node ∈ p.terms.val, width node.term ≤ 1048576 ∧ lengthOf node.ty ≤ 1048576
  parameters : ∀ d ∈ p.definitions.val, d.parameters.val.length ≤ 1048576 ∧
    d.outlets.val.length ≤ 1048576 ∧ ∀ x ∈ d.parameters.val, x.predicates.val.length ≤ 1048576

/-- 6.5 and 6.6: the program is accepted under the limits. -/
structure Accepts (p : Program) (limits : Limits) : Prop where
  size : Sized p
  premises : ∀ site, failing p site = none
  steps : ∃ n, IsBound p limits.rows.val n ∧ n ≤ limits.steps.val ∧ n ≤ 1073741823

open Classical in
/-- What `plan` reports: the first premise that fails at every site; or only the size of a program
that is too large, or the steps of one whose premises hold. -/
def Reported (p : Program) (limits : Limits) (r : Rejection) : Prop :=
  if ¬ Sized p then r = ⟨.Program, .Size⟩
  else if ∃ site, failing p site ≠ none then failing p r.site = some r.premise
  else ¬ Accepts p limits ∧ r = ⟨.Program, .Steps⟩

/-- Where the places of a frame are among its slots. -/
structure IsLayout (p : Program) (layout : Layout) : Prop where
  sizes : layout.sizes.val.map (·.val) = (List.range p.scopes.val.length).map (sizeOf p)
  positions : layout.positions.val.length = p.terms.val.length
  position : ∀ (e : Nat) (node : Node) (k : Usize), p.terms.val[e]? = some node →
    layout.positions.val[e]? = some k →
    k.val = ((p.terms.val.take e).filter fun n => n.scope = node.scope).length

/-! ## Requests (7.2) -/

/-- 7.2: a request value that is no list has the shape of a type, but for its lists. -/
inductive ItemShape : GivenItem → Base → Prop
  | boolean {b T} : baseKind T = some .Boolean → ItemShape (.Boolean b) T
  | number {r T} : baseKind T = some .Number → Exact r → ItemShape (.Number r) T
  | ratio {r T} : baseKind T = some .Ratio → Exact r → ItemShape (.Ratio r) T

/-- 7.2: a request value has the shape of a type. -/
inductive Shape : Given → Ty → Prop
  | item {i T} : T.list = none → ItemShape i T.base → Shape (.Item i) T
  | list {is T} : T.list ≠ none → baseKind T.base ≠ none → is.val.length ≤ lengthOf T →
      (∀ i ∈ is.val, ItemShape i T.base) → Shape (.List is) T
  | rows {ns T} : rowDefinition T ≠ none → ns.val.length ≤ lengthOf T → Shape (.Rows ns) T

/-- The applications of an owner of a part. -/
def ownApplications (p : Program) (owner : intake.Owner) : List Usize :=
  match owner.definition with
  | none => p.applications.val
  | some d => match p.definitions.val[d.val]? with
    | some definition => definition.applications.val
    | none => []

/-- A parameter that the application of an owner binds. -/
def Binds (p : Program) (owner : intake.Owner) (x : Usize) : Prop :=
  ∃ e node application, owner.application = some e ∧ p.terms.val[e.val]? = some node ∧
    node.term = .Apply application ∧ argumentOf application.arguments.val x ≠ none

/-- 7.2: a part of a request fits its owner: it has a value or none per parameter, and a child or
none per application, and only open parameters have values, of their shape. -/
def PartFits (p : Program) (owner : intake.Owner) (part : Part) : Prop :=
  part.children.val.length = (ownApplications p owner).length ∧
  match owner.definition with
  | none => part.values.val = []
  | some d => ∃ definition, p.definitions.val[d.val]? = some definition ∧
      part.values.val.length = definition.parameters.val.length ∧
      ∀ (x : Usize) (parameter : Parameter) (g : Given),
        definition.parameters.val[x.val]? = some parameter →
        part.values.val[x.val]? = some (some g) →
        ¬ Binds p owner x ∧ Shape g parameter.declared

/-- The child of a part, for an application. -/
def childOf (request : Request) (n k : Nat) : Option Usize := do
  let part ← request.parts.val[n]?
  let child ← part.children.val[k]?
  child

/-- The rows that a part has for a parameter. -/
def rowsIn (request : Request) (n x : Nat) : List Usize :=
  match request.parts.val[n]? with
  | some part => match part.values.val[x]? with
    | some (some (.Rows rows)) => rows.val
    | _ => []
  | none => []

/-- Where a request refers to a part: at a child, or at a row of a parameter. -/
inductive Ref where
  | child (n k : Nat)
  | row (n x j : Nat)

def Ref.part : Ref → Nat
  | .child n _ => n
  | .row n _ _ => n

/-- The part that is referred to. -/
def refOf (request : Request) : Ref → Option Usize
  | .child n k => childOf request n k
  | .row n x j => (rowsIn request n x)[j]?

/-- 7.2: the owner of a part, from that of the part that refers to it. -/
def OwnerFits (p : Program) (owner : intake.Owner) : Ref → intake.Owner → Prop
  | .child _ k, other => ∃ e d, (ownApplications p owner)[k]? = some e ∧ appliedBy p e = some d ∧
      other = ⟨some d, some e⟩
  | .row _ x _, other => ∃ d definition parameter d', owner.definition = some d ∧
      p.definitions.val[d.val]? = some definition ∧
      definition.parameters.val[x]? = some parameter ∧
      rowDefinition parameter.declared = some d' ∧ other = ⟨some d', none⟩

/-- 7.2: the request is well formed: its parts are a tree of the instances of the program, and
fit, with no more rows than the limit. The first is of the root binding terms, the second of the
root instance. -/
def WellFormed (p : Program) (limits : Limits) (request : Request) : Prop :=
  ∃ owners : List intake.Owner, owners.length = request.parts.val.length ∧
    owners[0]? = some ⟨none, none⟩ ∧ owners[1]? = some ⟨some p.root, none⟩ ∧
    (∀ (n : Nat) part owner, request.parts.val[n]? = some part → owners[n]? = some owner →
      PartFits p owner part) ∧
    (∀ (r : Ref) (c : Usize) owner, refOf request r = some c → owners[r.part]? = some owner →
      r.part < c.val ∧ 2 ≤ c.val ∧ ∃ other, owners[c.val]? = some other ∧
        OwnerFits p owner r other) ∧
    (∀ r r' c, refOf request r = some c → refOf request r' = some c → r = r') ∧
    (∀ c : Usize, 2 ≤ c.val → c.val < request.parts.val.length →
      ∃ r, refOf request r = some c) ∧
    ((owners.drop 2).filter (·.application = none)).length ≤ limits.rows.val

/-! ## The laws -/

/-- 6: `plan` always answers, accepts exactly the accepted programs, and otherwise gives
exactly what is to be reported. -/
def PlanLaw : Prop := ∀ p limits,
  (Accepts p limits ∧ ∃ plan, planning.plan p limits = ok (.Accepted plan) ∧
    plan.program = p ∧ plan.limits = limits ∧ IsLayout p plan.layout ∧
    IsBound p limits.rows.val plan.bound.val) ∨
  (¬ Accepts p limits ∧ ∃ rs, planning.plan p limits = ok (.Rejected rs) ∧ rs.val.Nodup ∧
    ∀ r, r ∈ rs.val ↔ Reported p limits r)

/-- 7.2: `intake` always answers a plan, and accepts exactly the well formed requests. -/
def IntakeLaw : Prop := ∀ p limits plan request,
  planning.plan p limits = ok (.Accepted plan) →
  (WellFormed p limits request ∧ intake.intake plan request = ok .Accepted) ∨
  (¬ WellFormed p limits request ∧ ∃ f, intake.intake plan request = ok (.Rejected f))

/-- 7.1: `eval` always answers a plan and an accepted request, within the bound, and what it
gives is the answer. -/
def EvalLaw : Prop := ∀ p limits plan request,
  planning.plan p limits = ok (.Accepted plan) → intake.intake plan request = ok .Accepted →
  ∃ answer, evaluation.eval plan request = ok answer ∧ IsAnswer p request answer ∧
    answer.entries.val.length ≤ plan.bound.val

end Lemma.Rules
