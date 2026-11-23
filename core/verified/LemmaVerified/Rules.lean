import Generated.LemmaCore
import LemmaVerified.Library

/-! The rules of `CORE.md` as statements: what they say of the generated types. -/

open Aeneas Aeneas.Std Result

namespace Lemma.Rules

open answers programs planning

deriving instance DecidableEq for Key, Place, Message, VetoKind, Operator, Ty
deriving instance DecidableEq for Fault, Site, Premise, Rejection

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

/-- A value (3.1). -/
inductive Val where
  | boolean (b : Bool)
  | number (q : ℚ)
  | ratio (q : ℚ)

def val : Value → Val
  | .Boolean b => .boolean b
  | .Number r => .number (rational r)
  | .Ratio r => .ratio (rational r)

/-! ## Outcomes and analyses (3.2, 10.2), with key lists read as sets -/

/-- The reason of a veto (3.2). -/
inductive Why where
  | missing (keys : Set Key)
  | computation (message : Message)
  | user (message : Usize)

/-- An outcome (3.2). -/
inductive Out where
  | value (v : Val)
  | veto (why : Why)

/-- The set of the keys of a list. -/
def keys (v : alloc.vec.Vec Key) : Set Key := {k | k ∈ v.val}

def why : Reason → Why
  | .Missing ks => .missing (keys ks)
  | .Computation m => .computation m
  | .User m => .user m

def out : Outcome → Out
  | .Value v => .value (val v)
  | .Veto r => .veto (why r)

/-- An analysis (10.2). -/
structure Reading where
  outcome : Out
  openKeys : Set Key
  askedKeys : Set Key

def reading (a : Analysis) : Reading := ⟨out a.outcome, keys a.«open», keys a.asked⟩

/-- 10.2: `A` is empty when the outcome is a value. -/
def analysis (o : Out) (K A : Set Key) : Reading :=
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

def missing (a : Reading) : Set Key :=
  match a.outcome with
  | .veto (.missing K) => K
  | _ => ∅

def isMissing (a : Reading) : Prop := ∃ K, a.outcome = .veto (.missing K)

def Definitive (a : Reading) : Prop := a.Settled ∧ a.hard ≠ none

def CanYield (a : Reading) : Prop := a.isValue ∨ a.askedKeys ≠ ∅

def askOrOpen (a : Reading) : Set Key :=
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
def union (l : List (Set Key)) : Set Key := {k | ∃ s ∈ l, k ∈ s}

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

/-! ## Answers (7.1) -/

/-- The analysis of a place among entries. -/
noncomputable def analysisAt (entries : List Entry) (p : Place) : Reading :=
  match entries.find? (fun e => e.place = p) with
  | some e => reading e.analysis
  | none => fixed (.missing ∅)

/-- Entries read, as places with their demand. -/
def readPlaces (entries : List Entry) (reads : List Read) : List (Option Place × Bool) :=
  reads.map fun r => ((entries[r.entry.val]?).map (·.place), r.demanded)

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

/-- 8.2: a primitive applied to values; none where the operator table has no row. -/
noncomputable def apply : Operator → List Val → Option Out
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

/-- 7.6: a choice, its branches from last to first. -/
noncomputable def choose (α : Analyses) : List (Place × Place) → Place → Reading
  | [], d => α d
  | (c, b) :: rest, d => branch (α c) (α b) (choose α rest d)

open Classical in
/-- 7.6, 10.1, 10.2: what a choice reads. `w` says whether evaluation gets this far. -/
noncomputable def chooseReads (α : Analyses) : List (Place × Place) → Place → Bool →
    List (Place × Bool)
  | [], d, w => [(d, w)]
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

/-- The value of a request value (7.8). -/
def given : Given → Val
  | .Boolean b => .boolean b
  | .Number r => .number (rational r)
  | .Ratio r => .ratio (rational r)

/-- 7.8: an open parameter without a default term. -/
def parameter (request : Request) (key : Key) : Reading :=
  match request.values.val[key.parameter.val]? with
  | some (some g) => settledValue (given g)
  | _ => ⟨.veto (.missing {key}), {key}, {key}⟩

/-- 7 and 10.3: the rule of the term of a place. -/
noncomputable def Rule (request : Request) (α : Analyses) (φ : Usize) (a : Reading)
    (reads : List (Place × Bool)) : Term → Prop
  | .Boolean b => a = settledValue (.boolean b) ∧ reads = []
  | .Number r => a = settledValue (.number (rational r)) ∧ reads = []
  | .Ratio r => a = settledValue (.ratio (rational r)) ∧ reads = []
  | .Parameter x => a = parameter request ⟨φ, x⟩ ∧ reads = []
  | .Primitive op es =>
    let ps := es.val.map (⟨φ, ·⟩)
    a = primitive α op ps ∧ reads = primitiveReads α ps
  | .Junction β es =>
    let ps := es.val.map (⟨φ, ·⟩)
    a = junctionOf α β ps ∧ reads = junctionReads α β ps
  | .Choose d bs =>
    let ps := (bs.val.map fun b => (⟨φ, b.condition⟩, ⟨φ, b.body⟩)).reverse
    a = choose α ps ⟨φ, d⟩ ∧ reads = chooseReads α ps ⟨φ, d⟩ true
  | .Veto k m _ => a = veto k m ∧ reads = []
  | .Probe e => a = probe (α ⟨φ, e⟩) ∧ reads = [(⟨φ, e⟩, true)]

/-- 7.1: an answer for a program, a request and the root places (7.2). -/
structure IsAnswer (program : Program) (request : Request) (answer : Answer) : Prop where
  /-- Every place has at most one entry. -/
  once : (answer.entries.val.map (·.place)).Nodup
  /-- Every place an entry reads has an entry earlier in the sequence. -/
  before : ∀ i (h : i < answer.entries.val.length), ∀ r ∈ (answer.entries.val[i]).reads.val,
    r.entry.val < i
  /-- Every entry is what the rule of its term gives. -/
  ruled : ∀ e ∈ answer.entries.val, ∃ t, program.terms.val[e.place.term.val]? = some t ∧
    ∃ reads, readPlaces answer.entries.val e.reads.val = reads.map (fun r => (some r.1, r.2)) ∧
      Rule request (analysisAt answer.entries.val) e.place.frame (reading e.analysis) reads t
  /-- Every result has an entry. -/
  outlets : answer.outlets.val.length = program.outlets.val.length ∧
    ∀ (i : Nat) (o : Outlet), program.outlets.val[i]? = some o → ∃ n : Usize, answer.outlets.val[i]? = some n ∧
      (answer.entries.val[n.val]?).map (·.place) = some (⟨0#usize, o.body⟩ : Place)

/-! ## Planning (6) -/

/-- The parts of a term (5.2). -/
def parts : Term → List Usize
  | .Boolean _ => []
  | .Number _ => []
  | .Ratio _ => []
  | .Parameter _ => []
  | .Primitive _ es => es.val
  | .Junction _ es => es.val
  | .Choose d bs => bs.val.flatMap (fun b => [b.condition, b.body]) ++ [d]
  | .Veto _ _ _ => []
  | .Probe e => [e]

/-- The kinds with arithmetic. -/
def Numeric (T : Ty) : Prop := T = .Number ∨ T = .Ratio

/-- The kinds with an order. -/
def Ordered (T : Ty) : Prop := T = .Number ∨ T = .Ratio

/-- 8.2: the operator table. -/
inductive Row : Operator → List Ty → Ty → Prop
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

/-- 6.3: `Γ ⊢ e : T`, for the term at an index of the program. -/
inductive HasType (p : Program) : Usize → Ty → Prop
  | boolean {e b} : p.terms.val[e.val]? = some (.Boolean b) → HasType p e .Boolean
  | number {e r} : p.terms.val[e.val]? = some (.Number r) → Exact r → HasType p e .Number
  | ratio {e r} : p.terms.val[e.val]? = some (.Ratio r) → Exact r → HasType p e .Ratio
  | parameter {e x d} : p.terms.val[e.val]? = some (.Parameter x) →
      p.parameters.val[x.val]? = some d → HasType p e d.declared
  | primitive {e op es ts T} : p.terms.val[e.val]? = some (.Primitive op es) →
      (∀ a ∈ es.val, a.val < e.val) → List.Forall₂ (HasType p) es.val ts → Row op ts T →
      HasType p e T
  | junction {e β es} : p.terms.val[e.val]? = some (.Junction β es) →
      (∀ a ∈ es.val, a.val < e.val) → (∀ a ∈ es.val, HasType p a .Boolean) →
      HasType p e .Boolean
  | choose {e d bs T} : p.terms.val[e.val]? = some (.Choose d bs) →
      (∀ a ∈ parts (.Choose d bs), a.val < e.val) →
      (∀ b ∈ bs.val, HasType p b.condition .Boolean) →
      HasType p d T → (∀ b ∈ bs.val, HasType p b.body T) → HasType p e T
  | veto {e k m T} : p.terms.val[e.val]? = some (.Veto k m T) → m.val < p.messages.val →
      HasType p e T
  | probe {e a T} : p.terms.val[e.val]? = some (.Probe a) → a.val < e.val → HasType p a T →
      HasType p e .Boolean

/-- A term has some type. -/
def Typed (p : Program) (e : Usize) : Prop := ∃ T, HasType p e T

/-- 6.6: the bound. -/
def bound (p : Program) : Nat := p.terms.val.length

/-- A premise of section 6 that does not hold, at its site. A premise of a term is stated
of a term whose parts are typed. -/
inductive Fails (p : Program) (limits : Limits) : Site → Premise → Prop
  | part {e t} : p.terms.val[e.val]? = some t → (∃ a ∈ parts t, ¬ a.val < e.val) →
      Fails p limits (.Term e) .Part
  | literal {e r} : (p.terms.val[e.val]? = some (.Number r) ∨
      p.terms.val[e.val]? = some (.Ratio r)) → ¬ Exact r → Fails p limits (.Term e) .Literal
  | parameter {e x} : p.terms.val[e.val]? = some (.Parameter x) →
      ¬ x.val < p.parameters.val.length → Fails p limits (.Term e) .Parameter
  | message {e k m T} : p.terms.val[e.val]? = some (.Veto k m T) → ¬ m.val < p.messages.val →
      Fails p limits (.Term e) .Message
  | operands {e op es} : p.terms.val[e.val]? = some (.Primitive op es) →
      (∀ a ∈ es.val, a.val < e.val) → (∀ a ∈ es.val, Typed p a) →
      (¬ ∃ ts T, List.Forall₂ (HasType p) es.val ts ∧ Row op ts T) →
      Fails p limits (.Term e) .Operands
  | junction {e β es} : p.terms.val[e.val]? = some (.Junction β es) →
      (∀ a ∈ es.val, a.val < e.val) → (∀ a ∈ es.val, Typed p a) →
      (¬ ∀ a ∈ es.val, HasType p a .Boolean) → Fails p limits (.Term e) .Junction
  | condition {e d bs} : p.terms.val[e.val]? = some (.Choose d bs) →
      (∀ a ∈ parts (.Choose d bs), a.val < e.val) →
      (∀ a ∈ parts (.Choose d bs), Typed p a) →
      (¬ ∀ b ∈ bs.val, HasType p b.condition .Boolean) → Fails p limits (.Term e) .Condition
  | common {e d bs} : p.terms.val[e.val]? = some (.Choose d bs) →
      (∀ a ∈ parts (.Choose d bs), a.val < e.val) →
      (∀ a ∈ parts (.Choose d bs), Typed p a) →
      (∀ b ∈ bs.val, HasType p b.condition .Boolean) →
      (¬ ∃ T, HasType p d T ∧ ∀ b ∈ bs.val, HasType p b.body T) →
      Fails p limits (.Term e) .Common
  | declared {i o} : p.outlets.val[i.val]? = some o →
      (¬ o.body.val < p.terms.val.length ∨ Typed p o.body ∧ ¬ HasType p o.body o.declared) →
      Fails p limits (.Outlet i) .Declared
  | steps : ¬ bound p ≤ limits.steps.val → Fails p limits .Program .Steps

/-- 6.6: the number of operands or of branches of a term. -/
def width : Term → Nat
  | .Primitive _ es => es.val.length
  | .Junction _ es => es.val.length
  | .Choose _ bs => bs.val.length
  | _ => 0

/-- 6.6: the program is not larger than a program can be. -/
structure Sized (p : Program) : Prop where
  terms : p.terms.val.length ≤ 1048576
  parameters : p.parameters.val.length ≤ 1048576
  outlets : p.outlets.val.length ≤ 1048576
  widths : ∀ t ∈ p.terms.val, width t ≤ 1048576

open Classical in
/-- What `plan` reports: the premises that fail, or only the size of a program that is too
large. -/
def Reported (p : Program) (limits : Limits) (r : Rejection) : Prop :=
  if Sized p then Fails p limits r.site r.premise else r = ⟨.Program, .Size⟩

/-- 6.5 and 6.6: the program is accepted under the limits. -/
structure Accepts (p : Program) (limits : Limits) : Prop where
  size : Sized p
  terms : ∀ e : Usize, e.val < p.terms.val.length → Typed p e
  outlets : ∀ o ∈ p.outlets.val, HasType p o.body o.declared
  steps : bound p ≤ limits.steps.val

/-- 7.2: a request value has the shape of a type. -/
inductive Shape : Given → Ty → Prop
  | boolean {b} : Shape (.Boolean b) .Boolean
  | number {r} : Exact r → Shape (.Number r) .Number
  | ratio {r} : Exact r → Shape (.Ratio r) .Ratio

/-- 7.2: a fault of a request. -/
inductive Faulty (p : Program) (request : Request) : Fault → Prop
  | parameters : request.values.val.length ≠ p.parameters.val.length →
      Faulty p request .Parameters
  | shape {x d g} : request.values.val.length = p.parameters.val.length →
      p.parameters.val[x.val]? = some d → request.values.val[x.val]? = some (some g) →
      ¬ Shape g d.declared → Faulty p request (.Shape x)

/-- 7.2: the request is well formed and within the limits. -/
structure Accepted (p : Program) (request : Request) : Prop where
  length : request.values.val.length = p.parameters.val.length
  shape : ∀ (x : Nat) (d : Parameter) (g : Given), p.parameters.val[x]? = some d → request.values.val[x]? = some (some g) →
    Shape g d.declared

/-! ## The laws -/

/-- 6: `plan` always answers, accepts exactly the accepted programs, and otherwise gives
exactly the premises that fail. -/
def PlanLaw : Prop := ∀ p limits,
  (Accepts p limits ∧ ∃ plan, planning.plan p limits = ok (.Accepted plan) ∧
    plan.program = p ∧ plan.limits = limits ∧ plan.bound.val = bound p) ∨
  (¬ Accepts p limits ∧ ∃ rs, planning.plan p limits = ok (.Rejected rs) ∧ rs.val.Nodup ∧
    ∀ r, r ∈ rs.val ↔ Reported p limits r)

/-- 7.2: `intake` always answers, accepts exactly the accepted requests, and otherwise gives
exactly the faults. -/
def IntakeLaw : Prop := ∀ plan request,
  (Accepted plan.program request ∧ planning.intake plan request = ok .Accepted) ∨
  (¬ Accepted plan.program request ∧ ∃ fs, planning.intake plan request = ok (.Rejected fs) ∧
    fs.val.Nodup ∧ ∀ f, f ∈ fs.val ↔ Faulty plan.program request f)

/-- 7.1: `eval` always answers a plan and an accepted request, within the bound, and what it
gives is the answer. -/
def EvalLaw : Prop := ∀ p limits plan request,
  planning.plan p limits = ok (.Accepted plan) → planning.intake plan request = ok .Accepted →
  ∃ answer, evaluation.eval plan request = ok answer ∧ IsAnswer p request answer ∧
    answer.entries.val.length ≤ plan.bound.val

end Lemma.Rules
