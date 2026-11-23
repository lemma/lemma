import Generated.LemmaCore

/-! The rules of `CORE.md` as statements: what they say of the generated types. -/

open Aeneas Aeneas.Std Result

namespace Lemma.Rules

open answers programs planning

deriving instance DecidableEq for Key, Place, Value, Message, VetoKind, Operator, Ty
deriving instance DecidableEq for Given, Fault, Site, Premise, Rejection

/-! ## Outcomes and analyses (3.2, 10.2), with key lists read as sets -/

/-- The reason of a veto (3.2). -/
inductive Why where
  | missing (keys : Set Key)
  | computation (message : Message)
  | user (message : Usize)

/-- An outcome (3.2). -/
inductive Out where
  | value (v : Value)
  | veto (why : Why)

/-- The set of the keys of a list. -/
def keys (v : alloc.vec.Vec Key) : Set Key := {k | k ∈ v.val}

def why : Reason → Why
  | .Missing ks => .missing (keys ks)
  | .Computation m => .computation m
  | .User m => .user m

def out : Outcome → Out
  | .Value v => .value v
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

def settledValue (v : Value) : Reading := ⟨.value v, ∅, ∅⟩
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

def value? (a : Reading) : Option Value :=
  match a.outcome with
  | .value v => some v
  | .veto _ => none

end Reading

/-- The union of sets of a list. -/
def union (l : List (Set Key)) : Set Key := {k | ∃ s ∈ l, k ∈ s}

open Classical in
/-- 7.4: the outcome of a strict operator. -/
noncomputable def strictOut (ops : List Reading) (f : List Value → Out) : Out :=
  match (ops.filterMap Reading.hard).head? with
  | some r => .veto r
  | none =>
    if ∃ a ∈ ops, a.isMissing then .veto (.missing (union (ops.map Reading.missing)))
    else f (ops.filterMap Reading.value?)

open Classical in
/-- 10.2: the operands a strict operator reads, up to the first settled definitive one. -/
noncomputable def strictRead : List Reading → List Reading
  | [] => []
  | a :: ops => if a.Definitive then [a] else a :: strictRead ops

open Classical in
/-- 10.2, `strict`. -/
noncomputable def strict (ops : List Reading) (f : List Value → Out) : Reading :=
  let rs := strictRead ops
  analysis (strictOut rs f) (union (rs.map Reading.openKeys))
    (if ∃ a ∈ rs, a.Definitive then ∅ else union (rs.map Reading.askOrOpen))

/-- 7.4 and 10.1: which of the operands read are demanded: those up to and including the
first veto that is not `missing`. -/
def strictDemand : List Reading → List Bool
  | [] => []
  | a :: ops => true :: if a.hard = none then strictDemand ops else ops.map fun _ => false

open Classical in
/-- 10.2, `branch`. -/
noncomputable def branch (c b d : Reading) : Reading :=
  if c.Settled then
    match c.outcome with
    | .value (.Boolean true) => b
    | .value (.Boolean false) => d
    | .veto r => fixed r
  else
    analysis
      (match c.outcome with
        | .value (.Boolean true) => b.outcome
        | .value (.Boolean false) => d.outcome
        | .veto r => .veto r)
      (c.openKeys ∪ b.openKeys ∪ d.openKeys)
      (if b.CanYield ∨ d.CanYield then
        c.openKeys ∪ (if b.CanYield then b.askedKeys else ∅)
          ∪ (if d.CanYield then d.askedKeys else ∅)
      else ∅)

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

/-- 8.2: a primitive applied to values. -/
def apply : Operator → List Value → Option Out
  | .Not, [.Boolean b] => some (.value (.Boolean !b))
  | _, _ => none

/-- 7.4, 7.11: a primitive with its operand places. -/
noncomputable def primitive (α : Analyses) (op : Operator) (operands : List Place) : Reading :=
  strict (operands.map α) fun vs => (apply op vs).getD (.veto (.missing ∅))

noncomputable def primitiveReads (α : Analyses) (operands : List Place) : List (Place × Bool) :=
  let ops := operands.map α
  operands.zip (strictDemand (strictRead ops))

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
    let yes := (α c).outcome = .value (.Boolean true)
    let no := (α c).outcome = .value (.Boolean false)
    (c, w) ::
      if (α c).Settled then
        if yes then [(b, w)] else if no then chooseReads α rest d w else []
      else (b, w && decide yes) :: chooseReads α rest d (w && decide no)

/-- 7.7: a veto term. -/
def veto : VetoKind → Usize → Reading
  | .User, m => fixed (.user m)
  | .Computation, m => fixed (.computation (.Program m))

/-- The value of a request value (7.8). -/
def given : Given → Value
  | .Boolean b => .Boolean b

/-- 7.8: an open parameter without a default term. -/
def parameter (request : Request) (key : Key) : Reading :=
  match request.values.val[key.parameter.val]? with
  | some (some g) => settledValue (given g)
  | _ => ⟨.veto (.missing {key}), {key}, {key}⟩

/-- 7 and 10.3: the rule of the term of a place. -/
noncomputable def Rule (request : Request) (α : Analyses) (φ : Usize) (a : Reading)
    (reads : List (Place × Bool)) : Term → Prop
  | .Boolean b => a = settledValue (.Boolean b) ∧ reads = []
  | .Parameter x => a = parameter request ⟨φ, x⟩ ∧ reads = []
  | .Primitive op es =>
    let ps := es.val.map (⟨φ, ·⟩)
    a = primitive α op ps ∧ reads = primitiveReads α ps
  | .Choose d bs =>
    let ps := (bs.val.map fun b => (⟨φ, b.condition⟩, ⟨φ, b.body⟩)).reverse
    a = choose α ps ⟨φ, d⟩ ∧ reads = chooseReads α ps ⟨φ, d⟩ true
  | .Veto k m => a = veto k m ∧ reads = []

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
  | .Parameter _ => []
  | .Primitive _ es => es.val
  | .Choose d bs => bs.val.flatMap (fun b => [b.condition, b.body]) ++ [d]
  | .Veto _ _ => []

/-- 8.2: the operator table. -/
inductive Row : Operator → List Ty → Ty → Prop
  | not : Row .Not [.Boolean] .Boolean

/-- 6.3: `Γ ⊢ e : T`, for the term at an index of the program. -/
inductive HasType (p : Program) : Usize → Ty → Prop
  | literal {e b} : p.terms.val[e.val]? = some (.Boolean b) → HasType p e .Boolean
  | parameter {e x d} : p.terms.val[e.val]? = some (.Parameter x) →
      p.parameters.val[x.val]? = some d → HasType p e d.declared
  | primitive {e op es ts T} : p.terms.val[e.val]? = some (.Primitive op es) →
      (∀ a ∈ es.val, a.val < e.val) → List.Forall₂ (HasType p) es.val ts → Row op ts T →
      HasType p e T
  | choose {e d bs T} : p.terms.val[e.val]? = some (.Choose d bs) →
      d.val < e.val → HasType p d T →
      (∀ b ∈ bs.val, b.condition.val < e.val ∧ b.body.val < e.val) →
      (∀ b ∈ bs.val, HasType p b.condition .Boolean) →
      (∀ b ∈ bs.val, HasType p b.body T) → HasType p e T
  | veto {e k m T} : p.terms.val[e.val]? = some (.Veto k m) → m.val < p.messages.val →
      HasType p e T

/-- A term has some type. -/
def Typed (p : Program) (e : Usize) : Prop := ∃ T, HasType p e T

/-- 6.6: the bound. -/
def bound (p : Program) : Nat := p.terms.val.length

/-- A premise of section 6 that does not hold, at its site. A premise of a term is stated
of a term whose parts are typed. -/
inductive Fails (p : Program) (limits : Limits) : Site → Premise → Prop
  | part {e t} : p.terms.val[e.val]? = some t → (∃ a ∈ parts t, ¬ a.val < e.val) →
      Fails p limits (.Term e) .Part
  | parameter {e x} : p.terms.val[e.val]? = some (.Parameter x) →
      ¬ x.val < p.parameters.val.length → Fails p limits (.Term e) .Parameter
  | message {e k m} : p.terms.val[e.val]? = some (.Veto k m) → ¬ m.val < p.messages.val →
      Fails p limits (.Term e) .Message
  | operands {e op es} : p.terms.val[e.val]? = some (.Primitive op es) →
      (∀ a ∈ es.val, a.val < e.val) → (∀ a ∈ es.val, Typed p a) →
      (¬ ∃ ts T, List.Forall₂ (HasType p) es.val ts ∧ Row op ts T) →
      Fails p limits (.Term e) .Operands
  | declared {i o} : p.outlets.val[i.val]? = some o →
      (¬ o.body.val < p.terms.val.length ∨ Typed p o.body ∧ ¬ HasType p o.body o.declared) →
      Fails p limits (.Outlet i) .Declared
  | steps : ¬ bound p ≤ limits.steps.val → Fails p limits .Program .Steps

/-- 6.6: the number of operands or of branches of a term. -/
def width : Term → Nat
  | .Primitive _ es => es.val.length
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
