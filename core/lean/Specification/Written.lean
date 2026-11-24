import Specification.Meaning
import Specification.Theorems

/-! What a program of `CORE.md` is written as in the generated types, and that its answers have the
meaning of `Specification/Meaning.lean`.

This file is the only one that knows both. When the generated types change, the definitions here say
what is written differently; the meaning does not change. -/

open Aeneas Aeneas.Std Result

namespace Lemma.Specification

open evaluation.values evaluation.answer ir.program evaluation.request planning planning.rejections planning.layout

/-! ## Programs -/

/-- An operator as it is written. -/
def writtenOperator : Meaning.Operator → Operator
  | .add => .Add
  | .subtract => .Subtract
  | .multiply => .Multiply
  | .divide => .Divide
  | .less => .Less
  | .atMost => .AtMost
  | .greater => .Greater
  | .atLeast => .AtLeast
  | .is => .Is
  | .not => .Not

def writtenVeto : Meaning.VetoKind → VetoKind
  | .user => .User
  | .computation => .Computation

/-- The term of a number, in a definition with so many parameters, is written for a term. -/
inductive WrittenTerm (p : Program) (count : Nat) : Usize → Meaning.Term → Prop
  | boolean {e node b} : p.terms.val[e.val]? = some node → node.term = .Boolean b →
      WrittenTerm p count e (.boolean b)
  | number {e node r} : p.terms.val[e.val]? = some node → node.term = .Number r →
      WrittenTerm p count e (.number (rational r))
  | own {e node x} : p.terms.val[e.val]? = some node → node.term = .Parameter x →
      WrittenTerm p count e (.parameter x.val)
  | parameter {e node l} : p.terms.val[e.val]? = some node → node.term = .Read l →
      l.val < count → WrittenTerm p count e (.parameter l.val)
  | result {e node} {l : Usize} {r : Nat} : p.terms.val[e.val]? = some node →
      node.term = .Read l → l.val = count + r → WrittenTerm p count e (.result r)
  | binder {e node k} : p.terms.val[e.val]? = some node → node.term = .Binder k →
      WrittenTerm p count e (.binder k.val)
  | primitive {e node es op ts} : p.terms.val[e.val]? = some node →
      node.term = .Primitive (writtenOperator op) es → es.val.length = ts.length →
      (∀ (i : Nat) (a : Usize) (t : Meaning.Term), es.val[i]? = some a → ts[i]? = some t →
         WrittenTerm p count a t) →
      WrittenTerm p count e (.primitive op ts)
  | junction {e node β es ts} : p.terms.val[e.val]? = some node → node.term = .Junction β es →
      es.val.length = ts.length →
      (∀ (i : Nat) (a : Usize) (t : Meaning.Term), es.val[i]? = some a → ts[i]? = some t →
         WrittenTerm p count a t) →
      WrittenTerm p count e (.junction β ts)
  | choose {e node d bs t ts} : p.terms.val[e.val]? = some node → node.term = .Choose d bs →
      WrittenTerm p count d t → bs.val.length = ts.length →
      (∀ (i : Nat) (b : Branch) (x : Meaning.Term × Meaning.Term), bs.val[i]? = some b →
        ts[i]? = some x → WrittenTerm p count b.condition x.1) →
      (∀ (i : Nat) (b : Branch) (x : Meaning.Term × Meaning.Term), bs.val[i]? = some b →
        ts[i]? = some x → WrittenTerm p count b.body x.2) →
      WrittenTerm p count e (.choose t ts)
  | veto {e node kind m} : p.terms.val[e.val]? = some node →
      node.term = .Veto (writtenVeto kind) m → WrittenTerm p count e (.veto kind m.val)
  | isVeto {e node a t} : p.terms.val[e.val]? = some node → node.term = .Probe a →
      WrittenTerm p count a t → WrittenTerm p count e (.isVeto t)
  | self {e node} : p.terms.val[e.val]? = some node → node.term = .Own →
      WrittenTerm p count e .self
  | project {e node a label ds t} : p.terms.val[e.val]? = some node →
      node.term = .Project a label ds → WrittenTerm p count a t →
      WrittenTerm p count e (.project t label.val)
  | implicit {e node g} : p.terms.val[e.val]? = some node → node.term = .Implicit g →
      WrittenTerm p count e (.implicit g.val)
  | apply {e node a args providers} : p.terms.val[e.val]? = some node → node.term = .Apply a →
      a.arguments.val.length = args.length →
      (∀ (i : Nat) (b : Argument) (x : Nat × Meaning.Term), a.arguments.val[i]? = some b →
        args[i]? = some x → b.literal = false ∧ b.parameter.val = x.1) →
      (∀ (i : Nat) (b : Argument) (x : Nat × Meaning.Term), a.arguments.val[i]? = some b →
        args[i]? = some x → WrittenTerm p count b.term x.2) →
      a.providers.val.length = providers.length →
      (∀ (i : Nat) (b : Provider) (x : Nat × Meaning.Term), a.providers.val[i]? = some b →
        providers[i]? = some x → b.implicit.val = x.1) →
      (∀ (i : Nat) (b : Provider) (x : Nat × Meaning.Term), a.providers.val[i]? = some b →
        providers[i]? = some x → WrittenTerm p count b.term x.2) →
      WrittenTerm p count e (.apply a.definition.val a.name.val args providers)

/-- A parameter as it is written: of a type that is no list and has no measures. -/
structure WrittenParameter (p : Program) (count : Nat) (x : Parameter) (q : Meaning.Parameter) :
    Prop where
  label : x.label.val = q.label
  declared : x.declared.list = none ∧ measureOf x.declared = none
  predicates : List.Forall₂ (fun c r => c.message.val = r.message ∧
    WrittenTerm p count c.condition r.condition) x.predicates.val q.predicates
  default : match x.default, q.default with
    | none, none => True
    | some e, some t => WrittenTerm p count e t
    | _, _ => False

/-- A definition as it is written. -/
structure WrittenDefinition (p : Program) (d : Definition) (D : Meaning.Definition) : Prop where
  providers : List.Forall₂ (fun b x => b.implicit.val = x.1 ∧
    WrittenTerm p d.parameters.val.length b.term x.2) d.providers.val D.providers
  parameters : List.Forall₂ (WrittenParameter p d.parameters.val.length) d.parameters.val
    D.parameters
  results : List.Forall₂ (fun o r => o.label.val = r.label ∧
    WrittenTerm p d.parameters.val.length o.body r.body) d.outlets.val D.results

/-- A program as it is written. -/
structure WrittenProgram (p : Program) (P : Meaning.Program) : Prop where
  root : p.root.val = P.root
  implicits : List.Forall₂ (fun i t => WrittenTerm p 0 i.root t) p.implicits.val P.implicits
  definitions : List.Forall₂ (WrittenDefinition p) p.definitions.val P.definitions

/-! ## Values, instances and frames -/

/-- The number of the parameters of the definition of a frame. -/
def countAt (p : Program) (frames : List Frame) (φ : Usize) : Nat :=
  match definitionAt p frames φ with
  | some d => d.parameters.val.length
  | none => 0

mutual

/-- The frame of an instance, as it is written: it is made as the instance is. -/
inductive WrittenInstance (p : Program) (request : Request) (frames : List Frame) :
    Usize → Meaning.Instance → Prop
  | root : WrittenInstance p request frames 2#usize (.root p.root.val)
  | applied {φ place caller node a Φ args providers} : p.terms.val[place.term.val]? = some node →
      node.term = .Apply a → frames[place.frame.val]? = some caller →
      IsInstance p frames φ a.definition (.Application place)
        (bind a.providers.val place.frame caller.implicits.val)
        (caller.part.bind fun m => childOf request m.val a.name.val) →
      WrittenFrame p request frames place.frame Φ →
      WrittenTerm p (countAt p frames place.frame) place.term
        (.apply a.definition.val a.name.val args providers) →
      WrittenInstance p request frames φ
        (.applied Φ a.definition.val a.name.val args providers)

/-- A frame, as it is written: that of the root binding terms, that of an instance or of the
predicates of a parameter, with variables that are bound to values, or that of the providers of an
instance. -/
inductive WrittenFrame (p : Program) (request : Request) (frames : List Frame) :
    Usize → Meaning.Frame → Prop
  | top : WrittenFrame p request frames 0#usize .root
  | mk {φ frame inst i ρ} : frames[φ.val]? = some frame →
      (∃ d, scopeAt p frame = some (.Definition d) ∨ ∃ x, scopeAt p frame = some (.Predicate d x)) →
      frames[frame.instance.val]? = some inst → frame.implicits.val = inst.implicits.val →
      WrittenInstance p request frames frame.instance i →
      frame.variables.val.length = ρ.length →
      (∀ (k : Nat) b v, frame.variables.val[k]? = some b → ρ[k]? = some v →
        WrittenBound p request frames b v) →
      WrittenFrame p request frames φ (.mk i ρ)
  | provider {φ frame d i} : frames[φ.val]? = some frame →
      scopeAt p frame = some (.Provider d) → frame.instance.val = φ.val + 1 →
      WrittenInstance p request frames frame.instance i →
      WrittenFrame p request frames φ (.provider i)

inductive WrittenBound (p : Program) (request : Request) (frames : List Frame) :
    Bound → Meaning.Value → Prop
  | ready {b w v} : bound b = .ready w → WrittenValue p request frames w v →
      WrittenBound p request frames b v

/-- A value as it is written. -/
inductive WrittenValue (p : Program) (request : Request) (frames : List Frame) :
    Val → Meaning.Value → Prop
  | boolean {b} : WrittenValue p request frames (.boolean b) (.boolean b)
  | number {q} : WrittenValue p request frames (.number q) (.number q)
  | instance' {φ i} : WrittenInstance p request frames φ i →
      WrittenValue p request frames (.instance φ) (.instance i)

end

inductive WrittenCause : Message → Meaning.Cause → Prop
  | beyondExact : WrittenCause .BeyondExact .beyondExact
  | divisionByZero : WrittenCause .DivisionByZero .divisionByZero
  | program {m} : WrittenCause (.Program m) (.program m.val)

/-- The key of the place of a parameter. -/
def KeyOf (p : Program) (request : Request) (frames : List Frame) (place : Place)
    (key : Meaning.Key) : Prop :=
  ∃ i definition parameter, WrittenInstance p request frames place.frame i ∧
    p.definitions.val[i.definition]? = some definition ∧ parameter ∈ definition.parameters.val ∧
    place.term = parameter.term ∧ key = i.path ++ [.label parameter.label.val]

/-- An outcome as it is written. -/
inductive WrittenOut (p : Program) (request : Request) (frames : List Frame) :
    Out → Meaning.Outcome → Prop
  | value {v w} : WrittenValue p request frames v w → WrittenOut p request frames (.value v) (.value w)
  | missing {K} : (∀ q ∈ K, ∃ k, KeyOf p request frames q k) →
      WrittenOut p request frames (.veto (.missing K))
      (.veto (.missing {k | ∃ q ∈ K, KeyOf p request frames q k}))
  | computation {m c} : WrittenCause m c →
      WrittenOut p request frames (.veto (.computation m)) (.veto (.computation c))
  | invalidData {q m k} : KeyOf p request frames q k →
      WrittenOut p request frames (.veto (.invalidData q m)) (.veto (.invalidData k m.val))
  | user {m} : WrittenOut p request frames (.veto (.user m)) (.veto (.user m.val))

/-! ## Requests -/

/-- What a request gives an instance: its part of the request, if it has one, for the path and the
definition of the instance. -/
inductive PartOf (p : Program) (request : Request) : Option Usize → Meaning.Key → Usize → Prop
  | root : PartOf p request (some 1#usize) [] p.root
  | child {part path d definition k e node a} : PartOf p request part path d →
      p.definitions.val[d.val]? = some definition → definition.applications.val[k]? = some e →
      p.terms.val[e.val]? = some node → node.term = .Apply a →
      PartOf p request (part.bind fun m => childOf request m.val k) (path ++ [.application k])
        a.definition
  | rootChild {k e node a} : p.applications.val[k]? = some e → p.terms.val[e.val]? = some node →
      node.term = .Apply a →
      PartOf p request (childOf request 0 k) [.root, .application k] a.definition

/-- The value that a part of a request gives a parameter. -/
def givenIn (request : Request) (part : Option Usize) (x : Usize) : Option Given := do
  let n ← part
  let part ← request.parts.val[n.val]?
  let value ← part.values.val[x.val]?
  value

inductive WrittenGiven : Given → Meaning.Value → Prop
  | boolean {b} : WrittenGiven (.Item (.Boolean b)) (.boolean b)
  | number {r} : WrittenGiven (.Item (.Number r)) (.number (rational r))

/-- A request as it is written. -/
def WrittenRequest (p : Program) (request : Request) (σ : Meaning.Request) : Prop :=
  ∀ part path d definition (x : Usize) parameter, PartOf p request part path d →
    p.definitions.val[d.val]? = some definition →
    definition.parameters.val[x.val]? = some parameter →
    match givenIn request part x, σ (path ++ [.label parameter.label.val]) with
    | none, none => True
    | some g, some v => WrittenGiven g v
    | _, _ => False

/-! ## The link -/

/-- Every result of an answer has the outcome that its term has by the rules of the meaning. -/
def EvalMeans : Prop := ∀ p rk limits plan request answer P σ,
  planning.plan p rk limits = ok (.Accepted plan) →
  evaluation.intake.intake plan request = ok (.Accepted ⟨plan, request⟩) →
  evaluation.eval ⟨plan, request⟩ = ok answer →
  WrittenProgram p P → WrittenRequest p request σ →
  ∀ (r : Nat) (n : Usize), answer.outlets.val[r]? = some n → ∃ e o,
    answer.entries.val[n.val]? = some e ∧
    WrittenOut p request answer.frames.val (out e.analysis.outcome) o ∧
    Meaning.Evaluates P σ (Meaning.Instance.root P.root).frame (.result r) o

end Lemma.Specification
