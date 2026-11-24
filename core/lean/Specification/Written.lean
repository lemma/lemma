import Specification.Meaning
import Specification.Theorems

/-! What a program of `CORE.md` is written as in the generated types, and that its answers have the
meaning of `Specification/Meaning.lean`.

This file is the only one that knows both. When the generated types change, the definitions here say
what is written differently; the meaning does not change. -/

open Aeneas Aeneas.Std Result

namespace Lemma.Specification

open evaluation.values evaluation.answer ir.program evaluation.request planning planning.rejections planning.layout

/-! ## Values and outcomes -/

/-- A value as it is written. -/
inductive WrittenValue : Val → Meaning.Value → Prop
  | boolean {b} : WrittenValue (.boolean b) (.boolean b)
  | number {q} : WrittenValue (.number q) (.number q)

inductive WrittenCause : Message → Meaning.Cause → Prop
  | beyondExact : WrittenCause .BeyondExact .beyondExact
  | divisionByZero : WrittenCause .DivisionByZero .divisionByZero
  | program {m} : WrittenCause (.Program m) (.program m.val)

/-- An outcome as it is written, with the key that every place of a parameter is of. -/
inductive WrittenOut (κ : Place → Meaning.Key) : Out → Meaning.Outcome → Prop
  | value {v w} : WrittenValue v w → WrittenOut κ (.value v) (.value w)
  | missing {K} : WrittenOut κ (.veto (.missing K)) (.veto (.missing (κ '' K)))
  | computation {m c} : WrittenCause m c →
      WrittenOut κ (.veto (.computation m)) (.veto (.computation c))
  | invalidData {k m} : WrittenOut κ (.veto (.invalidData k m)) (.veto (.invalidData (κ k) m.val))
  | user {m} : WrittenOut κ (.veto (.user m)) (.veto (.user m.val))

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

/-- A parameter as it is written: of a boolean or a number. -/
structure WrittenParameter (p : Program) (count : Nat) (x : Parameter) (q : Meaning.Parameter) :
    Prop where
  label : x.label.val = q.label
  declared : x.declared.list = none ∧
    (x.declared.base = .Boolean ∨ x.declared.base = .Number)
  predicates : List.Forall₂ (fun c r => c.message.val = r.message ∧
    WrittenTerm p count c.condition r.condition) x.predicates.val q.predicates
  default : match x.default, q.default with
    | none, none => True
    | some e, some t => WrittenTerm p count e t
    | _, _ => False

/-- A definition as it is written. -/
structure WrittenDefinition (p : Program) (d : Definition) (D : Meaning.Definition) : Prop where
  parameters : List.Forall₂ (WrittenParameter p d.parameters.val.length) d.parameters.val
    D.parameters
  results : List.Forall₂ (fun o r => o.label.val = r.label ∧
    WrittenTerm p d.parameters.val.length o.body r.body) d.outlets.val D.results

/-- The value that a request gives a parameter of the root. -/
def givenAt (request : Request) (x : Usize) : Option Given := do
  let part ← request.parts.val[1]?
  let value ← part.values.val[x.val]?
  value

inductive WrittenGiven : Given → Meaning.Value → Prop
  | boolean {b} : WrittenGiven (.Item (.Boolean b)) (.boolean b)
  | number {r} : WrittenGiven (.Item (.Number r)) (.number (rational r))

/-- A request as it is written, for a definition. -/
def WrittenRequest (request : Request) (d : Definition) (σ : Meaning.Request) : Prop :=
  ∀ (x : Usize) parameter, d.parameters.val[x.val]? = some parameter →
    match givenAt request x, σ [.label parameter.label.val] with
    | none, none => True
    | some g, some v => WrittenGiven g v
    | _, _ => False

/-- The keys of the places of the parameters of the root. -/
def ParameterKeys (d : Definition) (κ : Place → Meaning.Key) : Prop :=
  ∀ (x : Usize) parameter, d.parameters.val[x.val]? = some parameter →
    κ ⟨2#usize, parameter.term⟩ = [.label parameter.label.val]

/-! ## The link -/

/-- Every result of an answer has the outcome that its term has by the rules of the meaning. -/
def EvalMeans : Prop := ∀ p rk limits plan request answer d D σ κ,
  planning.plan p rk limits = ok (.Accepted plan) →
  evaluation.intake.intake plan request = ok (.Accepted ⟨plan, request⟩) →
  evaluation.eval ⟨plan, request⟩ = ok answer →
  p.definitions.val[p.root.val]? = some d → WrittenDefinition p d D →
  WrittenRequest request d σ → ParameterKeys d κ →
  ∀ (r : Nat) (n : Usize), answer.outlets.val[r]? = some n → ∃ e o,
    answer.entries.val[n.val]? = some e ∧ WrittenOut κ (out e.analysis.outcome) o ∧
    Meaning.Evaluates D σ [] (.result r) o

end Lemma.Specification
