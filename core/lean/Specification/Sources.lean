import Specification.Core

/-! The sources of vetoes (`CORE.md` 3.2). -/

open Aeneas Aeneas.Std Result

namespace Lemma.Specification

open evaluation.values evaluation.answer ir.program evaluation.request planning planning.rejections planning.layout

namespace Provenance

/-- The messages with which an operator vetoes (8). -/
def messages : Operator → List Message
  | .Add => [.BeyondExact]
  | .Subtract => [.BeyondExact]
  | .Multiply => [.BeyondExact]
  | .Divide => [.DivisionByZero, .BeyondExact]
  | .Modulo => [.DivisionByZero, .BeyondExact]
  | .Round => [.StepNotPositive, .BeyondExact]
  | .Floor => [.StepNotPositive, .BeyondExact]
  | .Ceiling => [.StepNotPositive, .BeyondExact]
  | .Less => [.NoOrdering]
  | .AtMost => [.NoOrdering]
  | .Greater => [.NoOrdering]
  | .AtLeast => [.NoOrdering]
  | .Range => [.NoOrdering]
  | .Member => [.NoOrdering]
  | .Top => [.CountNotWhole]
  | .Entry => [.EmptyKey]
  | .Lookup => [.NoOrdering, .NoMatch]
  | .Sqrt => [.BeyondExact, .OutsideDomain, .DivisionByZero, .NotDecided]
  | .Sin => [.BeyondExact, .OutsideDomain, .DivisionByZero, .NotDecided]
  | .Cos => [.BeyondExact, .OutsideDomain, .DivisionByZero, .NotDecided]
  | .Tan => [.BeyondExact, .OutsideDomain, .DivisionByZero, .NotDecided]
  | .Asin => [.BeyondExact, .OutsideDomain, .DivisionByZero, .NotDecided]
  | .Acos => [.BeyondExact, .OutsideDomain, .DivisionByZero, .NotDecided]
  | .Atan => [.BeyondExact, .OutsideDomain, .DivisionByZero, .NotDecided]
  | .Log => [.BeyondExact, .OutsideDomain, .DivisionByZero, .NotDecided]
  | .Exp => [.BeyondExact, .OutsideDomain, .DivisionByZero, .NotDecided]
  | .Power => [.BeyondExact, .OutsideDomain, .DivisionByZero, .NotDecided]
  | .ShiftDuration => [.NotMicroseconds, .DateOutOfRange]
  | .ShiftCalendar => [.NotMonths, .DateOutOfRange]
  | .CalendarYear => [.DateOutOfRange]
  | .CalendarMonth => [.DateOutOfRange]
  | .CalendarWeek => [.DateOutOfRange]
  | _ => []

/-- Places whose outcomes are values. -/
def Values (α : Analyses) (ps : List Place) (vs : List Val) : Prop :=
  ps.map (fun q => (α q).outcome) = vs.map .value

/-- A list operator with the elements of its list, and the frames of its bodies. -/
def Over (frames : List Frame) (α : Analyses) (place : Place) (each : Each) (es : List Thunk)
    (ks : List Usize) : Prop :=
  (α ⟨place.frame, each.list⟩).outcome = .value (.list es) ∧
    AreElements frames ks place each.scope es

/-- 7.8: a predicate with a message that is false for the value of the parameter of a place. -/
def Refuted (p : Program) (request : Request) (frames : List Frame) (α : Analyses)
    (frame : Frame) (place : Place) (x message : Usize) : Prop :=
  ∃ (definition : Definition) (parameter : Parameter) (c : Predicate) (k : Usize) (v : Val),
    definitionAt p frames place.frame = some definition ∧
    definition.parameters.val[x.val]? = some parameter ∧
    (raw p request α frame parameter place x).reading.outcome = .value v ∧
    c ∈ parameter.predicates.val ∧ c.message = message ∧
    IsPredicate frames k place parameter.scope v ∧
    (α ⟨k, c.condition⟩).outcome = .value (.boolean false)

/-- 7.8: the request gives the value of a parameter. -/
def ByRequest (p : Program) (request : Request) (frame : Frame) (place : Place) (x : Usize) :
    Prop :=
  argumentPlace p frame place.frame x = none ∧ provided request frame x ≠ none

/-- 3.2: the sites of the reasons other than `missing`: the term and the place of an occurrence,
and the reason that it is the site of. -/
inductive Site (p : Program) (request : Request) (frames : List Frame) (α : Analyses) :
    Term → Place → Why → Prop
  | user {m place} : Site p request frames α (.Veto .User m) place (.user m)
  | stated {m place} :
      Site p request frames α (.Veto .Computation m) place (.computation (.Program m))
  | invalidData {x m place frame} : frames[place.frame.val]? = some frame →
      Refuted p request frames α frame place x m → ByRequest p request frame place x →
      Site p request frames α (.Parameter x) place (.invalidData place m)
  | refuted {x m place frame} : frames[place.frame.val]? = some frame →
      Refuted p request frames α frame place x m → ¬ ByRequest p request frame place x →
      Site p request frames α (.Parameter x) place (.computation (.Program m))
  | primitive {op es place vs m} : Values α (es.val.map (⟨place.frame, ·⟩)) vs →
      applyBases op vs = .veto (.computation m) → m ∈ messages op →
      Site p request frames α (.Primitive op es) place (.computation m)
  | sized {op es sizing place vs m} : Values α (es.val.map (⟨place.frame, ·⟩)) vs →
      applyBases op vs = .veto (.computation m) → m ∈ messages op →
      Site p request frames α (.Sized op es sizing) place (.computation m)
  | quantity {q place owner scale m} :
      inUnit q.family owner (rational q.number) scale = .veto (.computation m) →
      m ∈ [Message.BeyondExact, .ScaleNotPositive] →
      Site p request frames α (.Quantity q) place (.computation m)
  | magnitude {x place q family owner scale m} :
      (α ⟨place.frame, x.measure⟩).outcome = .value (.measure q family owner) →
      magnitudeIn q scale = .veto (.computation m) →
      m ∈ [Message.BeyondExact, .ScaleNotPositive] →
      Site p request frames α (.Magnitude x) place (.computation m)
  | given {x place frame g reader m} : frames[place.frame.val]? = some frame →
      provided request frame x = some g → givenOut reader g = .veto (.computation m) →
      m ∈ [Message.BeyondExact, .ScaleNotPositive, .NoOrdering] →
      Site p request frames α (.Given x) place (.computation m)
  | sorted {each place es ks vs descending a b} : Over frames α place each es ks →
      each.operator = .Sort descending → Values α (ks.map (⟨·, each.body⟩)) vs →
      a ∈ vs → b ∈ vs → compareVals a b = none →
      Site p request frames α (.Each each) place (.computation .NoOrdering)
  | unmatched {each place es ks y} : Over frames α place each es ks →
      each.operator = .Find y →
      (∀ k ∈ ks, ∃ v, (α ⟨k, each.body⟩).outcome = .value v ∧ v ≠ .boolean true) →
      Site p request frames α (.Each each) place (.computation .NoMatch)
  | sum {each place es ks vs total owner} : Over frames α place each es ks →
      each.operator = .Sum total → Values α (ks.map (⟨·, each.body⟩)) vs →
      sumOut total owner vs = .veto (.computation .BeyondExact) →
      Site p request frames α (.Each each) place (.computation .BeyondExact)
  | product {each place es ks vs kind} : Over frames α place each es ks →
      each.operator = .Product kind → Values α (ks.map (⟨·, each.body⟩)) vs →
      foldOut .Multiply (amount kind 1) vs = .veto (.computation .BeyondExact) →
      Site p request frames α (.Each each) place (.computation .BeyondExact)
  | unordered {each place es ks vs a b} : Over frames α place each es ks →
      each.operator = .Unique ∨ each.operator = .Index → Values α (ks.map (⟨·, each.body⟩)) vs →
      a ∈ vs.flatMap entriesOf → b ∈ vs.flatMap entriesOf → compareKeys a.2 b.2 = none →
      Site p request frames α (.Each each) place (.computation .NoOrdering)
  | duplicate {each place es ks vs} : Over frames α place each es ks →
      each.operator = .Index → Values α (ks.map (⟨·, each.body⟩)) vs →
      ¬ Distinct (vs.flatMap entriesOf) →
      Site p request frames α (.Each each) place (.computation .DuplicateKey)
  | emptyProduct {each place kind} :
      (α ⟨place.frame, each.list⟩).outcome = .value (.list []) → each.operator = .Product kind →
      Site p request frames α (.Each each) place (.computation .ListEmpty)
  | emptyEnd {last list place} : (α ⟨place.frame, list⟩).outcome = .value (.list []) →
      Site p request frames α (.End last list) place (.computation .ListEmpty)

/-- 3.2: the site of a missing key: the request value of a parameter that the request does not
provide, and that is not read as the empty list. -/
def MissingSite (p : Program) (request : Request) (frames : List Frame) (place : Place)
    (a : Reading) (key : Place) (t : Term) : Prop :=
  ∃ x frame definition parameter, t = .Given x ∧ frames[place.frame.val]? = some frame ∧
    definitionAt p frames place.frame = some definition ∧
    definition.parameters.val[x.val]? = some parameter ∧
    provided request frame x = none ∧ parameter.declared.list = none ∧
    key = ⟨place.frame, parameter.term⟩ ∧ a = ⟨.veto (.missing {key}), {key}, {key}⟩

/-- 10.1: an entry demands another, and itself. -/
inductive Demands (answer : Answer) : Nat → Nat → Prop
  | refl {i} : Demands answer i i
  | step {i j k e r} : answer.entries.val[i]? = some e → r ∈ e.reads.val → r.demanded = true →
      r.entry.val = j → Demands answer j k → Demands answer i k

/-- The analyses of the places of an answer. -/
noncomputable abbrev analyses (answer : Answer) : Analyses := analysisAt answer.entries.val

/-- The entry of a missing site (3.2), and its key. -/
def IsMissingSite (p : Program) (request : Request) (answer : Answer) (j : Nat) (key : Place) :
    Prop :=
  ∃ e node, answer.entries.val[j]? = some e ∧ p.terms.val[e.place.term.val]? = some node ∧
    MissingSite p request answer.frames.val e.place (reading e.analysis) key node.term

end Provenance

/-! ## The keys of missing data -/

/-- The place is not that of a request value. -/
def NotGiven (p : Program) (q : Place) : Prop :=
  ∀ node x, p.terms.val[q.term.val]? = some node → node.term ≠ .Given x

/-- The key is of a required parameter that nothing binds and the request does not provide. -/
def RequiredKey (p : Program) (request : Request) (answer : Answer) (k : Place) : Prop :=
  ∃ frame definition, ∃ x : Usize, ∃ parameter,
    answer.frames.val[k.frame.val]? = some frame ∧
    definitionAt p answer.frames.val k.frame = some definition ∧
    definition.parameters.val[x.val]? = some parameter ∧ k.term = parameter.term ∧
    provided request frame x = none ∧ argumentPlace p frame k.frame x = none ∧
    parameter.default = none ∧ parameter.declared.list = none

end Lemma.Specification
