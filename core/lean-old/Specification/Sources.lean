import Specification.Core

/-! The sources of vetoes, and of what is waited for (`CORE.md` 3.2). -/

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
  ps.map α = vs.map .value

/-- A list operator with the elements of its list, and the frames of its bodies. -/
def Over (frames : List Frame) (α : Analyses) (place : Place) (each : Each) (es : List Thunk)
    (ks : List Usize) : Prop :=
  α ⟨place.frame, each.list⟩ = .value (.list es) ∧
    AreElements frames ks place each.scope es

/-- 7.8: a predicate with a message that is false for the value of the parameter of a place. -/
def Refuted (p : Program) (request : Request) (frames : List Frame) (α : Analyses)
    (frame : Frame) (place : Place) (x message : Usize) : Prop :=
  ∃ (definition : Definition) (parameter : Parameter) (c : Predicate) (k : Usize) (v : Val),
    definitionAt p frames place.frame = some definition ∧
    definition.parameters.val[x.val]? = some parameter ∧
    (raw p request α frame parameter place x).outcome = .value v ∧
    c ∈ parameter.predicates.val ∧ c.message = message ∧
    IsPredicate frames k place parameter.scope v ∧
    α ⟨k, c.condition⟩ = .value (.boolean false)

/-- 7.8: the request gives the value of a parameter. -/
def ByRequest (p : Program) (request : Request) (frame : Frame) (place : Place) (x : Usize) :
    Prop :=
  argumentPlace p frame place.frame x = none ∧ provided request frame x ≠ none

/-- 3.2: the sites of vetoes: the term and the place of an occurrence, and the message that it is the
site of. -/
inductive Site (p : Program) (request : Request) (frames : List Frame) (α : Analyses) :
    Term → Place → Message → Prop
  | stated {m place} : Site p request frames α (.Veto m) place (.Program m)
  | refuted {x m place frame} : frames[place.frame.val]? = some frame →
      Refuted p request frames α frame place x m → ¬ ByRequest p request frame place x →
      Site p request frames α (.Parameter x) place (.Program m)
  | primitive {op es place vs m} : Values α (es.val.map (⟨place.frame, ·⟩)) vs →
      applyBases op vs = .veto m → m ∈ messages op →
      Site p request frames α (.Primitive op es) place m
  | sized {op es sizing place vs m} : Values α (es.val.map (⟨place.frame, ·⟩)) vs →
      applyBases op vs = .veto m → m ∈ messages op →
      Site p request frames α (.Sized op es sizing) place m
  | quantity {q place owner scale m} :
      inUnit q.family owner (rational q.number) scale = .veto m →
      m ∈ [Message.BeyondExact, .ScaleNotPositive] →
      Site p request frames α (.Quantity q) place m
  | magnitude {x place q family owner scale m} :
      α ⟨place.frame, x.measure⟩ = .value (.measure q family owner) →
      magnitudeIn q scale = .veto m →
      m ∈ [Message.BeyondExact, .ScaleNotPositive] →
      Site p request frames α (.Magnitude x) place m
  | given {x place frame g reader m} : frames[place.frame.val]? = some frame →
      provided request frame x = some g → givenOut reader g = .veto m →
      m ∈ [Message.BeyondExact, .ScaleNotPositive, .NoOrdering] →
      Site p request frames α (.Given x) place m
  | sorted {each place es ks vs descending a b} : Over frames α place each es ks →
      each.operator = .Sort descending → Values α (ks.map (⟨·, each.body⟩)) vs →
      a ∈ vs → b ∈ vs → compareVals a b = none →
      Site p request frames α (.Each each) place .NoOrdering
  | unmatched {each place es ks y} : Over frames α place each es ks →
      each.operator = .Find y →
      (∀ k ∈ ks, ∃ v, α ⟨k, each.body⟩ = .value v ∧ v ≠ .boolean true) →
      Site p request frames α (.Each each) place .NoMatch
  | sum {each place es ks vs total owner} : Over frames α place each es ks →
      each.operator = .Sum total → Values α (ks.map (⟨·, each.body⟩)) vs →
      sumOut total owner vs = .veto .BeyondExact →
      Site p request frames α (.Each each) place .BeyondExact
  | product {each place es ks vs kind} : Over frames α place each es ks →
      each.operator = .Product kind → Values α (ks.map (⟨·, each.body⟩)) vs →
      foldOut .Multiply (amount kind 1) vs = .veto .BeyondExact →
      Site p request frames α (.Each each) place .BeyondExact
  | unordered {each place es ks vs a b} : Over frames α place each es ks →
      each.operator = .Unique ∨ each.operator = .Index → Values α (ks.map (⟨·, each.body⟩)) vs →
      a ∈ vs.flatMap entriesOf → b ∈ vs.flatMap entriesOf → compareKeys a.2 b.2 = none →
      Site p request frames α (.Each each) place .NoOrdering
  | duplicate {each place es ks vs} : Over frames α place each es ks →
      each.operator = .Index → Values α (ks.map (⟨·, each.body⟩)) vs →
      ¬ Distinct (vs.flatMap entriesOf) →
      Site p request frames α (.Each each) place .DuplicateKey
  | emptyProduct {each place kind} :
      α ⟨place.frame, each.list⟩ = .value (.list []) → each.operator = .Product kind →
      Site p request frames α (.Each each) place .ListEmpty
  | emptyEnd {last list place} : α ⟨place.frame, list⟩ = .value (.list []) →
      Site p request frames α (.End last list) place .ListEmpty

/-- 7.8: the parameter of the instance of the frame of a place, which nothing binds. -/
def Unbound (p : Program) (frames : List Frame) (place : Place) (x : Usize) (frame : Frame)
    (parameter : Parameter) : Prop :=
  frames[place.frame.val]? = some frame ∧ argumentPlace p frame place.frame x = none ∧
    ∃ definition, definitionAt p frames place.frame = some definition ∧
      definition.parameters.val[x.val]? = some parameter

/-- 3.2: the sites of what is waited for: the term and the place of an occurrence, and the key, with what
is wrong there, that it is the site of. -/
inductive NeedSite (p : Program) (request : Request) (frames : List Frame) (α : Analyses) :
    Term → Place → Place × Lack → Prop
  /-- The request gives nothing, and the parameter is required. -/
  | missing {x place frame parameter} : Unbound p frames place x frame parameter →
      provided request frame x = none → parameter.default = none → parameter.declared.list = none →
      NeedSite p request frames α (.Given x) place (⟨place.frame, parameter.term⟩, .Missing)
  /-- What the request gives has not the shape of the parameter. -/
  | shape {x place frame parameter n} : Unbound p frames place x frame parameter →
      provided request frame x = some (.Invalid n) →
      NeedSite p request frames α (.Given x) place (⟨place.frame, parameter.term⟩, .Shape)
  /-- A predicate is false for what the request gives. -/
  | refused {x m place frame} : frames[place.frame.val]? = some frame →
      Refuted p request frames α frame place x m → ByRequest p request frame place x →
      NeedSite p request frames α (.Parameter x) place (place, .Refused m)

/-- The analyses of the places of an answer. -/
noncomputable abbrev analyses (answer : Answer) : Analyses := analysisAt answer.entries.val

end Provenance

/-- The place is not that of a request value. -/
def NotGiven (p : Program) (q : Place) : Prop :=
  ∀ node x, p.terms.val[q.term.val]? = some node → node.term ≠ .Given x

end Lemma.Specification
