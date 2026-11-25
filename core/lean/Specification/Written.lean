import Specification.Guarantees
import Specification.Theorems
import Specification.Types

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
  | .modulo => .Modulo
  | .absolute => .Absolute
  | .round => .Round
  | .floor => .Floor
  | .ceiling => .Ceiling
  | .toNumber => .ToNumber
  | .toRatio => .ToRatio
  | .less => .Less
  | .atMost => .AtMost
  | .greater => .Greater
  | .atLeast => .AtLeast
  | .is => .Is
  | .not => .Not
  | .append => .Append
  | .top => .Top
  | .textLength => .TextLength
  | .toTime => .ToTime
  | .range => .Range
  | .lower => .Lower
  | .upper => .Upper
  | .member => .Member
  | .shiftDuration => .ShiftDuration
  | .shiftCalendar => .ShiftCalendar
  | .spanDuration => .SpanDuration
  | .spanCalendar => .SpanCalendar
  | .calendarYear => .CalendarYear
  | .calendarMonth => .CalendarMonth
  | .calendarWeek => .CalendarWeek
  | .entry => .Entry
  | .lookup => .Lookup
  | .sqrt => .Sqrt
  | .sin => .Sin
  | .cos => .Cos
  | .tan => .Tan
  | .asin => .Asin
  | .acos => .Acos
  | .atan => .Atan
  | .log => .Log
  | .exp => .Exp
  | .power => .Power

def writtenAmount : Meaning.Amount → Amount
  | .number => .Number
  | .ratio => .Ratio

/-- An operator on lists as it is written. -/
inductive WrittenList : ListOperator → Meaning.ListOperator → Prop
  | map : WrittenList .Map .map
  | filter : WrittenList .Filter .filter
  | sort {d} : WrittenList (.Sort d) (.sort d)
  | find {y} : WrittenList (.Find y) .find
  | junction {β} : WrittenList (.Junction β) (.junction β)
  | sum {k} : WrittenList (.Sum (.Amount (writtenAmount k))) (.sum k)
  | product {k} : WrittenList (.Product (writtenAmount k)) (.product k)
  | unique : WrittenList .Unique .unique
  | index : WrittenList .Index .index

def writtenVeto : Meaning.VetoKind → VetoKind
  | .user => .User
  | .computation => .Computation

/-- The date that is written. -/
def dateOf : math.calendar.Date → Meaning.Date
  | .Day d o => .day d.val o.val
  | .Instant m o => .instant m.val o.val

/-- The time that is written. -/
def timeOf (t : math.calendar.Time) : Meaning.Time := ⟨t.micros.val, t.offset.val⟩

/-- The code points of the text that is written. -/
def pointsOf (points : List U32) : List Nat := points.map (·.val)

/-- The term of a number, in a definition with so many parameters, is written for a term. -/
inductive WrittenTerm (p : Program) : Nat → Usize → Meaning.Term → Prop
  | boolean {count e node b} : p.terms.val[e.val]? = some node → node.term = .Boolean b →
      WrittenTerm p count e (.boolean b)
  | number {count e node r} : p.terms.val[e.val]? = some node → node.term = .Number r →
      WrittenTerm p count e (.number (rational r))
  | ratio {count e node r} : p.terms.val[e.val]? = some node → node.term = .Ratio r →
      WrittenTerm p count e (.ratio (rational r))
  | text {count e node t} : p.terms.val[e.val]? = some node → node.term = .Text t →
      WrittenTerm p count e (.text (pointsOf t.val))
  | date {count e node d} : p.terms.val[e.val]? = some node → node.term = .Date d →
      WrittenTerm p count e (.date (dateOf d.date) d.placed)
  | time {count e node t} : p.terms.val[e.val]? = some node → node.term = .Time t →
      WrittenTerm p count e (.time (timeOf t.time) t.placed)
  | instant {count e node} : p.terms.val[e.val]? = some node → node.term = .Instant →
      WrittenTerm p count e .instant
  | own {count e node x} : p.terms.val[e.val]? = some node → node.term = .Parameter x →
      WrittenTerm p count e (.parameter x.val)
  | parameter {count e node l} : p.terms.val[e.val]? = some node → node.term = .Read l →
      l.val < count → WrittenTerm p count e (.parameter l.val)
  | result {count e node} {l : Usize} {r : Nat} : p.terms.val[e.val]? = some node →
      node.term = .Read l → l.val = count + r → WrittenTerm p count e (.result r)
  | binder {count e node k} : p.terms.val[e.val]? = some node → node.term = .Binder k →
      WrittenTerm p count e (.binder k.val)
  | primitive {count e node es op ts} : p.terms.val[e.val]? = some node →
      node.term = .Primitive (writtenOperator op) es → es.val.length = ts.length →
      (∀ (i : Nat) (a : Usize) (t : Meaning.Term), es.val[i]? = some a → ts[i]? = some t →
         WrittenTerm p count a t) →
      WrittenTerm p count e (.primitive op ts)
  | junction {count e node β es ts} : p.terms.val[e.val]? = some node → node.term = .Junction β es →
      es.val.length = ts.length →
      (∀ (i : Nat) (a : Usize) (t : Meaning.Term), es.val[i]? = some a → ts[i]? = some t →
         WrittenTerm p count a t) →
      WrittenTerm p count e (.junction β ts)
  | choose {count e node d bs t ts} : p.terms.val[e.val]? = some node → node.term = .Choose d bs →
      WrittenTerm p count d t → bs.val.length = ts.length →
      (∀ (i : Nat) (b : Branch) (x : Meaning.Term × Meaning.Term), bs.val[i]? = some b →
        ts[i]? = some x → WrittenTerm p count b.condition x.1) →
      (∀ (i : Nat) (b : Branch) (x : Meaning.Term × Meaning.Term), bs.val[i]? = some b →
        ts[i]? = some x → WrittenTerm p count b.body x.2) →
      WrittenTerm p count e (.choose t ts)
  | veto {count e node kind m} : p.terms.val[e.val]? = some node →
      node.term = .Veto (writtenVeto kind) m → WrittenTerm p count e (.veto kind m.val)
  | isVeto {count e node a t} : p.terms.val[e.val]? = some node → node.term = .Probe a →
      WrittenTerm p count a t → WrittenTerm p count e (.isVeto t)
  | self {count e node} : p.terms.val[e.val]? = some node → node.term = .Own →
      WrittenTerm p count e .self
  | project {count e node a label ds t} : p.terms.val[e.val]? = some node →
      node.term = .Project a label ds → WrittenTerm p count a t →
      WrittenTerm p count e (.project t label.val)
  | list {count e node es ts} : p.terms.val[e.val]? = some node → node.term = .List es →
      es.val.length = ts.length →
      (∀ (i : Nat) (a : Usize) (t : Meaning.Term), es.val[i]? = some a → ts[i]? = some t →
         WrittenTerm p count a t) →
      WrittenTerm p count e (.list ts)
  | each {count e node a op t b} : p.terms.val[e.val]? = some node → node.term = .Each a →
      WrittenList a.operator op → WrittenTerm p count a.list t → WrittenTerm p count a.body b →
      WrittenTerm p count e (.each op t b)
  | end' {count e node last a t} : p.terms.val[e.val]? = some node → node.term = .End last a →
      WrittenTerm p count a t → WrittenTerm p count e (.end last t)
  | quantity {count e node q} : p.terms.val[e.val]? = some node → node.term = .Quantity q →
      q.owner = none →
      WrittenTerm p count e (.quantity (rational q.number) q.family.val q.unit.val none)
  | owned {count e node q a t} : p.terms.val[e.val]? = some node → node.term = .Quantity q →
      q.owner = some a → WrittenTerm p count a t →
      WrittenTerm p count e (.quantity (rational q.number) q.family.val q.unit.val (some t))
  | magnitude {count e node m t} : p.terms.val[e.val]? = some node → node.term = .Magnitude m →
      WrittenTerm p count m.measure t →
      WrittenTerm p count e (.magnitude t m.family.val m.unit.val)
  | keep {count e node es op j ts} : p.terms.val[e.val]? = some node →
      node.term = .Sized (writtenOperator op) es (.Keep j) → es.val.length = ts.length →
      (∀ (i : Nat) (a : Usize) (t : Meaning.Term), es.val[i]? = some a → ts[i]? = some t →
         WrittenTerm p count a t) →
      WrittenTerm p count e (.keep op ts j.val)
  | fresh {count e node es op F ts} : p.terms.val[e.val]? = some node →
      node.term = .Sized (writtenOperator op) es (.Fresh F none) → es.val.length = ts.length →
      (∀ (i : Nat) (a : Usize) (t : Meaning.Term), es.val[i]? = some a → ts[i]? = some t →
         WrittenTerm p count a t) →
      WrittenTerm p count e (.fresh op ts F.val none)
  | freshOwned {count e node es op F a' t' ts} : p.terms.val[e.val]? = some node →
      node.term = .Sized (writtenOperator op) es (.Fresh F (some a')) →
      es.val.length = ts.length → WrittenTerm p count a' t' →
      (∀ (i : Nat) (a : Usize) (t : Meaning.Term), es.val[i]? = some a → ts[i]? = some t →
         WrittenTerm p count a t) →
      WrittenTerm p count e (.fresh op ts F.val (some t'))
  | total {count e node a F t b} : p.terms.val[e.val]? = some node → node.term = .Each a →
      a.operator = .Sum (.Loose F) → WrittenTerm p count a.list t → WrittenTerm p count a.body b →
      WrittenTerm p count e (.total F.val none t b)
  | totalOwned {count e node a F a' t' t b} : p.terms.val[e.val]? = some node → node.term = .Each a →
      a.operator = .Sum (.Owned F a') → WrittenTerm p count a' t' → WrittenTerm p count a.list t →
      WrittenTerm p count a.body b →
      WrittenTerm p count e (.total F.val (some t') t b)
  | implicit {count e node g} : p.terms.val[e.val]? = some node → node.term = .Implicit g →
      WrittenTerm p count e (.implicit g.val)
  | apply {count e node a args providers} : p.terms.val[e.val]? = some node → node.term = .Apply a →
      a.arguments.val.length = args.length →
      (∀ (i : Nat) (b : Argument) (x : Nat × Bool × Meaning.Term), a.arguments.val[i]? = some b →
        args[i]? = some x → b.literal = x.2.1 ∧ b.parameter.val = x.1) →
      (∀ (i : Nat) (b : Argument) (x : Nat × Bool × Meaning.Term), a.arguments.val[i]? = some b →
        args[i]? = some x → x.2.1 = false → WrittenTerm p count b.term x.2.2) →
      (∀ (i : Nat) (b : Argument) (x : Nat × Bool × Meaning.Term), a.arguments.val[i]? = some b →
        args[i]? = some x → x.2.1 = true → ∀ definition : Definition,
        p.definitions.val[a.definition.val]? = some definition →
        WrittenTerm p definition.parameters.val.length b.term x.2.2) →
      a.providers.val.length = providers.length →
      (∀ (i : Nat) (b : Provider) (x : Nat × Meaning.Term), a.providers.val[i]? = some b →
        providers[i]? = some x → b.implicit.val = x.1) →
      (∀ (i : Nat) (b : Provider) (x : Nat × Meaning.Term), a.providers.val[i]? = some b →
        providers[i]? = some x → WrittenTerm p count b.term x.2) →
      WrittenTerm p count e (.apply a.definition.val a.name.val args providers)

/-- A parameter as it is written. -/
structure WrittenParameter (p : Program) (count : Nat) (x : Parameter) (q : Meaning.Parameter) :
    Prop where
  label : x.label.val = q.label
  measure : match measureOf x.declared, q.measure with
    | none, none => True
    | some m, some (F, ω) => m.family.val = F ∧ match x.owner, ω with
      | none, none => True
      | some e, some t => WrittenTerm p count e t
      | _, _ => False
    | _, _ => False
  list : x.declared.list.isSome = q.list
  rows : (rowDefinition x.declared).map (·.val) = q.rows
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

/-- The scale of a unit as it is written. -/
inductive WrittenScale (p : Program) : Scale → Meaning.Scale → Prop
  | literal {q} : WrittenScale p (.Literal q) (.literal (rational q))
  | dynamic {ds xs} : List.Forall₂ (fun d x => d.definition.val = x.1 ∧ ∃ definition,
      p.definitions.val[d.definition.val]? = some definition ∧
      WrittenTerm p definition.parameters.val.length d.term x.2) ds.val xs →
      WrittenScale p (.Dynamic ds) (.dynamic xs)

/-! ## The working precision -/

/-- What the generated functions decide. -/
def precision : Meaning.Precision := fun op x y =>
  Fits x → Fits y →
    approximates (writtenOperator op) (match op with
      | .power => [.number x, .number y]
      | _ => [.number x]) ≠
      some (.veto (.computation .NotDecided))

/-- 8.3: they decide all but what is next to a half, or to a pole of the tangent. -/
def PrecisionFaithful : Prop := Meaning.Faithful precision

/-! ## Programs, whole -/

/-- A program as it is written. -/
structure WrittenProgram (p : Program) (P : Meaning.Program) : Prop where
  root : p.root.val = P.root
  precision : P.precision = precision
  families : List.Forall₂ (fun f scales =>
    List.Forall₂ (fun u s => WrittenScale p u.scale s) f.units.val scales) p.families.val P.families
  implicits : List.Forall₂ (fun i t => WrittenTerm p 0 i.root t) p.implicits.val P.implicits
  definitions : List.Forall₂ (WrittenDefinition p) p.definitions.val P.definitions

/-! ## Values, instances and frames -/

/-- A scalar of a key as it is written. -/
inductive WrittenScalar : Val → Meaning.Scalar → Prop
  | boolean {b} : WrittenScalar (.boolean b) (.boolean b)
  | number {q} : WrittenScalar (.number q) (.number q)
  | ratio {q} : WrittenScalar (.ratio q) (.ratio q)
  | text {t} : WrittenScalar (.text t) (.text (pointsOf t))
  | date {d} : WrittenScalar (.date d) (.date (dateOf d))
  | time {t} : WrittenScalar (.time t) (.time (timeOf t))

/-- A part of a key as it is written. -/
inductive WrittenPart : Val → Meaning.Part → Prop
  | one {v s} : WrittenScalar v s → WrittenPart v (.one s)
  | range {a b s s'} : WrittenScalar a s → WrittenScalar b s' →
      WrittenPart (.range a b) (.range s s')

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
  | row {φ place j d part i} {owner : Frame} {definition : Definition} {x : Nat}
      {parameter : Parameter} :
      frames[place.frame.val]? = some owner →
      definitionAt p frames place.frame = some definition →
      definition.parameters.val[x]? = some parameter → place.term = parameter.given →
      IsInstance p frames φ d (.Row place j) owner.implicits.val part →
      WrittenFrame p request frames place.frame (.mk i []) →
      WrittenInstance p request frames φ (.row i parameter.label.val (j.val + 1) d.val)

/-- A frame, as it is written: that of the root binding terms, or one that has the bindings of an
instance frame or of the frame of providers, and variables that are bound to thunks. -/
inductive WrittenFrame (p : Program) (request : Request) (frames : List Frame) :
    Usize → Meaning.Frame → Prop
  | top : WrittenFrame p request frames 0#usize .root
  | mk {φ frame scope d inst i ρ} : frames[φ.val]? = some frame →
      scopeAt p frame = some scope → definitionOf scope = some d →
      frames[frame.instance.val]? = some inst → frame.implicits.val = inst.implicits.val →
      WrittenInstance p request frames frame.instance i →
      frame.variables.val.length = ρ.length →
      (∀ (k : Nat) b ℓ, frame.variables.val[k]? = some b → ρ[k]? = some ℓ →
        WrittenThunk p request frames (bound b) ℓ) →
      WrittenFrame p request frames φ (.mk i ρ)
  | provider {φ frame scope d d' i ρ} {k : Usize} {own : Frame} : frames[φ.val]? = some frame →
      scopeAt p frame = some scope → definitionOf scope = some d →
      frame.instance.val = k.val + 1 → frames[k.val]? = some own →
      scopeAt p own = some (.Provider d') → frame.implicits.val = own.implicits.val →
      WrittenInstance p request frames frame.instance i →
      frame.variables.val.length = ρ.length →
      (∀ (k : Nat) b ℓ, frame.variables.val[k]? = some b → ρ[k]? = some ℓ →
        WrittenThunk p request frames (bound b) ℓ) →
      WrittenFrame p request frames φ (.provider i ρ)

/-- A thunk as it is written. -/
inductive WrittenThunk (p : Program) (request : Request) (frames : List Frame) :
    Thunk → Meaning.Thunk → Prop
  | ready {w v} : WrittenValue p request frames w v →
      WrittenThunk p request frames (.ready w) (.ready v)
  | place {pl Φ t} : WrittenFrame p request frames pl.frame Φ →
      WrittenTerm p (countAt p frames pl.frame) pl.term t →
      WrittenThunk p request frames (.place pl) (.term Φ t)

/-- A value as it is written. Its dates are representable, and the ends of its ranges are in order. -/
inductive WrittenValue (p : Program) (request : Request) (frames : List Frame) :
    Val → Meaning.Value → Prop
  | boolean {b} : WrittenValue p request frames (.boolean b) (.boolean b)
  | number {q} : WrittenValue p request frames (.number q) (.number q)
  | ratio {q} : WrittenValue p request frames (.ratio q) (.ratio q)
  | instance' {φ i} : WrittenInstance p request frames φ i →
      WrittenValue p request frames (.instance φ) (.instance i)
  | measure {q F} : WrittenValue p request frames (.measure q F none) (.measure q F.val none)
  | owned {q F w i} : WrittenInstance p request frames w i →
      WrittenValue p request frames (.measure q F (some w)) (.measure q F.val (some i))
  | text {t} : WrittenValue p request frames (.text t) (.text (pointsOf t))
  | date {d} : Calendar.ValidDate d → WrittenValue p request frames (.date d) (.date (dateOf d))
  | time {t} : WrittenValue p request frames (.time t) (.time (timeOf t))
  | range {a b a' b' o} : WrittenValue p request frames a a' → WrittenValue p request frames b b' →
      compareVals a b = some o → o ≠ .gt → WrittenValue p request frames (.range a b) (.range a' b')
  | index {es is} : es.length = is.length →
      (∀ (k : Nat) (e : Usize × List Val) (i : Meaning.Instance × List Meaning.Part),
        es[k]? = some e → is[k]? = some i → List.Forall₂ WrittenPart e.2 i.2) →
      (∀ (k : Nat) (e : Usize × List Val) (i : Meaning.Instance × List Meaning.Part),
        es[k]? = some e → is[k]? = some i → WrittenInstance p request frames e.1 i.1) →
      WrittenValue p request frames (.index es) (.index is)
  | list {es ls} : es.length = ls.length →
      (∀ (k : Nat) e ℓ, es[k]? = some e → ls[k]? = some ℓ →
        WrittenThunk p request frames e ℓ) →
      WrittenValue p request frames (.list es) (.list ls)

end

inductive WrittenCause : Message → Meaning.Cause → Prop
  | beyondExact : WrittenCause .BeyondExact .beyondExact
  | divisionByZero : WrittenCause .DivisionByZero .divisionByZero
  | scaleNotPositive : WrittenCause .ScaleNotPositive .scaleNotPositive
  | stepNotPositive : WrittenCause .StepNotPositive .stepNotPositive
  | listEmpty : WrittenCause .ListEmpty .listEmpty
  | countNotWhole : WrittenCause .CountNotWhole .countNotWhole
  | noMatch : WrittenCause .NoMatch .noMatch
  | noOrdering : WrittenCause .NoOrdering .noOrdering
  | notMicroseconds : WrittenCause .NotMicroseconds .notMicroseconds
  | notMonths : WrittenCause .NotMonths .notMonths
  | dateOutOfRange : WrittenCause .DateOutOfRange .dateOutOfRange
  | duplicateKey : WrittenCause .DuplicateKey .duplicateKey
  | emptyKey : WrittenCause .EmptyKey .emptyKey
  | outsideDomain : WrittenCause .OutsideDomain .outsideDomain
  | notDecided : WrittenCause .NotDecided .notDecided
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
  | row {part path d definition d' x j n} {parameter : Parameter} :
      PartOf p request (some part) path d →
      p.definitions.val[d.val]? = some definition →
      definition.parameters.val[x]? = some parameter →
      rowDefinition parameter.declared = some d' → (rowsIn request part.val x)[j]? = some n →
      PartOf p request (some n) (path ++ [.label parameter.label.val, .position (j + 1)]) d'
  | rootChild {k e node a} : p.applications.val[k]? = some e → p.terms.val[e.val]? = some node →
      node.term = .Apply a →
      PartOf p request (childOf request 0 k) [.root, .application k] a.definition

/-- The value that a part of a request gives a parameter. -/
def givenIn (request : Request) (part : Option Usize) (x : Usize) : Option Given := do
  let n ← part
  let part ← request.parts.val[n.val]?
  let value ← part.values.val[x.val]?
  value

/-- An end of a range that a request gives, as it is written. -/
inductive WrittenEnd (measures : Prop) : GivenEnd → Meaning.GivenItem → Prop
  | number {r} : WrittenEnd measures (.Number r) (.value (.number (rational r)))
  | ratio {r} : WrittenEnd measures (.Ratio r) (.value (.ratio (rational r)))
  | date {d} : Calendar.ValidDate d.date →
      WrittenEnd measures (.Date d) (.date (dateOf d.date) d.placed)
  | time {t} : WrittenEnd measures (.Time t) (.time (timeOf t.time) t.placed)
  | magnitude {n u} : measures →
      WrittenEnd measures (.Magnitude n u) (.magnitude (rational n) u.val)

/-- What a request gives that is no list, as it is written: numbers in units only for measures, and
dates that are representable. -/
inductive WrittenItem (measures : Prop) : GivenItem → Meaning.GivenItem → Prop
  | boolean {b} : WrittenItem measures (.Boolean b) (.value (.boolean b))
  | number {r} : WrittenItem measures (.Number r) (.value (.number (rational r)))
  | ratio {r} : WrittenItem measures (.Ratio r) (.value (.ratio (rational r)))
  | magnitude {n u} : measures →
      WrittenItem measures (.Magnitude n u) (.magnitude (rational n) u.val)
  | text {t} : WrittenItem measures (.Text t) (.value (.text (pointsOf t.val)))
  | date {d} : Calendar.ValidDate d.date →
      WrittenItem measures (.Date d) (.date (dateOf d.date) d.placed)
  | time {t} : WrittenItem measures (.Time t) (.time (timeOf t.time) t.placed)
  | range {a b a' b'} : WrittenEnd measures a a' → WrittenEnd measures b b' →
      WrittenItem measures (.Range a b) (.range a' b')

inductive WrittenGiven (measures : Prop) : Given → Meaning.Given → Prop
  | item {i v} : WrittenItem measures i v → WrittenGiven measures (.Item i) (.item v)
  | list {is vs} : List.Forall₂ (WrittenItem measures) is.val vs →
      WrittenGiven measures (.List is) (.list vs)
  | rows {ns} : WrittenGiven measures (.Rows ns) (.rows ns.val.length)

/-- A request as it is written. -/
def WrittenRequest (p : Program) (request : Request) (σ : Meaning.Request) : Prop :=
  dateOf request.instant = σ.instant ∧
  ∀ part path d definition (x : Usize) parameter, PartOf p request part path d →
    p.definitions.val[d.val]? = some definition →
    definition.parameters.val[x.val]? = some parameter →
    match givenIn request part x, σ (path ++ [.label parameter.label.val]) with
    | none, none => True
    | some g, some v => WrittenGiven (measureOf parameter.declared ≠ none) g v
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

/-! ## Analyses and reads (10)

The analyses and the reads of the answers are those of `Specification/Analysis.lean`. -/

/-- A place as it is written: that of a parameter, that of its request value, or that of another
term. -/
inductive WrittenSite (p : Program) (request : Request) (frames : List Frame) :
    Place → Meaning.Site → Prop
  | term {pl Φ t node} : p.terms.val[pl.term.val]? = some node → (∀ x, node.term ≠ .Parameter x) →
      WrittenFrame p request frames pl.frame Φ →
      WrittenTerm p (countAt p frames pl.frame) pl.term t → WrittenSite p request frames pl (.term Φ t)
  | parameter {pl i definition parameter} {x : Nat} : WrittenInstance p request frames pl.frame i →
      definitionAt p frames pl.frame = some definition →
      definition.parameters.val[x]? = some parameter → pl.term = parameter.term →
      WrittenSite p request frames pl (.parameter i x)
  | given {pl i definition parameter} {x : Nat} : WrittenInstance p request frames pl.frame i →
      definitionAt p frames pl.frame = some definition →
      definition.parameters.val[x]? = some parameter → pl.term = parameter.given →
      WrittenSite p request frames pl (.given i x)

/-- Keys as they are written. -/
def WrittenKeys (p : Program) (request : Request) (frames : List Frame) (K : Set Place)
    (L : Set Meaning.Key) : Prop :=
  (∀ q ∈ K, ∃ k, KeyOf p request frames q k) ∧ L = {k | ∃ q ∈ K, KeyOf p request frames q k}

/-- An analysis as it is written. -/
structure WrittenAnalysis (p : Program) (request : Request) (frames : List Frame) (a : Reading)
    (b : Meaning.Analysis) : Prop where
  outcome : WrittenOut p request frames a.outcome b.outcome
  opened : WrittenKeys p request frames a.openKeys b.opened
  asked : WrittenKeys p request frames a.askedKeys b.asked

/-- The site of a read as it is written: a term that is the own term of a parameter is read at the
place of the parameter. -/
def WrittenReadSite (p : Program) (request : Request) (frames : List Frame) (pl : Place)
    (s : Meaning.Site) : Prop :=
  WrittenSite p request frames pl s ∨ ∃ Φ i x, s = .term Φ (.parameter x) ∧ Φ.inst = some i ∧
    WrittenSite p request frames pl (.parameter i x)

/-- What an entry reads, as it is written. -/
def WrittenRead (p : Program) (request : Request) (answer : Answer) (r : Read) (x : Meaning.Read) :
    Prop :=
  ∃ e, answer.entries.val[r.entry.val]? = some e ∧
    WrittenReadSite p request answer.frames.val e.place x.site ∧
    WrittenAnalysis p request answer.frames.val (reading e.analysis) x.analysis ∧
    (r.demanded = true ↔ x.demanded)

/-- Every entry of an answer has the analysis of its site, and reads what that reads, in order, with
the same demand. -/
def AnalysesMean : Prop := ∀ p limits request answer P σ, Obtained p limits request answer →
  WrittenProgram p P → WrittenRequest p request σ →
  ∀ e ∈ answer.entries.val, ∀ s, WrittenSite p request answer.frames.val e.place s →
    ∃ a rs, Meaning.Reads P σ s a rs ∧
      WrittenAnalysis p request answer.frames.val (reading e.analysis) a ∧
      List.Forall₂ (WrittenRead p request answer) e.reads.val rs

/-- An accepted request has a meaning. -/
def RequestMeans : Prop := ∀ p rk limits plan request,
  planning.plan p rk limits = ok (.Accepted plan) →
  evaluation.intake.intake plan request = ok (.Accepted ⟨plan, request⟩) →
  ∃ σ, WrittenRequest p request σ

/-- The results of an evaluation have analyses, of the results of the root. -/
def ResultsMean : Prop := ∀ p rk limits plan request answer P σ D,
  planning.plan p rk limits = ok (.Accepted plan) →
  evaluation.intake.intake plan request = ok (.Accepted ⟨plan, request⟩) →
  evaluation.eval ⟨plan, request⟩ = ok answer →
  WrittenProgram p P → WrittenRequest p request σ → P.definitions[P.root]? = some D →
  List.Forall₂ (fun (n : Usize) q => ∃ e a, answer.entries.val[n.val]? = some e ∧
    Meaning.Derives P σ (.term (Meaning.Instance.root P.root).frame q.body) a ∧
    WrittenAnalysis p request answer.frames.val (reading e.analysis) a) answer.outlets.val D.results

/-! ## Types (4) -/

/-- The set of the numbers of a list. -/
def numbersOf (ns : List Usize) : Finset Nat := (ns.map (·.val)).toFinset

/-- The root that is written, in a definition with so many parameters: its fields are its parameters,
and then its results. -/
def writtenRoot (count : Nat) : Root → Meaning.Root
  | .Own => .self
  | .Field l => if l.val < count then .parameter l.val else .result (l.val - count)
  | .Variable k => .binder k.val

/-- The path that is written. -/
def writtenPath (count : Nat) (π : Path) : Meaning.Path :=
  ⟨writtenRoot count π.root, π.labels.val.map (·.val)⟩

/-- The origin that is written. -/
def writtenOrigin (count : Nat) : Owned → Meaning.Origin
  | .None => .none
  | .By π => .one (writtenPath count π) (numbersOf π.definitions.val)
  | .Several => .several

/-- The measure type that is written. -/
def writtenMeasure (count : Nat) (m : MeasureType) : Meaning.MeasureType :=
  ⟨m.family.val, numbersOf m.units.val, writtenOrigin count m.owned⟩

/-- The type of the ends of a range that is written. -/
def writtenEnd (count : Nat) : EndType → Meaning.EndType
  | .Number => .scalar .number
  | .Ratio => .scalar .ratio
  | .Date => .scalar .date
  | .Time => .scalar .time
  | .Measure m => .measure (writtenMeasure count m)

/-- The kind of a part of a key that is written. -/
def writtenKey : KeyKind → Meaning.KeyKind
  | .Boolean => .boolean
  | .Number => .scalar .number
  | .Ratio => .scalar .ratio
  | .Text => .scalar .text
  | .Date => .scalar .date
  | .Time => .scalar .time
  | .Measure F => .family F.val

/-- The part of a key that is written. -/
def writtenPart (part : KeyPart) : Meaning.KeyPart := ⟨writtenKey part.kind, part.range⟩

/-- The type that is written, but for its lists. -/
def writtenBase (count : Nat) : Base → Meaning.Base
  | .Boolean => .boolean
  | .Number => .scalar .number
  | .Ratio => .scalar .ratio
  | .Text => .scalar .text
  | .Date => .scalar .date
  | .Time => .scalar .time
  | .Instance ds => .inst (numbersOf ds.val)
  | .Row d => .row d.val
  | .Measure m => .measure (writtenMeasure count m)
  | .Range x => .range (writtenEnd count x)
  | .Index x => .index (numbersOf x.definitions.val) (x.key.val.map writtenPart) x.length.val

/-- The type that is written, in a definition with so many parameters. -/
def writtenType (count : Nat) (T : Ty) : Meaning.Ty :=
  match T.list with
  | none => .item (writtenBase count T.base)
  | some n => .list (writtenBase count T.base) n.val

/-! ### Signatures -/

/-- The kind of a family that is written. -/
def writtenKind : FamilyKind → Meaning.FamilyKind
  | .Plain => .plain
  | .Duration => .duration
  | .Calendar => .calendar

/-- A signature as it is written: what it says of what the program has. -/
structure WrittenSignature (p : Program) (S : Meaning.Signature) : Prop where
  kind : ∀ (F : Nat) family, p.families.val[F]? = some family → S.kind F = writtenKind family.kind
  parameter : ∀ (f x : Nat) definition parameter, p.definitions.val[f]? = some definition →
    definition.parameters.val[x]? = some parameter →
    S.parameter f x = writtenType definition.parameters.val.length parameter.declared
  result : ∀ (f r : Nat) definition outlet, p.definitions.val[f]? = some definition →
    definition.outlets.val[r]? = some outlet →
    S.result f r = writtenType definition.parameters.val.length outlet.declared
  implicit : ∀ (g : Nat) i, p.implicits.val[g]? = some i → S.implicit g = writtenType 0 i.declared
  fixed : ∀ (g : Nat) i, p.implicits.val[g]? = some i → (S.fixed g ↔ i.fixed = true)

/-! ## Acceptance (6.5)

First what `CORE.md` says of programs and requests and the premises do not. -/

/-- 5.1: the names of the applications of a definition, or of the root, are distinct: no application
is written twice. -/
def NamedOnce (P : Meaning.Program) : Prop := ∀ d, ∃ nss,
  List.Forall₂ Meaning.Names (P.terms d) nss ∧ nss.flatten.Nodup

/-- Every application that is listed is in a term: a request can give what it leaves unbound. -/
def ApplicationsUsed (p : Program) (P : Meaning.Program) : Prop :=
  (∀ (n : Nat) e, p.applications.val[n]? = some e →
    ∃ f arguments providers, Meaning.Applies P none f n arguments providers) ∧
  ∀ (d n : Nat) definition e, p.definitions.val[d]? = some definition →
    definition.applications.val[n]? = some e →
    ∃ f arguments providers, Meaning.Applies P (some d) f n arguments providers

/-- The request has no key but those of what is given. -/
def OnlyGiven (p : Program) (request : Request) (σ : Meaning.Request) : Prop :=
  ∀ key, σ key ≠ none → ∃ part path d definition, ∃ x : Usize, ∃ parameter,
    PartOf p request part path d ∧ p.definitions.val[d.val]? = some definition ∧
    definition.parameters.val[x.val]? = some parameter ∧
    key = path ++ [.label parameter.label.val] ∧ givenIn request part x ≠ none

/-- An accepted program, that names applications once, is accepted with the types it is written with. -/
def AcceptedMeans : Prop := ∀ p rk limits plan P S,
  planning.plan p rk limits = ok (.Accepted plan) → WrittenProgram p P →
  NamedOnce P → WrittenSignature p S → Meaning.Accepted P S

/-- The applications of a definition, or of the root, with one name are one application. -/
def NamesMean : Prop := ∀ p rk limits plan P,
  planning.plan p rk limits = ok (.Accepted plan) → WrittenProgram p P →
  ∀ d f f' n arguments arguments' providers providers',
  Meaning.Applies P d f n arguments providers → Meaning.Applies P d f' n arguments' providers' →
  f = f' ∧ arguments = arguments' ∧ providers = providers'

/-- An accepted request, of a program that uses the applications it lists, and with no more keys than are
given, has the shapes of the types. -/
def RequestTypes : Prop := ∀ p rk limits plan request P S σ,
  planning.plan p rk limits = ok (.Accepted plan) →
  evaluation.intake.intake plan request = ok (.Accepted ⟨plan, request⟩) →
  WrittenProgram p P → WrittenRequest p request σ → WrittenSignature p S →
  ApplicationsUsed p P → OnlyGiven p request σ → Meaning.RequestTyped P S σ

end Lemma.Specification
