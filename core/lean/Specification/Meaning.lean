module
public import Mathlib.Algebra.Order.Ring.Rat
public import Mathlib.Data.Rat.Floor
public import Mathlib.Algebra.BigOperators.Intervals
public import Mathlib.Data.Rat.Lemmas
public import Mathlib.Data.Set.Basic
public import Mathlib.Data.Finsupp.Basic
public import Mathlib.Data.Finset.Sort
public import Mathlib.Order.Prod.Lex.Basic
public import Mathlib.NumberTheory.Real.Irrational
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Inverse
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Arctan
public import Mathlib.Analysis.SpecialFunctions.Pow.Real

/-! What a Lemma program means (`CORE.md` 3, 5 and 7), in mathematics of its own.

Nothing here knows how a program is stored or evaluated. A program is a tree, a value is a value, and
the rules say which outcome a term has. They compute nothing.

So far: booleans, numbers, ratios, measures with their units and owners, texts, dates, times, ranges, indices, parameters with their predicates, results, primitives on these, `and`, `or`, `choose`, vetoes and `is_veto`, applications, instances and projections,
implicit parameters and providers, literal arguments, lists and their operators, rows, approximate functions. -/

@[expose] public section

namespace Lemma.Meaning

/-! ## Values and outcomes (3.1, 3.2) -/

/-- A part of a key (5.3): the label of a parameter, the name of an application, or a position; or
that the application is in a root binding term. -/
inductive Segment where
  | root
  | label (l : Nat)
  | application (n : Nat)
  | position (j : Nat)

/-- The key of a value that a request may give (5.3). -/
abbrev Key := List Segment

/-- What a veto says: why there is no value. -/
inductive Cause where
  | beyondExact
  | divisionByZero
  | stepNotPositive
  | scaleNotPositive
  | listEmpty
  | countNotWhole
  | noMatch
  | noOrdering
  | notMicroseconds
  | notMonths
  | dateOutOfRange
  | duplicateKey
  | emptyKey
  | outsideDomain
  | notDecided
  /-- A message that the program states. -/
  | program (message : Nat)

/-- What is wrong with a key that is waited for: nothing is given there, what is given has not the
shape of its parameter, or a predicate with a message refuses it. -/
inductive Lack where
  | missing
  | shape
  | refused (message : Nat)

/-- What a term waits for: keys, with what is wrong there. -/
abbrev Waits := Set (Key × Lack)

/-! ## Dates and times (3.4) -/

/-- A calendar day, in days from 0001-01-01, or an instant, in microseconds from 0001-01-01T00:00 in
its own offset. An offset is in minutes from UTC. -/
inductive Date where
  | day (day offset : Int)
  | instant (micros offset : Int)

/-- A time of day, in microseconds from midnight, with its offset in minutes. -/
structure Time where
  micros : Int
  offset : Int
deriving DecidableEq

def Date.offset : Date → Int
  | .day _ o => o
  | .instant _ o => o

/-- The same day or time in another offset. -/
def Date.at : Date → Int → Date
  | .day d _, o => .day d o
  | .instant m _, o => .instant m o

/-- As it is written with its offset, or placed in one. -/
def Date.placed (d : Date) (written : Bool) (offset : Int) : Date :=
  if written then d else d.at offset

def Time.placed (t : Time) (written : Bool) (offset : Int) : Time :=
  if written then t else ⟨t.micros, offset⟩

/-- The microseconds of a day. -/
def dayMicros : Int := 86400000000

/-- The microseconds from 0001-01-01T00:00 to a date, in its offset: to the start of a day. -/
def Date.wall : Date → Int
  | .day d _ => d * dayMicros
  | .instant m _ => m

/-- The instant of a date, by which dates are ordered: its microseconds in UTC. -/
def Date.point (d : Date) : Int := d.wall - d.offset * 60000000

/-- Where a time stands (3.4): its microseconds less its offset. -/
def Time.point (t : Time) : Int := t.micros - t.offset * 60000000

/-- The number of the day a date is in, in its offset. -/
def Date.dayOf (d : Date) : Int := d.wall / dayMicros

/-- The time of day of a date, in microseconds. -/
def Date.timeOf (d : Date) : Int := d.wall % dayMicros

/-- The days of the years 0001 to 9999. -/
def days : Int := 3652059

/-- A date is representable: of the years 0001 to 9999 in its offset. -/
def Date.Valid (d : Date) : Prop :=
  0 ≤ d.wall ∧ d.wall < days * dayMicros ∧ -1440 < d.offset ∧ d.offset < 1440

/-- A year has a leap day. -/
def IsLeap (year : Nat) : Prop := 4 ∣ year ∧ (¬ 100 ∣ year ∨ 400 ∣ year)

instance (year : Nat) : Decidable (IsLeap year) := by unfold IsLeap; infer_instance

def yearLength (year : Nat) : Nat := if IsLeap year then 366 else 365

def monthLength (year month : Nat) : Nat :=
  match month with
  | 2 => if IsLeap year then 29 else 28
  | 4 | 6 | 9 | 11 => 30
  | _ => 31

/-- A day of the calendar. -/
structure Civil where
  year : Nat
  month : Nat
  day : Nat

/-- A day that exists, in the years 0001 to 9999. -/
def Civil.Valid (c : Civil) : Prop :=
  (1 ≤ c.year ∧ c.year ≤ 9999) ∧ (1 ≤ c.month ∧ c.month ≤ 12) ∧
    (1 ≤ c.day ∧ c.day ≤ monthLength c.year c.month)

/-- The days from 0001-01-01 to a day: those of the years before its year, of the months of its year
before its month, and of its month before it. -/
def Civil.number (c : Civil) : Nat :=
  ∑ y ∈ Finset.Ico 1 c.year, yearLength y + ∑ m ∈ Finset.Ico 1 c.month, monthLength c.year m
    + (c.day - 1)

/-- A day moved by months: the same day of the month, or its last. -/
def Civil.plusMonths (c : Civil) (n : Int) : Civil :=
  let months := 12 * ((c.year : Int) - 1) + (c.month - 1) + n
  let year := (months / 12 + 1).toNat
  let month := (months % 12 + 1).toNat
  ⟨year, month, min c.day (monthLength year month)⟩

/-- A day as a date, in an offset. -/
def Civil.date (c : Civil) (offset : Int) : Date := .day c.number offset

open Classical in
/-- The day of the calendar that a date is in, in its offset. A date that is not representable is in
none, and has that of 0001-01-01. -/
noncomputable def Date.civil (d : Date) : Civil :=
  if h : ∃ c : Civil, c.Valid ∧ (c.number : Int) = d.dayOf then h.choose else ⟨1, 1, 1⟩

/-- The time of day of a date, with its offset. -/
def Date.time (d : Date) : Time := ⟨d.timeOf, d.offset⟩

/-- A date moved by microseconds: an instant, in its offset. -/
def Date.later (d : Date) (n : Int) : Date := .instant (d.wall + n) d.offset

/-- A date of another day of the calendar, with the time of day and the offset of a date. -/
def Date.on : Date → Civil → Date
  | .day _ o, c => .day c.number o
  | .instant m o, c => .instant (c.number * dayMicros + m % dayMicros) o

/-! ## Programs (5) -/

/-- The kinds of amounts. -/
inductive Amount where
  | number | ratio

inductive Operator where
  | add | subtract | multiply | divide | modulo
  | absolute | round | floor | ceiling
  | toNumber | toRatio
  | less | atMost | greater | atLeast | is
  | not
  /-- Two lists, one after the other. -/
  | append
  /-- The first elements of a list. -/
  | top
  | textLength
  | toTime
  /-- A range of two ends (7.12). -/
  | range
  | lower | upper
  /-- A value is in a range. -/
  | member
  | shiftDuration | shiftCalendar
  | spanDuration | spanCalendar
  | calendarYear | calendarMonth | calendarWeek
  /-- An index of one instance, by a key (7.10). -/
  | entry
  /-- The instance in an index whose key matches (7.10). -/
  | lookup
  | sqrt | sin | cos | tan | asin | acos | atan | log | exp | power

/-- An operator on the elements of a list, with a body (5.2). -/
inductive ListOperator where
  | map
  | filter
  | sort (descending : Bool)
  | find
  /-- `any` with `true` absorbing, `all` with `false`. -/
  | junction (absorbing : Bool)
  | sum (kind : Amount)
  | product (kind : Amount)
  /-- The entries of a list have distinct keys. -/
  | unique
  /-- The index of the entries of a list. -/
  | index

/-! ### Dimensions (3.3) -/

/-- A base dimension: `duration`, `calendar`, or a plain family that is not compound. -/
inductive BaseDimension where
  | duration
  | calendar
  | family (F : Nat)
deriving DecidableEq

/-- A dimension: whole exponents of base dimensions, of which finitely many are not zero. The empty
one is `0`. -/
abbrev Dimension := BaseDimension →₀ Int

/-- What a measure is of (5.2): a family, or the dimension of an intermediate. -/
inductive MeasureOf where
  | family (F : Nat)
  | dimension (d : Dimension)

/-- What the descriptor of a result says of the owner for a family (5.2): that of an operand, by its
position, that of a term, or none. -/
inductive Taken (ω : Type) where
  | operand (j : Nat)
  | named (term : ω)
  | several

/-- The term that a descriptor names. -/
def Taken.term {ω : Type} : Taken ω → Option ω
  | .named t => some t
  | _ => none

/-- A term (5.2). -/
inductive Term where
  | boolean (b : Bool)
  | number (q : ℚ)
  | ratio (q : ℚ)
  /-- The code points of a text. -/
  | text (points : List Nat)
  /-- A date, written with its offset or without. -/
  | date (d : Date) (written : Bool)
  /-- A time, written with its offset or without. -/
  | time (t : Time) (written : Bool)
  /-- The instant of the request. -/
  | instant
  /-- A read of a parameter. -/
  | parameter (x : Nat)
  /-- A read of a result. -/
  | result (r : Nat)
  /-- A read of a variable: what a predicate binds. -/
  | binder (k : Nat)
  | primitive (op : Operator) (operands : List Term)
  /-- `and` with `false` absorbing, `or` with `true`. -/
  | junction (absorbing : Bool) (operands : List Term)
  /-- The default, and the branches: a condition and a body each. -/
  | choose (default : Term) (branches : List (Term × Term))
  | veto (message : Nat)
  | isVeto (e : Term)
  /-- The instance of the frame. -/
  | self
  /-- A field of an instance, by its label. -/
  | project (e : Term) (label : Nat)
  /-- An application of a definition, with its name, the terms that bind parameters, and those that
  bind implicit parameters. A literal argument is a term of the definition that is applied (5.3). -/
  | apply (definition name : Nat) (arguments : List (Nat × Bool × Term)) (providers : List (Nat × Term))
  /-- A read of an implicit parameter. -/
  | implicit (g : Nat)
  | list (elements : List Term)
  /-- A list operator: its list, and its body, which has one variable more. -/
  | each (op : ListOperator) (list body : Term)
  /-- The last element of a list, or the first. -/
  | end (last : Bool) (list : Term)
  /-- A measure literal: a number in a unit of a family, with the terms of its owners, each for a
  family. -/
  | quantity (n : ℚ) (family unit : Nat) (owners : List (Nat × Term))
  /-- The magnitude of a measure in a unit of a family. -/
  | magnitude (e : Term) (family unit : Nat)
  /-- A primitive whose result is a measure, with what it says of its owners, each for a family. -/
  | measured (op : Operator) (operands : List Term) (into : MeasureOf)
      (owners : List (Nat × Taken Term))
  /-- A sum of measures of a family, with what it says of their owners: the list, and the body. -/
  | total (family : Nat) (owners : List (Nat × Taken Term)) (list body : Term)

/-- A predicate of a parameter: a condition on its value, and a message (4.4). -/
structure Predicate where
  condition : Term
  message : Nat

structure Parameter where
  label : Nat
  /-- Its type is of lists. -/
  list : Bool
  /-- The definition whose instances the rows of its request value are. -/
  rows : Option Nat
  /-- The family of the measures of its type, and the terms of the owners that a request value has,
  each for a family. -/
  measure : Option (Nat × List (Nat × Term))
  default : Option Term
  predicates : List Predicate

structure Result where
  label : Nat
  body : Term

/-- A definition, with the terms that bind implicit parameters for its instances. -/
structure Definition where
  parameters : List Parameter
  results : List Result
  providers : List (Nat × Term)

/-- The term that reads the field with a label: a parameter, or else a result. -/
def Definition.field (D : Definition) (label : Nat) : Option Term :=
  match D.parameters.findIdx? (·.label = label) with
  | some x => some (.parameter x)
  | none => (D.results.findIdx? (·.label = label)).map .result

/-- A factor of a compound unit (3.3): a unit, by its family and its number there, with an
exponent. -/
structure Factor where
  family : Nat
  unit : Nat
  exponent : Int

/-- 3.3: the unit of a factor is listed before a unit. -/
def Factor.Before (f : Factor) (family u : Nat) : Prop :=
  f.family < family ∨ f.family = family ∧ f.unit < u

instance (f : Factor) (family u : Nat) : Decidable (f.Before family u) := by
  unfold Factor.Before; infer_instance

/-- The scale of a unit (3.3): a literal, given by definitions, each by a term, or a coefficient
times the powers of other units. -/
inductive Scale where
  | literal (q : ℚ)
  | dynamic (declarers : List (Nat × Term))
  | compound (coefficient : ℚ) (factors : List Factor)

/-- What the working precision decides (8.3): of which functions, with which operands, the digits of
a result that is not rational. -/
abbrev Precision := Operator → ℚ → ℚ → Prop

/-- A program, with the scales of the units of every family, the root binding of every implicit
parameter, and the working precision it is evaluated with. -/
structure Program where
  definitions : List Definition
  families : List (List Scale)
  implicits : List Term
  root : Nat
  precision : Precision

/-! ## Keys of indices (3.1) -/

/-- A boolean, a text or a scalar. -/
inductive Scalar where
  | boolean (b : Bool)
  | number (q : ℚ)
  | ratio (q : ℚ)
  | text (points : List Nat)
  | date (d : Date)
  | time (t : Time)

/-- A part of a key of an index: a scalar, or a range of two. -/
inductive Part where
  | one (v : Scalar)
  | range (lower upper : Scalar)

/-! ## Values, instances and frames (3.1, 7.1) -/

mutual

inductive Value where
  | boolean (b : Bool)
  | number (q : ℚ)
  | ratio (q : ℚ)
  | instance (i : Instance)
  | list (elements : List Thunk)
  /-- A magnitude in the base of a family or of a dimension, and its owners, each for a family
  (3.1). -/
  | measure (magnitude : ℚ) (of : MeasureOf) (owners : List (Nat × Thunk))
  /-- The code points of a text. -/
  | text (points : List Nat)
  | date (d : Date)
  | time (t : Time)
  /-- From its lower end up to its upper end. -/
  | range (lower upper : Value)
  /-- Instances, with their keys. -/
  | index (entries : List (Instance × List Part))

/-- A value, or a term in a frame (7.1). -/
inductive Thunk where
  | ready (v : Value)
  | term (Φ : Frame) (t : Term)

/-- An instance, by how it is made: the root, by an application in a frame, or as a row of the
request value of a parameter of an instance. -/
inductive Instance where
  | root (definition : Nat)
  | applied (caller : Frame) (definition name : Nat) (arguments : List (Nat × Bool × Term))
    (providers : List (Nat × Term))
  | row (owner : Instance) (label position definition : Nat)

/-- A frame: that of the root binding terms, one of an instance, or one of the providers of an
instance; with what its variables are bound to, the outermost first. -/
inductive Frame where
  | root
  | mk (inst : Instance) (bound : List Thunk)
  | provider (inst : Instance) (bound : List Thunk)

end

def Frame.inst : Frame → Option Instance
  | .root => none
  | .mk i _ => some i
  | .provider i _ => some i

def Frame.bound : Frame → List Thunk
  | .root => []
  | .mk _ ρ => ρ
  | .provider _ ρ => ρ

/-- The frame with a variable more: that of an element of a list (7.10). -/
def Frame.extend : Frame → Thunk → Frame
  | .root, _ => .root
  | .mk i ρ, ℓ => .mk i (ρ ++ [ℓ])
  | .provider i ρ, ℓ => .provider i (ρ ++ [ℓ])

def Instance.definition : Instance → Nat
  | .root f => f
  | .applied _ f _ _ _ => f
  | .row _ _ _ f => f

/-- The path of an instance (5.3). -/
def Instance.path : Instance → Key
  | .root _ => []
  | .applied .root _ n _ _ => [.root, .application n]
  | .applied (.mk i _) _ n _ _ => i.path ++ [.application n]
  | .applied (.provider i _) _ n _ _ => i.path ++ [.application n]
  | .row i l j _ => i.path ++ [.label l, .position j]

/-- The path that the applications of a frame add their names to. -/
def Frame.path : Frame → Key
  | .root => [.root]
  | .mk i _ => i.path
  | .provider i _ => i.path

/-- The instance frame (7.1). -/
def Instance.frame (i : Instance) : Frame := .mk i []

/-- The term that binds a parameter of an instance, with its frame: that of the instance itself for
a literal argument (7.8). -/
def Instance.argument : Instance → Nat → Option (Frame × Term)
  | .root _, _ => none
  | .applied caller f n arguments providers, x =>
    (arguments.find? (·.1 = x)).map fun a =>
      (if a.2.1 then (Instance.applied caller f n arguments providers).frame else caller, a.2.2)
  | .row _ _ _ _, _ => none

/-- The definition of an instance. -/
def Program.definitionOf (P : Program) (i : Instance) : Option Definition :=
  P.definitions[i.definition]?

/-- The term by which the definition of an instance binds an implicit parameter. -/
def Program.provider (P : Program) (i : Instance) (g : Nat) : Option Term := do
  let D ← P.definitionOf i
  let b ← D.providers.find? (·.1 = g)
  b.2

/-- The binding of an implicit parameter that an instance receives: a term with its frame, or none
but the root binding (5.4). -/
def Instance.received (P : Program) : Instance → Nat → Option (Frame × Term)
  | .root _, _ => none
  | .applied caller _ _ _ providers, g =>
    match providers.find? (·.1 = g) with
    | some b => some (caller, b.2)
    | none =>
      match caller with
      | .root => none
      | .mk i _ =>
        match P.provider i g with
        | some e => some (.provider i [], e)
        | none => i.received P g
      | .provider i _ => i.received P g
  | .row i _ _ _, g =>
    match P.provider i g with
    | some e => some (.provider i [], e)
    | none => i.received P g

/-- The nearest binding of an implicit parameter in a frame (5.4, 7.1). -/
def Frame.binding (P : Program) : Frame → Nat → Option (Frame × Term)
  | .root, _ => none
  | .mk i _, g =>
    match P.provider i g with
    | some e => some (.provider i [], e)
    | none => i.received P g
  | .provider i _, g => i.received P g

/-- What a term has: a value, a veto, or neither while it waits for data (3.2). -/
inductive Outcome where
  | value (v : Value)
  | veto (m : Cause)
  | waits (N : Waits)

/-- There is no value. -/
def Outcome.NoValue (o : Outcome) : Prop := ∀ v, o ≠ .value v

/-- All that outcomes wait for. -/
def waited (os : List Outcome) : Waits := {n | ∃ N, .waits N ∈ os ∧ n ∈ N}

/-- What a request gives that is no list (7.2): a value, a number in a unit, a date or a time,
written with its offset or without, or a range of two ends, in either order. -/
inductive GivenItem where
  | value (v : Value)
  | magnitude (n : ℚ) (unit : Nat)
  | date (d : Date) (written : Bool)
  | time (t : Time) (written : Bool)
  | range (a b : GivenItem)

/-- What a request gives at a key (7.2): an item, a list of them, a number of rows, or what has not
the shape of the parameter. -/
inductive Given where
  | item (i : GivenItem)
  | list (items : List GivenItem)
  | rows (n : Nat)
  | invalid

/-- It is an item, or a list of them. -/
def Given.Items : Given → Prop
  | .item _ | .list _ => True
  | .rows _ | .invalid => False

/-- A request: its instant, with its offset, and what it gives at keys. -/
structure Request where
  instant : Date
  given : Key → Option Given

instance : CoeFun Request fun _ => Key → Option Given := ⟨Request.given⟩

/-- The rows of a parameter of an instance (7.8). Their positions start at one. -/
def Instance.rows (i : Instance) (label definition n : Nat) : List Thunk :=
  (List.range n).map fun j => .ready (.instance (.row i label (j + 1) definition))

/-! ## Primitives (8.2) -/

/-- The most bits of a numerator or a denominator. -/
def bits : Nat := 32768

def Fits (q : ℚ) : Prop := q.num.natAbs < 2 ^ bits ∧ q.den < 2 ^ bits

/-- An amount of a kind. -/
def amount : Amount → ℚ → Value
  | .number, q => .number q
  | .ratio, q => .ratio q

open Classical in
/-- An amount within the limit, or the veto beyond it. -/
noncomputable def exact (kind : Amount) (q : ℚ) : Outcome :=
  if Fits q then .value (amount kind q) else .veto .beyondExact

/-- A quotient, or the veto of a zero divisor. -/
noncomputable def divided (kind : Amount) (q divisor : ℚ) : Outcome :=
  if divisor = 0 then .veto .divisionByZero else exact kind q

/-- A whole multiple of a step, or the veto of a step that is not greater than zero. -/
noncomputable def stepped (kind : Amount) (round : ℚ → Int) (q step : ℚ) : Outcome :=
  if 0 < step then exact kind (round (q / step) * step) else .veto .stepNotPositive

/-- The nearest integer, an exact half away from zero. -/
def nearest (q : ℚ) : Int := if 0 ≤ q then ⌊q + 1 / 2⌋ else ⌈q - 1 / 2⌉

def holds (b : Prop) [Decidable b] : Outcome := .value (.boolean (decide b))

open Classical in
/-- The first elements, so many as a whole number of at least zero says (7.10). -/
noncomputable def first (ls : List Thunk) (q : ℚ) : Outcome :=
  if ∃ n : ℕ, q = n then .value (.list (ls.take q.num.toNat))
  else .veto .countNotWhole

/-- The operators on two amounts of one kind. -/
noncomputable def arithmetic (kind : Amount) : Operator → ℚ → ℚ → Option Outcome
  | .add, a, b => some (exact kind (a + b))
  | .subtract, a, b => some (exact kind (a - b))
  | .modulo, a, b => some (divided kind (a - b * ⌊a / b⌋) b)
  | .round, a, b => some (stepped kind nearest a b)
  | .floor, a, b => some (stepped kind Int.floor a b)
  | .ceiling, a, b => some (stepped kind Int.ceil a b)
  | .less, a, b => some (holds (a < b))
  | .atMost, a, b => some (holds (a ≤ b))
  | .greater, a, b => some (holds (b < a))
  | .atLeast, a, b => some (holds (b ≤ a))
  | .is, a, b => some (holds (a = b))
  | _, _, _ => none

/-- The operators on one amount. -/
noncomputable def single (kind : Amount) : Operator → ℚ → Option Outcome
  | .absolute, a => some (.value (amount kind |a|))
  | .round, a => some (stepped kind nearest a 1)
  | .floor, a => some (stepped kind Int.floor a 1)
  | .ceiling, a => some (stepped kind Int.ceil a 1)
  | _, _ => none

/-- The order of the bases of two values, where they have one (3.4, 8.1). -/
def order : Value → Value → Option Ordering
  | .number a, .number b => some (compare a b)
  | .ratio a, .ratio b => some (compare a b)
  | .measure a _ _, .measure b _ _ => some (compare a b)
  | .date a, .date b => some (compare a.point b.point)
  | .time a, .time b => if a.offset = b.offset then some (compare a.micros b.micros) else none
  | _, _ => none

/-- The operators on two values by their order. -/
def ordered : Operator → Option Ordering → Option Outcome
  | .less, some o => some (holds (o = .lt))
  | .atMost, some o => some (holds (o ≠ .gt))
  | .greater, some o => some (holds (o = .gt))
  | .atLeast, some o => some (holds (o ≠ .lt))
  | .is, some o => some (holds (o = .eq))
  | .less, none | .atMost, none | .greater, none | .atLeast, none | .is, none =>
    some (.veto .noOrdering)
  | _, _ => none

open Classical in
/-- A date that is representable, or the veto that it is not (8.4). -/
noncomputable def dated (d : Date) : Outcome :=
  if d.Valid then .value (.date d) else .veto .dateOutOfRange

open Classical in
/-- The range of two representable dates (8.4). -/
noncomputable def datedRange (a b : Date) : Outcome :=
  if a.Valid ∧ b.Valid then .value (.range (.date a) (.date b))
  else .veto .dateOutOfRange

open Classical in
/-- A date moved by seconds (8.4). -/
noncomputable def shiftDuration (d : Date) (q : ℚ) : Outcome :=
  if ∃ n : Int, q * 1000000 = n then dated (d.later (q * 1000000).num)
  else .veto .notMicroseconds

/-- The day of a date moved by months is in the calendar, and it is that of another date. -/
def Moved (d : Date) (n : Int) (s : Date) : Prop :=
  (d.civil.plusMonths n).Valid ∧ s = d.on (d.civil.plusMonths n)

open Classical in
/-- A date moved by months (8.4). -/
noncomputable def shiftCalendar (d : Date) (q : ℚ) : Outcome :=
  if ∃ n : Int, q = n then
    if (d.civil.plusMonths q.num).Valid then .value (.date (d.on (d.civil.plusMonths q.num)))
    else .veto .dateOutOfRange
  else .veto .notMonths

/-- The seconds from one date to another (8.4). -/
def spanDuration (a b : Date) : ℚ := ((b.point - a.point : Int) : ℚ) / 1000000

/-- The seconds from where one time stands to where another stands (8.4). -/
def spanTime (a b : Time) : ℚ := ((b.point - a.point : Int) : ℚ) / 1000000

/-- The greatest number of months by which a date moves to one that is not after another (8.4). -/
def IsSpan (a b : Date) (n : Int) : Prop :=
  (∃ s, Moved a n s ∧ s.point ≤ b.point) ∧ ∀ m s, Moved a m s → s.point ≤ b.point → m ≤ n

open Classical in
noncomputable def spanCalendar (a b : Date) : Option ℚ :=
  if h : ∃ n, IsSpan a b n then some h.choose else none

/-- The range of the days of the calendar year that a date is in, of its month, and of its week,
which starts on a Monday, as 0001-01-01 did (8.4). -/
noncomputable def calendarYear (d : Date) : Outcome :=
  datedRange (Civil.date ⟨d.civil.year, 1, 1⟩ d.offset)
    (Civil.date ⟨d.civil.year + 1, 1, 1⟩ d.offset)

noncomputable def calendarMonth (d : Date) : Outcome :=
  datedRange (Civil.date ⟨d.civil.year, d.civil.month, 1⟩ d.offset)
    ((Civil.plusMonths ⟨d.civil.year, d.civil.month, 1⟩ 1).date d.offset)

noncomputable def calendarWeek (d : Date) : Outcome :=
  datedRange (.day (d.dayOf - d.dayOf % 7) d.offset) (.day (d.dayOf - d.dayOf % 7 + 7) d.offset)

/-- The range of two ends, the lower first (7.12). -/
def ranged (a b : Value) : Outcome :=
  match order a b with
  | none => .veto .noOrdering
  | some .gt => .value (.range b a)
  | some _ => .value (.range a b)

/-- The operators on texts, dates, times and ranges (7.12, 8.2, 8.4). -/
noncomputable def applyDates : Operator → List Value → Option Outcome
  | .textLength, [.text t] => some (.value (.number t.length))
  | .is, [.text a, .text b] => some (holds (a = b))
  | .toTime, [.date d] => some (.value (.time d.time))
  | .calendarYear, [.date d] => some (calendarYear d)
  | .calendarMonth, [.date d] => some (calendarMonth d)
  | .calendarWeek, [.date d] => some (calendarWeek d)
  | .shiftDuration, [.date d, .number q] => some (shiftDuration d q)
  | .shiftCalendar, [.date d, .number q] => some (shiftCalendar d q)
  | .spanDuration, [.range (.date a) (.date b)] => some (.value (.number (spanDuration a b)))
  | .spanDuration, [.range (.time a) (.time b)] => some (.value (.number (spanTime a b)))
  | .spanCalendar, [.range (.date a) (.date b)] =>
    (spanCalendar a b).map fun q => .value (.number q)
  | .lower, [.range a _] => some (.value a)
  | .upper, [.range _ b] => some (.value b)
  | .is, [.time a, .time b] => some (holds (a = b))
  | .range, [a, b] => some (ranged a b)
  | .member, [a, .range lo hi] => some (match order lo a, order hi a with
      | some l, some h => holds (l ≠ .gt ∧ h = .gt)
      | _, _ => .veto .noOrdering)
  | op, [.date a, .date b] => ordered op (order (.date a) (.date b))
  | op, [.time a, .time b] => ordered op (order (.time a) (.time b))
  | _, _ => none

/-- The other operators; none where one has no meaning. A product keeps the kind of the
factor that is not a ratio, and a quotient that of its numerator. -/
noncomputable def applyPlain : Operator → List Value → Option Outcome
  | .multiply, [.number a, .number b] => some (exact .number (a * b))
  | .multiply, [.number a, .ratio b] => some (exact .number (a * b))
  | .multiply, [.ratio a, .number b] => some (exact .number (a * b))
  | .multiply, [.ratio a, .ratio b] => some (exact .ratio (a * b))
  | .divide, [.number a, .number b] => some (divided .number (a / b) b)
  | .divide, [.number a, .ratio b] => some (divided .number (a / b) b)
  | .divide, [.ratio a, .number b] => some (divided .ratio (a / b) b)
  | .divide, [.ratio a, .ratio b] => some (divided .ratio (a / b) b)
  | .toNumber, [.ratio a] => some (.value (.number a))
  | .toRatio, [.number a] => some (.value (.ratio a))
  | .is, [.boolean a, .boolean b] => some (holds (a = b))
  | .not, [.boolean b] => some (.value (.boolean !b))
  | .append, [.list a, .list b] => some (.value (.list (a ++ b)))
  | .top, [.list ls, .number q] => some (first ls q)
  | op, [.number a, .number b] => arithmetic .number op a b
  | op, [.ratio a, .ratio b] => arithmetic .ratio op a b
  | op, [.number a] => single .number op a
  | op, [.ratio a] => single .ratio op a
  | _, _ => none

/-! ### Indices (7.10) -/

/-- The scalar that the base of a value is, where it is one. -/
def scalar : Value → Option Scalar
  | .boolean b => some (.boolean b)
  | .number q => some (.number q)
  | .ratio q => some (.ratio q)
  | .text s => some (.text s)
  | .date d => some (.date d)
  | .time t => some (.time t)
  | .measure q _ _ => some (.number q)
  | _ => none

/-- The order of two scalars, where they have one (8.1). -/
def Scalar.order : Scalar → Scalar → Option Ordering
  | .number a, .number b => some (compare a b)
  | .ratio a, .ratio b => some (compare a b)
  | .date a, .date b => some (compare a.point b.point)
  | .time a, .time b => if a.offset = b.offset then some (compare a.micros b.micros) else none
  | _, _ => none

/-- Two scalars are of one kind. -/
def Scalar.Alike : Scalar → Scalar → Prop
  | .boolean _, .boolean _ | .number _, .number _ | .ratio _, .ratio _ => True
  | .text _, .text _ | .date _, .date _ | .time _, .time _ => True
  | _, _ => False

/-- Two scalars are equal (8.1): dates when they are one instant. -/
def Scalar.Equal : Scalar → Scalar → Prop
  | .date a, .date b => a.point = b.point
  | a, b => a = b

/-- A value as a part of a key: its base, or the range of those of its ends. -/
def part : Value → Option Part
  | .range a b => do some (.range (← scalar a) (← scalar b))
  | v => (scalar v).map .one

/-- A part of a key matches a scalar: a range when it contains it, and any other when it is equal to
it. -/
def Part.Matches : Part → Scalar → Prop
  | .one a, v => a.Equal v
  | .range a b, v => ∃ l, a.order v = some l ∧ l ≠ .gt ∧ b.order v = some .gt

/-- Two parts of keys have an ordering: their ranges do. -/
def Part.Comparable : Part → Part → Prop
  | .range a _, .range b _ => a.order b ≠ none
  | .range a _, .one b => a.order b ≠ none
  | .one _, .range _ _ => False
  | .one a, .one b => a.Alike b

/-- A key matches values when every part matches its value. -/
def Matches (key : List Part) (vs : List Scalar) : Prop := List.Forall₂ Part.Matches key vs

/-- Two keys conflict when there are values that match both. -/
def Conflict (a b : List Part) : Prop := ∃ vs, Matches a vs ∧ Matches b vs

/-- Two keys have an ordering. -/
def Comparable (a b : List Part) : Prop := ∀ x ∈ a.zip b, x.1.Comparable x.2

/-- A part of a key contains no value. -/
def Part.Empty : Part → Prop
  | .range a b => a.order b = some .eq
  | .one _ => False

open Classical in
/-- The index of one instance, with its key. -/
noncomputable def entryOut (i : Instance) (key : List Part) : Outcome :=
  if ∃ x ∈ key, x.Empty then .veto .emptyKey else .value (.index [(i, key)])

/-- The entries of an index. -/
def entries : Value → List (Instance × List Part)
  | .index es => es
  | _ => []

/-- Every two entries have keys with an ordering. -/
def Sortable (es : List (Instance × List Part)) : Prop :=
  ∀ a ∈ es, ∀ b ∈ es, Comparable a.2 b.2

/-- No two entries have keys that conflict. -/
def Distinct (es : List (Instance × List Part)) : Prop :=
  es.Pairwise fun a b => ¬ Conflict a.2 b.2

open Classical in
/-- Whether the entries of indices are distinct. -/
noncomputable def uniqueOut (vs : List Value) : Outcome :=
  if Sortable (vs.flatMap entries) then holds (Distinct (vs.flatMap entries))
  else .veto .noOrdering

open Classical in
/-- The entries of indices as one index. -/
noncomputable def indexOut (vs : List Value) : Outcome :=
  if Sortable (vs.flatMap entries) then
    if Distinct (vs.flatMap entries) then .value (.index (vs.flatMap entries))
    else .veto .duplicateKey
  else .veto .noOrdering

open Classical in
/-- The instance in an index whose key matches values. -/
noncomputable def lookupOut (es : List (Instance × List Part)) (key : List Part) : Outcome :=
  if ∀ e ∈ es, Comparable e.2 key then
    match es.find? fun e => ∃ vs, key = vs.map .one ∧ Matches e.2 vs with
    | some e => .value (.instance e.1)
    | none => .veto .noMatch
  else .veto .noOrdering

/-- `entry` and `lookup`. -/
noncomputable def applyIndex : Operator → List Value → Option Outcome
  | .entry, .instance i :: vs => (vs.mapM part).map (entryOut i)
  | .lookup, .index es :: vs => (vs.mapM part).map (lookupOut es)
  | _, _ => none

/-! ### Approximate functions (8.3) -/

/-- The real power (8.3): for a base below zero the real root, `(-1)^p * |x|^y` with `p` the
numerator of the exponent in lowest terms. -/
noncomputable def realPower (x y : ℚ) : ℝ :=
  if x < 0 then (-1) ^ y.num * |(x : ℝ)| ^ (y : ℝ) else (x : ℝ) ^ (y : ℝ)

/-- The real value of a function. One of one operand has no second. -/
noncomputable def realOf : Operator → ℚ → ℚ → ℝ
  | .sqrt, x, _ => √(x : ℝ)
  | .sin, x, _ => Real.sin x
  | .cos, x, _ => Real.cos x
  | .tan, x, _ => Real.tan x
  | .asin, x, _ => Real.arcsin x
  | .acos, x, _ => Real.arccos x
  | .atan, x, _ => Real.arctan x
  | .log, x, _ => Real.log x
  | .exp, x, _ => Real.exp x
  | _, x, y => realPower x y

/-- The operands of a function that are in its domain. -/
def InDomain : Operator → ℚ → ℚ → Prop
  | .sqrt, x, _ => 0 ≤ x
  | .asin, x, _ | .acos, x, _ => -1 ≤ x ∧ x ≤ 1
  | .log, x, _ => 0 < x
  | .power, x, y => ¬ (x < 0 ∧ Even y.den)
  | _, _, _ => True

/-- The multiple of `10^-28` nearest to a real number. -/
noncomputable def rounded (f : ℝ) : ℚ := (round (f * 10 ^ 28) : ℚ) / 10 ^ 28

open Classical in
/-- An approximate function, with its results of a kind. -/
noncomputable def approximate (δ : Precision) (kind : Amount) (op : Operator) (x y : ℚ) : Outcome :=
  if op = .power ∧ x = 0 ∧ y < 0 then .veto .divisionByZero
  else if InDomain op x y then
    if h : ∃ q : ℚ, (q : ℝ) = realOf op x y then exact kind h.choose
    else if δ op x y then exact kind (rounded (realOf op x y))
    else .veto .notDecided
  else .veto .outsideDomain

/-- The approximate functions. -/
noncomputable def applyApproximate (δ : Precision) : Operator → List Value → Option Outcome
  | .power, [.number a, .number b] => some (approximate δ .number .power a b)
  | .power, [.number a, .ratio b] => some (approximate δ .number .power a b)
  | .power, [.ratio a, .number b] => some (approximate δ .ratio .power a b)
  | .power, [.ratio a, .ratio b] => some (approximate δ .ratio .power a b)
  | .sqrt, [.number a] => some (approximate δ .number .sqrt a 0)
  | .sin, [.number a] => some (approximate δ .number .sin a 0)
  | .cos, [.number a] => some (approximate δ .number .cos a 0)
  | .tan, [.number a] => some (approximate δ .number .tan a 0)
  | .asin, [.number a] => some (approximate δ .number .asin a 0)
  | .acos, [.number a] => some (approximate δ .number .acos a 0)
  | .atan, [.number a] => some (approximate δ .number .atan a 0)
  | .log, [.number a] => some (approximate δ .number .log a 0)
  | .exp, [.number a] => some (approximate δ .number .exp a 0)
  | _, _ => none

/-- Nothing but a real number within `10^-100` of the middle of two multiples of `10^-28`, in such
multiples, or a tangent where the cosine is below `10^-76`, is not decided. -/
def Faithful (δ : Precision) : Prop := ∀ op x y, InDomain op x y →
  (¬ ∃ m : ℤ, |realOf op x y * 10 ^ 28 - (m + 1 / 2)| < 1 / 10 ^ 100) →
  (op = .tan → 1 / 10 ^ 76 ≤ |Real.cos x|) → δ op x y

/-- A primitive applied to values; none where it has no meaning. -/
noncomputable def apply (δ : Precision) (op : Operator) (vs : List Value) : Option Outcome :=
  ((applyApproximate δ op vs).or ((applyDates op vs).or (applyPlain op vs))).or (applyIndex op vs)

/-! ## Measures (3.3, 7.11) -/

/-- The base of a value, which the primitives read (3.1). -/
def base : Value → Value
  | .measure q _ _ => .number q
  | v => v

/-- A primitive applied to the bases of values. The ends of a range keep their owners (7.12). -/
noncomputable def applied (δ : Precision) : Operator → List Value → Option Outcome
  | .range, vs => apply δ .range vs
  | .member, vs => apply δ .member vs
  | op, vs => apply δ op (vs.map base)

/-- The scale of a unit of a family. -/
def Program.unit (P : Program) (family u : Nat) : Option Scale := do
  let scales ← P.families[family]?
  scales[u]?

/-! ### Expansions (3.3) -/

/-- The expansion of a unit: a coefficient, and the exponents of dynamic units, each by its family
and its number there, in the ascending order of these. -/
structure Expansion where
  coefficient : ℚ
  powers : Lex (Nat × Nat) →₀ Int

/-- An expansion times a power of another. -/
noncomputable def Expansion.times (e x : Expansion) (n : Int) : Expansion :=
  ⟨e.coefficient * x.coefficient ^ n, e.powers + n • x.powers⟩

/-- The dynamic units of an expansion, ascending, each with its exponent, which is not zero. -/
noncomputable def Expansion.factors (e : Expansion) : List ((Nat × Nat) × Int) :=
  (e.powers.support.sort (· ≤ ·)).map fun x => (ofLex x, e.powers x)

/-- The expansion of a unit of a family. The factors of a compound unit are units listed before it;
one that is not, counts for nothing. Where there is no unit the coefficient is zero. -/
noncomputable def Program.expansion (P : Program) (family u : Nat) : Expansion :=
  match P.unit family u with
  | none => ⟨0, 0⟩
  | some (.literal q) => ⟨q, 0⟩
  | some (.dynamic _) => ⟨1, Finsupp.single (toLex (family, u)) 1⟩
  | some (.compound q factors) =>
    factors.foldl (fun e f =>
      if _ : f.Before family u then
        e.times (P.expansion f.family f.unit) f.exponent
      else e) ⟨q, 0⟩
termination_by (family, u)
decreasing_by
  rcases ‹f.Before family u› with h | ⟨h, h'⟩
  · exact Prod.Lex.left _ _ h
  · rw [h]
    exact Prod.Lex.right _ h'

/-- The sizing families of a unit: those of the dynamic units in its expansion. -/
noncomputable def Program.sizes (P : Program) (family u : Nat) : Finset Nat :=
  (P.expansion family u).powers.support.image fun x => (ofLex x).1

/-- The sizing families of all units of a family. -/
noncomputable def Program.reach (P : Program) (family : Nat) : Finset Nat :=
  (Finset.range (P.families[family]?.getD []).length).biUnion (P.sizes family)

/-- The dynamic units of a family `G` in the expansions of some units of a family. -/
noncomputable def Program.dyn (P : Program) (family : Nat) (units : Finset Nat) (G : Nat) :
    Finset Nat :=
  units.biUnion fun u =>
    ((P.expansion family u).powers.support.filter fun x => (ofLex x).1 = G).image
      fun x => (ofLex x).2

/-! ### Owners and scales (7.11) -/

/-- The owner for a family among owners: of a value, or the terms that name them. -/
def ownerOf {α : Type} (owners : List (Nat × α)) (G : Nat) : Option α :=
  (owners.find? (·.1 = G)).map (·.2)

/-- The owner of a value for a family. -/
def Value.owner : Value → Nat → Option Thunk
  | .measure _ _ W, G => ownerOf W G
  | _, _ => none

/-- The owners that terms name in a frame. Naming reads nothing. -/
def Frame.named (Φ : Frame) (ω : List (Nat × Term)) : List (Nat × Thunk) :=
  ω.map fun x => (x.1, .term Φ x.2)

/-- The owners of a result, from its descriptor and the values of its operands, in a frame: for each
family that of an operand, or the one that a term names, and none where it says none. There are none
where an operand that it names has no owner for the family. -/
def Frame.taken (Φ : Frame) (vs : List Value) :
    List (Nat × Taken Term) → Option (List (Nat × Thunk))
  | [] => some []
  | (G, .operand j) :: η => do
    let ℓ ← vs[j]?.bind (·.owner G)
    let W ← Φ.taken vs η
    some ((G, ℓ) :: W)
  | (G, .named ω) :: η => (Φ.taken vs η).map ((G, .term Φ ω) :: ·)
  | (_, .several) :: η => Φ.taken vs η

/-- The sizing families of some units of a family, each once, ascending. -/
noncomputable def Program.sizing (P : Program) (family : Nat) (units : List Nat) : List Nat :=
  (units.toFinset.biUnion (P.sizes family)).sort (· ≤ ·)

/-- The dynamic units in the expansions of some units, each once, in the order in which the units
are named and their expansions list them. -/
noncomputable def Program.dynamics (P : Program) (family : Nat) (units : List Nat) :
    List (Nat × Nat) :=
  (units.flatMap fun u => (P.expansion family u).factors.map (·.1)).foldl
    (fun all x => if x ∈ all then all else all ++ [x]) []

/-- The term that gives a dynamic unit its scale for an owner, in the instance frame of the owner.
-/
def Program.scaleTerm (P : Program) (x : Nat × Nat) (owner : Instance) : Option (Frame × Term) :=
  match P.unit x.1 x.2 with
  | some (.dynamic declarers) =>
    (declarers.find? (·.1 = owner.definition)).map fun d => (owner.frame, d.2)
  | _ => none

/-- The terms that give dynamic units their scales, each for the owner of its family; none where one
has no owner or no term. -/
def Program.scaleTerms (P : Program) (units : List (Nat × Nat)) (owner : Nat → Option Instance) :
    Option (List (Frame × Term)) :=
  units.mapM fun x => (owner x.1).bind (P.scaleTerm x)

/-- The instance that is the owner for a family, of families and their instances. -/
def instanceFor (families : List Nat) (instances : List Instance) (G : Nat) : Option Instance :=
  ((families.zip instances).find? (·.1 = G)).map (·.2)

open Classical in
/-- A coefficient times the powers of scales, in order, each power and each product within the
limit, as the primitives `pow` and `mul` have them. -/
noncomputable def powered : ℚ → List (ℚ × Int) → Except Cause ℚ
  | s, [] => .ok s
  | s, (x, n) :: rest =>
    if Fits (x ^ n) ∧ Fits (s * x ^ n) then powered (s * x ^ n) rest else .error .beyondExact

open Classical in
/-- The scale of a unit of a family, from the values of the scale terms of dynamic units: the veto
of a scale that is not greater than zero, or the coefficient of the expansion times their powers.
Where there is no value of a dynamic unit it is zero, which is no scale. -/
noncomputable def Program.scale (P : Program) (family : Nat) (units : List (Nat × Nat))
    (values : List Value) (u : Nat) : Except Cause ℚ :=
  match (P.expansion family u).factors.mapM fun f =>
      ((units.zip values).find? (·.1 = f.1)).bind fun v =>
        match v.2 with
        | .number q => some (q, f.2)
        | _ => none with
  | none => .ok 0
  | some scales =>
    if ∀ s ∈ scales, 0 < s.1 then powered (P.expansion family u).coefficient scales
    else .error .scaleNotPositive

/-- What depends on a scale: its veto, or what the number gives. -/
def onScale : Except Cause ℚ → (ℚ → Outcome) → Outcome
  | .ok s, f => f s
  | .error m, _ => .veto m

open Classical in
/-- A number in a unit of a scale. -/
noncomputable def inUnit (of : MeasureOf) (owners : List (Nat × Thunk)) (n scale : ℚ) : Outcome :=
  if 0 < scale then
    if Fits (n * scale) then .value (.measure (n * scale) of owners)
    else .veto .beyondExact
  else .veto .scaleNotPositive

open Classical in
/-- The magnitude of a measure in a unit of a scale. -/
noncomputable def magnitudeIn (q scale : ℚ) : Outcome :=
  if 0 < scale then
    if Fits (q / scale) then .value (.number (q / scale))
    else .veto .beyondExact
  else .veto .scaleNotPositive

/-- A number as a measure; none where it is no number. -/
def measured (of : MeasureOf) (owners : List (Nat × Thunk)) : Option Outcome → Option Outcome
  | some (.value (.number q)) => some (.value (.measure q of owners))
  | some (.veto m) => some (.veto m)
  | _ => none

/-- A primitive whose result is a measure: its number, with the owners of the descriptor. -/
noncomputable def wrapped (δ : Precision) (Φ : Frame) (op : Operator) (into : MeasureOf)
    (η : List (Nat × Taken Term)) (vs : List Value) : Option Outcome :=
  (Φ.taken vs η).bind fun W => measured into W (applied δ op vs)

/-- The units that a request value that is no list is in. -/
def GivenItem.units : GivenItem → List Nat
  | .magnitude _ u => [u]
  | .range a b => a.units ++ b.units
  | _ => []

/-- The units that a request value is in. -/
def Given.units : Given → List Nat
  | .item i => i.units
  | .list items => items.flatMap GivenItem.units
  | .rows _ => []
  | .invalid => []

/-- 7.8: the range of two ends, or the first outcome that is no value. -/
def rangeOut : Outcome → Outcome → Outcome
  | .value a, .value b => ranged a b
  | .value _, o => o
  | o, _ => o

/-- 7.8: a request value that is no list, in a request with an offset, with the scales of units. -/
noncomputable def itemOut (offset : Int) (family : Nat) (owners : List (Nat × Thunk))
    (scale : Nat → Except Cause ℚ) : GivenItem → Outcome
  | .value v => .value v
  | .magnitude n u => onScale (scale u) (inUnit (.family family) owners n)
  | .date d written => .value (.date (d.placed written offset))
  | .time t written => .value (.time (t.placed written offset))
  | .range a b =>
    rangeOut (itemOut offset family owners scale a) (itemOut offset family owners scale b)

/-- The first outcome that is no value, or the list of the values. -/
def listOf : List Outcome → Outcome
  | [] => .value (.list [])
  | .veto m :: _ => .veto m
  | .waits N :: _ => .waits N
  | .value v :: os =>
    match listOf os with
    | .value (.list ls) => .value (.list (.ready v :: ls))
    | o => o

/-- 7.8: a request value, with the scales of units; none for rows and for what has not the
shape. -/
noncomputable def givenOut (offset : Int) (family : Nat) (owners : List (Nat × Thunk))
    (scale : Nat → Except Cause ℚ) : Given → Option Outcome
  | .item i => some (itemOut offset family owners scale i)
  | .list items => some (listOf (items.map (itemOut offset family owners scale)))
  | .rows _ => none
  | .invalid => none

/-- 7.10: an element among sorted ones, after those with an equal key. -/
def insert (descending : Bool) (x : Value × Thunk) : List (Value × Thunk) → List (Value × Thunk)
  | [] => [x]
  | y :: ys =>
    if order x.1 y.1 = some (if descending then .gt else .lt) then x :: y :: ys
    else y :: insert descending x ys

open Classical in
/-- 7.10: the elements sorted by their keys, those with equal keys in their order. -/
noncomputable def sorted (descending : Bool) (ls : List Thunk) (keys : List Value) : Outcome :=
  if ∃ a ∈ keys, ∃ b ∈ keys, order a b = none then .veto .noOrdering
  else .value (.list (((keys.zip ls).foldl (fun s x => insert descending x s) []).map (·.2)))

/-- 7.10: the elements whose condition is true. -/
def kept (ls : List Thunk) : List Value → List Thunk
  | [] => []
  | .boolean true :: vs => ls.take 1 ++ kept (ls.drop 1) vs
  | _ :: vs => kept (ls.drop 1) vs

/-- 7.10: a left fold of a primitive. -/
noncomputable def fold (δ : Precision) (op : Operator) : Value → List Value → Option Outcome
  | a, [] => some (.value a)
  | a, v :: vs => match apply δ op [a, v] with
    | some (.value b) => fold δ op b vs
    | o => o

/-- A sum of measures: the sum of the bases from zero, with the owners that the descriptor names. -/
noncomputable def summed (δ : Precision) (Φ : Frame) (family : Nat) (η : List (Nat × Taken Term))
    (vs : List Value) : Option Outcome :=
  (Φ.taken [] η).bind fun W =>
    measured (.family family) W (fold δ .add (.number 0) (vs.map base))

/-- 7.10: what an operator on lists is of the values of its bodies, when it is strict in them. -/
noncomputable def collect (δ : Precision) (op : ListOperator) (ls : List Thunk) (vs : List Value) :
    Option Outcome :=
  match op with
  | .filter => some (.value (.list (kept ls vs)))
  | .sort descending => some (sorted descending ls vs)
  | .sum kind => fold δ .add (amount kind 0) vs
  | .unique => some (uniqueOut vs)
  | .index => some (indexOut vs)
  | .product kind => if vs = [] then some (.veto .listEmpty) else
      fold δ .multiply (amount kind 1) vs
  | _ => none

/-- The outcome of a strict operator, from the outcomes it reads (7.4): the veto they stop at, or
what they wait for, or what the values give. -/
inductive Strict (f : List Value → Option Outcome) : List Outcome → Outcome → Prop
  | stop {os m} : os.getLast? = some (.veto m) → Strict f os (.veto m)
  | waits {os} : (∀ m, .veto m ∉ os) → (∃ N, .waits N ∈ os) → Strict f os (.waits (waited os))
  | value {vs o} : f vs = some o → Strict f (vs.map .value) o

/-- The outcome of `and` or `or`, from the outcomes it reads (7.5): the value that absorbs, or what
they wait for, or the first veto, or the other value. -/
inductive Junction (β : Bool) : List Outcome → Outcome → Prop
  | absorbed {os} : .value (.boolean β) ∈ os → Junction β os (.value (.boolean β))
  | waits {os} : .value (.boolean β) ∉ os → (∃ N, .waits N ∈ os) →
      Junction β os (.waits (waited os))
  | veto {os m before after} : .value (.boolean β) ∉ os → (∀ N, .waits N ∉ os) →
      os = before ++ .veto m :: after → (∀ o ∈ before, ∃ v, o = .value v) → Junction β os (.veto m)
  | all {os} : (∀ o ∈ os, o = .value (.boolean !β)) → Junction β os (.value (.boolean !β))

/-- The check of a predicate, from the outcome of its condition (7.8). -/
def check (refusal : Nat → Outcome) (message : Nat) : Outcome → Outcome
  | .value (.boolean false) => refusal message
  | o => o

/-- A predicate refuses what the request gives at a key: the parameter waits for it. -/
def ofData (key : Key) (message : Nat) : Outcome := .waits {(key, .refused message)}

/-- A predicate refuses any other value. -/
def ofProgram (message : Nat) : Outcome := .veto (.program message)

/-! ## Evaluation (7) -/

variable (P : Program) (σ : Request)

mutual

/-- In the frame, the term has the outcome. -/
inductive Evaluates : Frame → Term → Outcome → Prop
  | boolean {Φ b} : Evaluates Φ (.boolean b) (.value (.boolean b))
  | number {Φ q} : Evaluates Φ (.number q) (.value (.number q))
  | ratio {Φ q} : Evaluates Φ (.ratio q) (.value (.ratio q))
  | text {Φ s} : Evaluates Φ (.text s) (.value (.text s))
  /-- 7.9: without an offset, in that of the request. -/
  | date {Φ d written} :
      Evaluates Φ (.date d written) (.value (.date (d.placed written σ.instant.offset)))
  | time {Φ t written} :
      Evaluates Φ (.time t written) (.value (.time (t.placed written σ.instant.offset)))
  /-- 7.2: the instant of the request. -/
  | instant {Φ} : Evaluates Φ .instant (.value (.date σ.instant))
  | binder {Φ k ℓ o} : Φ.bound[k]? = some ℓ → Forces ℓ o → Evaluates Φ (.binder k) o
  /-- 7.8: a parameter has the outcome of what gives it, refined. -/
  | parameter {Φ i D x p refusal o o'} : Φ.inst = some i → P.definitionOf i = some D →
      D.parameters[x]? = some p → Gives i x p refusal o →
      Refines i refusal p.predicates o o' → Evaluates Φ (.parameter x) o'
  | result {Φ i D r q o} : Φ.inst = some i → P.definitionOf i = some D → D.results[r]? = some q →
      Evaluates i.frame q.body o → Evaluates Φ (.result r) o
  | primitive {Φ op es os o} : Walks (es.map fun e => (Φ, e)) os →
      Strict (applied P.precision op) os o →
      Evaluates Φ (.primitive op es) o
  | junction {Φ β es os o} : Joins β (es.map fun e => (Φ, e)) os → Junction β os o →
      Evaluates Φ (.junction β es) o
  | choose {Φ d bs o} : Chooses Φ bs.reverse d o → Evaluates Φ (.choose d bs) o
  | veto {Φ m} : Evaluates Φ (.veto m) (.veto (.program m))
  | isValue {Φ e v} : Evaluates Φ e (.value v) → Evaluates Φ (.isVeto e) (.value (.boolean false))
  | isVeto {Φ e m} : Evaluates Φ e (.veto m) → Evaluates Φ (.isVeto e) (.value (.boolean true))
  /-- 7.7: whether a term that waits is a veto, is not determined. -/
  | isWaits {Φ e N} : Evaluates Φ e (.waits N) → Evaluates Φ (.isVeto e) (.waits N)
  | self {Φ i} : Φ.inst = some i → Evaluates Φ .self (.value (.instance i))
  /-- 7.9: a field of an instance, in its instance frame. -/
  | project {Φ e label i D t o} : Evaluates Φ e (.value (.instance i)) →
      P.definitionOf i = some D → D.field label = some t → Evaluates i.frame t o →
      Evaluates Φ (.project e label) o
  /-- Without an instance, there is no field. -/
  | noInstance {Φ e label o} : Evaluates Φ e o → o.NoValue → Evaluates Φ (.project e label) o
  /-- 7.9: an application is an instance, whatever its arguments are. -/
  | apply {Φ f n arguments providers} : Evaluates Φ (.apply f n arguments providers)
      (.value (.instance (.applied Φ f n arguments providers)))
  /-- 5.4: the nearest binding. -/
  | implicit {Φ Φ' g t o} : Φ.binding P g = some (Φ', t) → Evaluates Φ' t o →
      Evaluates Φ (.implicit g) o
  /-- 7.2: the root binding. -/
  | rootBinding {Φ g t o} : Φ.binding P g = none → P.implicits[g]? = some t →
      Evaluates .root t o → Evaluates Φ (.implicit g) o
  /-- 7.10: the elements are not evaluated. -/
  | list {Φ es} : Evaluates Φ (.list es) (.value (.list (es.map fun e => .term Φ e)))
  /-- 7.10: without its list, an operator has no value. -/
  | noList {Φ op e b o} : Evaluates Φ e o → o.NoValue → Evaluates Φ (.each op e b) o
  /-- 7.10: no element is evaluated. -/
  | map {Φ e b ls} : Evaluates Φ e (.value (.list ls)) →
      Evaluates Φ (.each .map e b) (.value (.list (ls.map fun ℓ => .term (Φ.extend ℓ) b)))
  /-- 7.10: an operator that is strict in its bodies. -/
  | collect {Φ op e b ls os o} : op = .filter ∨ (∃ d, op = .sort d) ∨ (∃ k, op = .sum k) ∨
        (∃ k, op = .product k) ∨ op = .unique ∨ op = .index →
      Evaluates Φ e (.value (.list ls)) → Walks (ls.map fun ℓ => (Φ.extend ℓ, b)) os →
      Strict (collect P.precision op ls) os o → Evaluates Φ (.each op e b) o
  | find {Φ e b ls o} : Evaluates Φ e (.value (.list ls)) →
      Finds (ls.map fun ℓ => (Φ.extend ℓ, b, ℓ)) o → Evaluates Φ (.each .find e b) o
  /-- 7.5: `any` and `all`. -/
  | quantifier {Φ β e b ls os o} : Evaluates Φ e (.value (.list ls)) →
      Joins β (ls.map fun ℓ => (Φ.extend ℓ, b)) os → Junction β os o →
      Evaluates Φ (.each (.junction β) e b) o
  | noEnd {Φ last e o} : Evaluates Φ e o → o.NoValue → Evaluates Φ (.end last e) o
  | end {Φ last e ls ℓ o} : Evaluates Φ e (.value (.list ls)) →
      (if last then ls.getLast? else ls.head?) = some ℓ → Forces ℓ o → Evaluates Φ (.end last e) o
  | empty {Φ last e} : Evaluates Φ e (.value (.list [])) →
      Evaluates Φ (.end last e) (.veto .listEmpty)

  /-- 7.11: a number in a unit, with the owners that the literal names. -/
  | quantity {Φ n F u ω o} : Scaled F (Φ.named ω) [u]
        (fun scale => some (onScale (scale u) (inUnit (.family F) (Φ.named ω) n))) o →
      Evaluates Φ (.quantity n F u ω) o
  /-- 7.11: the magnitude of a measure in a unit, with the scale for the owners of the value. -/
  | magnitude {Φ e F u q X W o} : Evaluates Φ e (.value (.measure q X W)) →
      Scaled F W [u] (fun scale => some (onScale (scale u) (magnitudeIn q))) o →
      Evaluates Φ (.magnitude e F u) o
  | noMagnitude {Φ e F u o} : Evaluates Φ e o → o.NoValue → Evaluates Φ (.magnitude e F u) o
  /-- 7.11: a primitive whose result is a measure. Its owners are not read. -/
  | measured {Φ op es X η os o} : Walks (es.map fun e => (Φ, e)) os →
      Strict (wrapped P.precision Φ op X η) os o → Evaluates Φ (.measured op es X η) o
  /-- 7.10: a sum of measures. -/
  | total {Φ F η e b ls os o} : Evaluates Φ e (.value (.list ls)) →
      Walks (ls.map fun ℓ => (Φ.extend ℓ, b)) os → Strict (summed P.precision Φ F η) os o →
      Evaluates Φ (.total F η e b) o
  | noAddends {Φ F η e b o} : Evaluates Φ e o → o.NoValue → Evaluates Φ (.total F η e b) o

/-- 7.11: what depends on the scales of units of a family for owners. The owners of the sizing
families of the units are read first, and then the scale terms of the dynamic units in their
expansions. Units without dynamic units read nothing. -/
inductive Scaled : Nat → List (Nat × Thunk) → List Nat →
    ((Nat → Except Cause ℚ) → Option Outcome) → Outcome → Prop
  /-- An owner has no value. -/
  | unowned {F W us f ℓs os o} : (P.sizing F us).mapM (ownerOf W) = some ℓs → Forcings ℓs os →
      Strict (fun _ => none) os o → Scaled F W us f o
  | scales {F W us f ℓs ws ts os o} : (P.sizing F us).mapM (ownerOf W) = some ℓs →
      Forcings ℓs (ws.map fun w => .value (.instance w)) →
      P.scaleTerms (P.dynamics F us) (instanceFor (P.sizing F us) ws) = some ts → Walks ts os →
      Strict (fun vs => f (P.scale F (P.dynamics F us) vs)) os o → Scaled F W us f o

/-- 7.4: the outcomes that a strict operator reads of thunks, up to the first veto. -/
inductive Forcings : List Thunk → List Outcome → Prop
  | done : Forcings [] []
  | stops {ℓ ℓs m} : Forces ℓ (.veto m) → Forcings (ℓ :: ℓs) [.veto m]
  | goes {ℓ ℓs v os} : Forces ℓ (.value v) → Forcings ℓs os →
      Forcings (ℓ :: ℓs) (.value v :: os)
  | waits {ℓ ℓs N os} : Forces ℓ (.waits N) → Forcings ℓs os →
      Forcings (ℓ :: ℓs) (.waits N :: os)

/-- 7.1: a thunk has the outcome. -/
inductive Forces : Thunk → Outcome → Prop
  | ready {v} : Forces (.ready v) (.value v)
  | term {Φ t o} : Evaluates Φ t o → Forces (.term Φ t) o

/-- 7.10: the first element whose condition is true. -/
inductive Finds : List (Frame × Term × Thunk) → Outcome → Prop
  | nowhere : Finds [] (.veto .noMatch)
  | here {Φ c ℓ es o} : Evaluates Φ c (.value (.boolean true)) → Forces ℓ o →
      Finds ((Φ, c, ℓ) :: es) o
  | later {Φ c ℓ es o} : Evaluates Φ c (.value (.boolean false)) → Finds es o →
      Finds ((Φ, c, ℓ) :: es) o
  | stops {Φ c ℓ es o} : Evaluates Φ c o → o.NoValue → Finds ((Φ, c, ℓ) :: es) o

/-- 7.8: what gives a parameter of an instance its outcome, before its predicates, and the outcome
of a predicate that refuses it. -/
inductive Gives : Instance → Nat → Parameter → (Nat → Outcome) → Outcome → Prop
  /-- An argument. -/
  | argument {i x p caller t o} : i.argument x = some (caller, t) → Evaluates caller t o →
      Gives i x p ofProgram o
  /-- The request. -/
  | request {i x p g o} : i.argument x = none → σ (i.path ++ [.label p.label]) = some g →
      p.measure = none → g.units = [] →
      givenOut σ.instant.offset 0 [] (fun _ => .ok 0) g = some o →
      Gives i x p (ofData (i.path ++ [.label p.label])) o
  /-- The request, with measures: with one set of owners for the whole value. -/
  | measures {i x p g F ω o} : i.argument x = none → σ (i.path ++ [.label p.label]) = some g →
      g.Items → p.measure = some (F, ω) →
      Scaled F (i.frame.named ω) g.units
        (fun scale => givenOut σ.instant.offset F (i.frame.named ω) scale g) o →
      Gives i x p (ofData (i.path ++ [.label p.label])) o
  /-- The rows of the request. -/
  | rows {i x p n d} : i.argument x = none → σ (i.path ++ [.label p.label]) = some (.rows n) →
      p.rows = some d → p.measure = none →
      Gives i x p (ofData (i.path ++ [.label p.label])) (.value (.list (i.rows p.label d n)))
  /-- The request, with what has not the shape of the parameter. -/
  | invalid {i x p} : i.argument x = none → σ (i.path ++ [.label p.label]) = some .invalid →
      Gives i x p (ofData (i.path ++ [.label p.label]))
        (.waits {(i.path ++ [.label p.label], .shape)})
  /-- The default. -/
  | default {i x p t o} : i.argument x = none → σ (i.path ++ [.label p.label]) = none →
      p.default = some t → Evaluates i.frame t o → Gives i x p ofProgram o
  /-- Nothing, for a list. -/
  | noElements {i x p} : i.argument x = none → σ (i.path ++ [.label p.label]) = none →
      p.default = none → p.list = true → Gives i x p ofProgram (.value (.list []))
  /-- Nothing. -/
  | nothing {i x p} : i.argument x = none → σ (i.path ++ [.label p.label]) = none →
      p.default = none → p.list = false →
      Gives i x p ofProgram (.waits {(i.path ++ [.label p.label], .missing)})

/-- 7.8: an outcome, refined by predicates. -/
inductive Refines : Instance → (Nat → Outcome) → List Predicate → Outcome → Outcome → Prop
  | without {i f cs o} : o.NoValue → Refines i f cs o o
  | value {i f cs v os o} : Checks i f v cs os → Strict (fun _ => some (.value v)) os o →
      Refines i f cs (.value v) o

/-- 7.8: the checks of a value, as a strict operator reads its operands: up to the first veto. -/
inductive Checks : Instance → (Nat → Outcome) → Value → List Predicate → List Outcome → Prop
  | all {i f v} : Checks i f v [] []
  | fails {i f v c cs o m} : Evaluates (.mk i [.ready v]) c.condition o →
      check f c.message o = .veto m → Checks i f v (c :: cs) [.veto m]
  | holds {i f v c cs o w os} : Evaluates (.mk i [.ready v]) c.condition o →
      check f c.message o = .value w → Checks i f v cs os →
      Checks i f v (c :: cs) (.value w :: os)
  | waits {i f v c cs o N os} : Evaluates (.mk i [.ready v]) c.condition o →
      check f c.message o = .waits N → Checks i f v cs os →
      Checks i f v (c :: cs) (.waits N :: os)

/-- 7.4: the outcomes that a strict operator reads of terms, each in its frame, up to the first
veto. -/
inductive Walks : List (Frame × Term) → List Outcome → Prop
  | done : Walks [] []
  | stops {Φ e es m} : Evaluates Φ e (.veto m) → Walks ((Φ, e) :: es) [.veto m]
  | goes {Φ e es v os} : Evaluates Φ e (.value v) → Walks es os →
      Walks ((Φ, e) :: es) (.value v :: os)
  | waits {Φ e es N os} : Evaluates Φ e (.waits N) → Walks es os →
      Walks ((Φ, e) :: es) (.waits N :: os)

/-- 7.5: the outcomes that `and` or `or` reads of terms, each in its frame, up to the first that
absorbs. -/
inductive Joins : Bool → List (Frame × Term) → List Outcome → Prop
  | ended {β} : Joins β [] []
  | absorbs {β Φ e es} : Evaluates Φ e (.value (.boolean β)) →
      Joins β ((Φ, e) :: es) [.value (.boolean β)]
  | passes {β Φ e es os} : Evaluates Φ e (.value (.boolean !β)) → Joins β es os →
      Joins β ((Φ, e) :: es) (.value (.boolean !β) :: os)
  | without {β Φ e es o os} : Evaluates Φ e o → o.NoValue → Joins β es os →
      Joins β ((Φ, e) :: es) (o :: os)

/-- 7.6: a choice among branches, the first of these that is true, or a default. -/
inductive Chooses : Frame → List (Term × Term) → Term → Outcome → Prop
  | otherwise {Φ d o} : Evaluates Φ d o → Chooses Φ [] d o
  | yes {Φ c b bs d o} : Evaluates Φ c (.value (.boolean true)) → Evaluates Φ b o →
      Chooses Φ ((c, b) :: bs) d o
  | no {Φ c b bs d o} : Evaluates Φ c (.value (.boolean false)) → Chooses Φ bs d o →
      Chooses Φ ((c, b) :: bs) d o
  | stops {Φ c b bs d o} : Evaluates Φ c o → o.NoValue → Chooses Φ ((c, b) :: bs) d o

end

end Lemma.Meaning
