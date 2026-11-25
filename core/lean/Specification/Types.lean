module
public import Specification.Guarantees

/-! The types of programs and of values (`CORE.md` 4, 6 and 7.13), in mathematics of their own, and
the guarantees that rest on them: soundness (4), units and owners (8), and list keys (11).

A program of the meaning carries no types. A signature says what types it is declared with. -/

@[expose] public section

namespace Lemma.Meaning

/-! ## Types (3.3, 4.1) -/

/-- The kinds of scalars. -/
inductive Kind where
  | number | ratio | text | date | time
deriving DecidableEq

/-- The kinds with arithmetic. -/
def Kind.Numeric (k : Kind) : Prop := k = .number ∨ k = .ratio

/-- The kinds with an order. -/
def Kind.Ordered (k : Kind) : Prop := k ≠ .text

/-- What a path starts from: the instance of the frame, a field of it, or a variable. -/
inductive Root where
  | self
  | parameter (x : Nat)
  | result (r : Nat)
  | binder (k : Nat)
deriving DecidableEq

/-- A path (3.3): its root, and the labels of the fields that are read from there. -/
structure Path where
  root : Root
  labels : List Nat
deriving DecidableEq

/-- Which instance sizes the values of a measure type (3.3). -/
inductive Origin where
  /-- No instance is needed. -/
  | none
  /-- The instance that a path evaluates to, of one of some definitions. -/
  | one (path : Path) (definitions : Finset Nat)
  /-- Nothing is known of it. -/
  | several

/-- A measure type: the family, the units it makes available, and the origin. -/
structure MeasureType where
  family : Nat
  units : Finset Nat
  origin : Origin

/-- The type of the ends of a range. -/
inductive EndType where
  | scalar (k : Kind)
  | measure (m : MeasureType)

/-- The type of what is matched with a part of a key: a measure by its family alone. -/
inductive KeyKind where
  | boolean
  | scalar (k : Kind)
  | family (F : Nat)

/-- The type of a part of a key: of values of a kind, or of ranges of them. -/
structure KeyPart where
  kind : KeyKind
  range : Bool

/-- The types that are not of lists. -/
inductive Base where
  | boolean
  | scalar (k : Kind)
  | measure (m : MeasureType)
  | range (R : EndType)
  /-- An instance of one of some definitions. -/
  | inst (definitions : Finset Nat)
  /-- A row of the instance of the frame. -/
  | row (definition : Nat)
  /-- At most so many instances of some definitions, by keys. -/
  | index (definitions : Finset Nat) (parts : List KeyPart) (n : Nat)

/-- A type: of one value, or of lists of at most `n` elements. -/
inductive Ty where
  | item (E : Base)
  | list (E : Base) (n : Nat)

abbrev Base.number : Base := .scalar .number
abbrev Base.date : Base := .scalar .date

/-- The type of an end of a range, as a type. -/
def EndType.base : EndType → Base
  | .scalar k => .scalar k
  | .measure m => .measure m

/-- The type but for its lists. -/
def Ty.base : Ty → Base
  | .item E => E
  | .list E _ => E

/-- The measure type of a type, or of the ends of its ranges. -/
def Base.measured : Base → Option MeasureType
  | .measure m => some m
  | .range (.measure m) => some m
  | _ => none

/-- The definition whose instances are the rows that a request gives for a type (7.2). -/
inductive RowsOf : Ty → Nat → Prop
  | inst {d n} : RowsOf (.list (.inst {d}) n) d
  | row {d n} : RowsOf (.list (.row d) n) d

/-- The type has no row. -/
def Rowless (T : Ty) : Prop := ∀ d, T.base ≠ .row d

/-- The type has no path. -/
def Pathless (T : Ty) : Prop := ∀ m π ds, T.base.measured = some m → m.origin ≠ .one π ds

/-- The type has no row and no path: it says the same in every frame. -/
def Free (T : Ty) : Prop := Rowless T ∧ Pathless T

/-! ## Subsumption (4.2) -/

/-- `o ≼ o'`. Equal paths are of one origin, whatever the definitions. -/
inductive Origin.Fits : Origin → Origin → Prop
  | none : Origin.Fits .none .none
  | one {π ds ds'} : ds ⊆ ds' → Origin.Fits (.one π ds) (.one π ds')
  | several {o} : Origin.Fits o .several

/-- `≼` on measure types: units may be forgotten. -/
structure MeasureType.Fits (a b : MeasureType) : Prop where
  family : a.family = b.family
  units : b.units ⊆ a.units
  origin : a.origin.Fits b.origin

/-- `≼` on the types that are not of lists. -/
inductive Base.Fits : Base → Base → Prop
  | same {E} : Base.Fits E E
  | measure {a b} : a.Fits b → Base.Fits (.measure a) (.measure b)
  | range {a b} : a.Fits b → Base.Fits (.range (.measure a)) (.range (.measure b))
  | inst {ds ds'} : ds ⊆ ds' → Base.Fits (.inst ds) (.inst ds')
  | row {d ds} : d ∈ ds → Base.Fits (.row d) (.inst ds)
  | index {ds ds' parts n n'} : ds ⊆ ds' → n ≤ n' →
      Base.Fits (.index ds parts n) (.index ds' parts n')

/-- `T ≼ T'`. -/
inductive Ty.Fits : Ty → Ty → Prop
  | item {E E'} : E.Fits E' → Ty.Fits (.item E) (.item E')
  | list {E E' n n'} : E.Fits E' → n ≤ n' → Ty.Fits (.list E n) (.list E' n')

/-! ## Signatures -/

inductive FamilyKind where
  | plain | duration | calendar

/-- What a program is declared with: the kind of every family, the type of every parameter and of
every result of a definition, and that of every implicit parameter and whether it is fixed (3.3,
5.1). What it says of anything that the program does not have does not matter. -/
structure Signature where
  kind : Nat → FamilyKind
  parameter : Nat → Nat → Ty
  result : Nat → Nat → Ty
  implicit : Nat → Ty
  fixed : Nat → Prop

/-- The declared type of the field of a definition with a label. -/
inductive FieldType (P : Program) (S : Signature) (f label : Nat) : Ty → Prop
  | parameter {D x} : P.definitions[f]? = some D → D.field label = some (.parameter x) →
      FieldType P S f label (S.parameter f x)
  | result {D r} : P.definitions[f]? = some D → D.field label = some (.result r) →
      FieldType P S f label (S.result f r)

/-! ## The ranking (6.2)

A term of the meaning has no occurrences, so it has no level of its own. A field has one, and a term
is ranked at a level when all that it reads is below it. The layers of the terms between do not
matter: there are as many as a term needs. An argument, a default, a provider and a scale term have
each a level of their own.

What a term reads depends on how it is typed: a projection reads a field of every definition that
its operand is typed to be of. So a term is ranked as it is typed: a scope may have a reader, the
level of what is typed in it, and the rules of typing then ask that what is read is below that. -/

/-- A rank and a layer. -/
structure Level where
  rank : Nat
  layer : Nat

def Level.Below (a b : Level) : Prop := a.rank < b.rank ∨ (a.rank = b.rank ∧ a.layer < b.layer)

/-- A level of every field, and a rank of every implicit parameter and of every dynamic unit. -/
structure Ranking where
  parameter : Nat → Nat → Level
  result : Nat → Nat → Level
  implicit : Nat → Nat
  unit : Nat → Nat → Nat

/-- What reads: a term at a level of a ranking, in the provider terms of a definition or not, with
the ranks of what its variables are bound to. -/
structure Reader where
  ranking : Ranking
  bound : List Nat
  provider : Bool
  level : Level

/-! ## Scopes and well-formed types (4.3, 6.3) -/

/-- A scope: its definition, none for the root scope; the types of its variables, the outermost
first; whether it is of the body of a list operator; and its reader, none where terms are typed
without a ranking. -/
structure Scope where
  definition : Option Nat
  binders : List Ty
  body : Bool
  reader : Option Reader

/-- The root scope, of the root binding terms. -/
def Scope.root : Scope := ⟨none, [], false, none⟩

/-- The scope of a definition. -/
def Scope.of (f : Nat) : Scope := ⟨some f, [], false, none⟩

/-- The scope of the predicates of a parameter of a type. -/
def Scope.predicate (f : Nat) (T : Ty) : Scope := ⟨some f, [T], false, none⟩

/-- The scope of the body of a list operator on elements of a type. The variable is bound to what
the list holds, which has the rank of the operator at most. -/
def Scope.bind (Γ : Scope) (E : Base) : Scope :=
  ⟨Γ.definition, Γ.binders ++ [.item E], true,
    Γ.reader.map fun r => { r with bound := r.bound ++ [r.level.rank] }⟩

/-- The scope, read at a level of a ranking, if there is one. Its variables have the rank of that. -/
def Scope.ranked (Γ : Scope) (R : Option Ranking) (provider : Bool) (level : Ranking → Level) :
    Scope :=
  { Γ with reader := R.map fun r => ⟨r, Γ.binders.map fun _ => (level r).rank, provider, level r⟩ }

/-- The scope, read at another level. -/
def Scope.at (Γ : Scope) (L : Level) : Scope :=
  { Γ with reader := Γ.reader.map fun r => { r with level := L } }

/-- The scope of the literal arguments of an application of a definition, at a level. -/
def Scope.literal (Γ : Scope) (f : Nat) (L : Level) : Scope :=
  (Scope.of f).ranked (Γ.reader.map (·.ranking)) false fun _ => L

variable (P : Program) (S : Signature)

/-- 3.3: a literal unit. -/
def IsLiteralUnit (F u : Nat) : Prop := ∃ q, P.unit F u = some (.literal q)

/-- 3.3: the definition gives the unit its scale. -/
def IsDeclarer (F u f : Nat) : Prop := ∃ ds, P.unit F u = some (.dynamic ds) ∧ ∃ d ∈ ds, d.1 = f

/-- 3.3: the definition is an owner of the family. -/
def IsOwner (F f : Nat) : Prop := ∃ u, IsDeclarer P F u f

/-- The definition is an owner of the family, and it declares every dynamic unit among some. -/
def Declares (F : Nat) (units : Finset Nat) (f : Nat) : Prop :=
  IsOwner P F f ∧ ∀ u ∈ units, IsLiteralUnit P F u ∨ IsDeclarer P F u f

/-- 4.3: the root of a path is of the scope. -/
def RootIn (Γ : Scope) : Root → Prop
  | .self => Γ.definition ≠ none
  | .parameter x => ∃ f D, Γ.definition = some f ∧ P.definitions[f]? = some D ∧
      x < D.parameters.length
  | .result r => ∃ f D, Γ.definition = some f ∧ P.definitions[f]? = some D ∧ r < D.results.length
  | .binder k => k < Γ.binders.length

/-- 4.3: the origin of a measure type. Without a path, there is a literal unit. -/
def OriginIn (Γ : Scope) (F : Nat) (units : Finset Nat) : Origin → Prop
  | .one π ds => RootIn P Γ π.root ∧ ds.Nonempty ∧ ∀ d ∈ ds, Declares P F units d
  | _ => ∃ u ∈ units, IsLiteralUnit P F u

/-- 4.3: a well-formed measure type. -/
structure MeasureIn (Γ : Scope) (m : MeasureType) : Prop where
  some : m.units.Nonempty
  units : ∀ u ∈ m.units, P.unit m.family u ≠ none
  origin : OriginIn P Γ m.family m.units m.origin

/-- Definitions of the program, at least one. -/
def DefinitionsIn (ds : Finset Nat) : Prop := ds.Nonempty ∧ ∀ d ∈ ds, d < P.definitions.length

/-- 4.3: the parts of a key are of families of the program, and only the last is of ranges. -/
def KeyIn (parts : List KeyPart) : Prop :=
  (∀ part ∈ parts, ∀ F, part.kind = .family F → F < P.families.length) ∧
  ∀ (i : Nat) part, parts[i]? = some part → part.range = true → i + 1 = parts.length

/-- 4.1, 4.3: a well-formed type that is not of lists. The ends of a range have an order. -/
def BaseIn (Γ : Scope) : Base → Prop
  | .boolean => True
  | .scalar _ => True
  | .measure m => MeasureIn P Γ m
  | .range (.scalar k) => k.Ordered
  | .range (.measure m) => MeasureIn P Γ m
  | .inst ds => DefinitionsIn P ds
  | .row d => Γ.definition = some d
  | .index ds parts _ => DefinitionsIn P ds ∧ KeyIn P parts

/-- 4.3: a well-formed type. -/
def WellFormed (Γ : Scope) (T : Ty) : Prop := BaseIn P Γ T.base

/-! ## Terms -/

/-- The parts of a term. -/
def Term.parts : Term → List Term
  | .primitive _ es => es
  | .junction _ es => es
  | .choose d bs => d :: bs.flatMap fun b => [b.1, b.2]
  | .isVeto e => [e]
  | .project e _ => [e]
  | .apply _ _ arguments providers => arguments.map (·.2.2) ++ providers.map (·.2)
  | .list es => es
  | .each _ e b => [e, b]
  | .end _ e => [e]
  | .quantity _ _ _ ω => ω.toList
  | .magnitude e _ _ => [e]
  | .keep _ es _ => es
  | .fresh _ es _ ω => ω.toList ++ es
  | .total _ ω e b => ω.toList ++ [e, b]
  | _ => []

/-- A term occurs in a term. -/
inductive Occurs : Term → Term → Prop
  | self {t} : Occurs t t
  | part {t s u} : s ∈ t.parts → Occurs s u → Occurs t u

/-- The path that a term spells (3.3). -/
def Term.path : Term → Option Path
  | .self => some ⟨.self, []⟩
  | .parameter x => some ⟨.parameter x, []⟩
  | .result r => some ⟨.result r, []⟩
  | .binder k => some ⟨.binder k, []⟩
  | .project e label => e.path.map fun π => ⟨π.root, π.labels ++ [label]⟩
  | _ => none

/-- The term that spells a root. -/
def Root.term : Root → Term
  | .self => .self
  | .parameter x => .parameter x
  | .result r => .result r
  | .binder k => .binder k

/-- The term that spells a path. -/
def Path.term (π : Path) : Term := π.labels.foldl .project π.root.term

/-- A veto term. -/
def IsVeto (t : Term) : Prop := ∃ message, t = .veto message

/-- A measure literal. -/
def IsQuantity (t : Term) : Prop := ∃ n F u ω, t = .quantity n F u ω

/-- 6.1: a literal argument: a measure literal, or a range of two. -/
def IsLiteralArgument (t : Term) : Prop :=
  IsQuantity t ∨ ∃ a b, t = .primitive .range [a, b] ∧ IsQuantity a ∧ IsQuantity b

/-- The terms of a definition (7.2): the defaults and the predicates of its parameters, the bodies
of its results, its providers, and the scale terms that it declares. Those of the root are the root
binding terms. -/
def Program.terms : Option Nat → List Term
  | none => P.implicits
  | some f =>
    (P.definitions[f]?.toList.flatMap fun D =>
      (D.parameters.flatMap fun p => p.default.toList ++ p.predicates.map (·.condition)) ++
        D.results.map (·.body) ++ D.providers.map (·.2)) ++
    P.families.flatMap fun units => units.flatMap fun
      | .literal _ => []
      | .dynamic ds => (ds.filter (·.1 = f)).map (·.2)

/-- An application is in a term of a definition, or of the root. -/
def Applies (d : Option Nat) (f n : Nat) (arguments : List (Nat × Bool × Term))
    (providers : List (Nat × Term)) : Prop :=
  ∃ t ∈ P.terms d, Occurs t (.apply f n arguments providers)

/-- The applications in a term are in terms of the definition, or of the root. So are those of every
term that an evaluation reaches. -/
def Native (d : Option Nat) (t : Term) : Prop := ∀ f n arguments providers,
  Occurs t (.apply f n arguments providers) → Applies P d f n arguments providers

/-! ## What is read is below (6.2) -/

/-- A field of the instance of the frame is below. -/
def Scope.Below (Γ : Scope) (field : Ranking → Level) : Prop :=
  ∀ r, Γ.reader = some r → (field r.ranking).Below r.level

/-- What a variable is bound to has not a higher rank. -/
def Scope.VariableBelow (Γ : Scope) (k : Nat) : Prop :=
  ∀ r, Γ.reader = some r → ∃ v, r.bound[k]? = some v ∧ v ≤ r.level.rank

/-- An implicit parameter has a lower rank. -/
def Scope.ImplicitBelow (Γ : Scope) (g : Nat) : Prop :=
  ∀ r, Γ.reader = some r → r.ranking.implicit g < r.level.rank

/-- A dynamic unit has a lower rank than a rank. -/
def UnitBelow (R : Ranking) (F u rank : Nat) : Prop :=
  ∀ ds, P.unit F u = some (.dynamic ds) → R.unit F u < rank

/-- A dynamic unit has a lower rank. -/
def Scope.UnitBelow (Γ : Scope) (F u : Nat) : Prop :=
  ∀ r, Γ.reader = some r → Meaning.UnitBelow P r.ranking F u r.level.rank

/-- The rank of the field of a definition with a label. -/
inductive FieldRank (R : Ranking) (f label : Nat) : Nat → Prop
  | parameter {D x} : P.definitions[f]? = some D → D.field label = some (.parameter x) →
      FieldRank R f label (R.parameter f x).rank
  | result {D r} : P.definitions[f]? = some D → D.field label = some (.result r) →
      FieldRank R f label (R.result f r).rank

/-- A field in another instance has a lower rank, or not a higher one where it may recur. -/
def Scope.FieldBelow (Γ : Scope) (f label : Nat) (recursive : Prop) : Prop :=
  ∀ r, Γ.reader = some r → ∀ n, FieldRank P r.ranking f label n →
    n < r.level.rank ∨ (recursive ∧ n ≤ r.level.rank)

/-- The term binds the implicit parameter: at the root, in a definition or in an application. -/
inductive Binds (g : Nat) : Term → Prop
  | root {t} : P.implicits[g]? = some t → Binds g t
  | definition {D t} : D ∈ P.definitions → (g, t) ∈ D.providers → Binds g t
  | application {d f n arguments providers t} : Applies P d f n arguments providers →
      (g, t) ∈ providers → Binds g t

/-- Every binding of the implicit parameter is an application. -/
def Applied (g : Nat) : Prop := ∀ t, Binds P g t →
  ∃ f n arguments providers, t = .apply f n arguments providers

/-- The operand of a projection is passed through: it is an implicit parameter that is bound to
applications only, read in the provider terms of a definition, in no body of a list operator. -/
def Scope.Passes (Γ : Scope) (e : Term) : Prop :=
  (∀ r, Γ.reader = some r → r.provider = true) ∧ Γ.body = false ∧
    ∃ g, e = .implicit g ∧ Applied P g

/-- The level of an argument has a lower rank than the parameter that it binds. In the provider
terms of a definition it may have the same, but for a literal argument. -/
def Scope.ArgumentBelow (Γ : Scope) (f x : Nat) (literal : Bool) (L : Level) : Prop :=
  ∀ r, Γ.reader = some r → L.rank < (r.ranking.parameter f x).rank ∨
    (literal = false ∧ r.provider = true ∧ L.rank ≤ (r.ranking.parameter f x).rank)

/-- The level of what binds an implicit parameter has a lower rank than it. -/
def Scope.ProviderBelow (Γ : Scope) (g : Nat) (L : Level) : Prop :=
  ∀ r, Γ.reader = some r → L.rank < r.ranking.implicit g

/-! ## The operator table (8.2) -/

/-- The kind of an amount. -/
def Amount.kind : Amount → Kind
  | .number => .number
  | .ratio => .ratio

/-- 8.2: the operands an operator takes, and its result. -/
inductive Table : Operator → List Base → Base → Prop
  | additive {op k} : op ∈ [Operator.add, .subtract, .modulo] → k.Numeric →
      Table op [.scalar k, .scalar k] (.scalar k)
  | product {k} : k.Numeric → Table .multiply [.number, .scalar k] .number
  | productLeft : Table .multiply [.scalar .ratio, .number] .number
  | productRatio : Table .multiply [.scalar .ratio, .scalar .ratio] (.scalar .ratio)
  | quotient {k l} : k.Numeric → l.Numeric → Table .divide [.scalar k, .scalar l] (.scalar k)
  | power {k l} : k.Numeric → l.Numeric → Table .power [.scalar k, .scalar l] (.scalar k)
  | absolute {k} : k.Numeric → Table .absolute [.scalar k] (.scalar k)
  | rounding {op k} : op ∈ [Operator.round, .floor, .ceiling] → k.Numeric →
      Table op [.scalar k] (.scalar k)
  | stepping {op k} : op ∈ [Operator.round, .floor, .ceiling] → k.Numeric →
      Table op [.scalar k, .scalar k] (.scalar k)
  | function {op} : op ∈ [Operator.sqrt, .sin, .cos, .tan, .asin, .acos, .atan, .log, .exp] →
      Table op [.number] .number
  | ordering {op k} : op ∈ [Operator.less, .atMost, .greater, .atLeast] → k.Ordered →
      Table op [.scalar k, .scalar k] .boolean
  | isBoolean : Table .is [.boolean, .boolean] .boolean
  | isScalar {k} : Table .is [.scalar k, .scalar k] .boolean
  | not : Table .not [.boolean] .boolean
  | toNumber : Table .toNumber [.scalar .ratio] .number
  | toRatio : Table .toRatio [.number] (.scalar .ratio)
  | toTime : Table .toTime [.date] (.scalar .time)
  | textLength : Table .textLength [.scalar .text] .number
  | shift {op} : op ∈ [Operator.shiftDuration, .shiftCalendar] → Table op [.date, .number] .date
  | span {op} : op ∈ [Operator.spanDuration, .spanCalendar] →
      Table op [.range (.scalar .date)] .number
  | calendar {op} : op ∈ [Operator.calendarYear, .calendarMonth, .calendarWeek] →
      Table op [.date] (.range (.scalar .date))

/-- The comparisons. -/
def Comparison (op : Operator) : Prop := op ∈ [Operator.less, .atMost, .greater, .atLeast, .is]

/-- The operators that are typed only by rows of their own (6.3). -/
def Shifting (op : Operator) : Prop :=
  op ∈ [Operator.shiftDuration, .shiftCalendar, .spanDuration, .spanCalendar]

/-- The operators that measures of several families go into (6.3). -/
def Scaling (op : Operator) : Prop := op ∈ [Operator.multiply, .divide, .power]

/-- The type of the base of a value of a type (3.1). -/
def Base.plain : Base → Base
  | .measure _ => .number
  | E => E

/-! ## Keys (6.3) -/

/-- The kind of keys that the values of a type match. -/
def Base.key : Base → Option KeyKind
  | .boolean => some .boolean
  | .scalar k => some (.scalar k)
  | .measure m => some (.family m.family)
  | _ => none

/-- The values of a type are parts of keys. -/
def Base.IsPart (E : Base) (part : KeyPart) : Prop :=
  match E with
  | .range R => R.base.key = some part.kind ∧ part.range = true
  | E => E.key = some part.kind ∧ part.range = false

/-- The values of a type match parts of keys. -/
def Base.MatchesPart (E : Base) (part : KeyPart) : Prop := E.key = some part.kind

/-! ## Types in other scopes (6.3) -/

/-- The labels that lead from an instance of a definition to a root of its scope. -/
def Definition.labelsTo (D : Definition) : Root → Option (List Nat)
  | .self => some []
  | .parameter x => D.parameters[x]?.map fun p => [p.label]
  | .result r => D.results[r]?.map fun q => [q.label]
  | .binder _ => none

/-- `lift` of an origin of a definition, to where an instance of it is the value of a term, which is
a path or not. -/
def Origin.lift (D : Definition) (e : Option Path) : Origin → Origin
  | .one π ds =>
    match e, D.labelsTo π.root with
    | some ρ, some labels => .one ⟨ρ.root, ρ.labels ++ labels ++ π.labels⟩ ds
    | _, _ => .several
  | o => o

/-- `esc` of an origin: one that mentions a variable is several. -/
def Origin.escape (k : Nat) : Origin → Origin
  | .one π ds => if π.root = .binder k then .several else .one π ds
  | o => o

/-- A type with the origins of its measures changed. -/
def Base.mapOrigin (f : Origin → Origin) : Base → Base
  | .measure m => .measure { m with origin := f m.origin }
  | .range (.measure m) => .range (.measure { m with origin := f m.origin })
  | E => E

/-- `lift` of a type. A row of the instance is an instance. -/
def Base.lift (D : Definition) (e : Option Path) : Base → Base
  | .row d => .inst {d}
  | E => E.mapOrigin (Origin.lift D e)

def Ty.lift (D : Definition) (e : Option Path) : Ty → Ty
  | .item E => .item (E.lift D e)
  | .list E n => .list (E.lift D e) n

/-! ## Typing (6.3)

A term carries no types, so it can have several: a veto has any, and a choice any that all its terms
fit. Where a rule needs a term of a type, one of a type `≼` it serves. In a scope with a reader the
rules are those of the ranking as well (6.2). -/

/-- A text of Unicode code points, surrogates excluded (3.1). Its length, which `text_length` gives,
is within the limit that holds for every number (8.2). -/
def IsText (points : List Nat) : Prop := (∀ c ∈ points, c.isValidChar) ∧ Fits points.length

/-- A time of day, with an offset (3.4). -/
def Time.Valid (t : Time) : Prop :=
  0 ≤ t.micros ∧ t.micros < dayMicros ∧ -1440 < t.offset ∧ t.offset < 1440

/-- The type of a field in a definition of the operand of a projection fits. -/
def FieldFits (d label : Nat) (e : Term) (T : Ty) : Prop := ∃ D T', P.definitions[d]? = some D ∧
  FieldType P S d label T' ∧ (T'.lift D e.path).Fits T

mutual

/-- `Γ ⊢ t : T` by the rule of the term. -/
inductive RuleType : Scope → Term → Ty → Prop
  /- Literals. Each is one that a program may hold (3.1, 3.4, 8.2). -/
  | boolean {Γ b} : RuleType Γ (.boolean b) (.item .boolean)
  | number {Γ q} : Fits q → RuleType Γ (.number q) (.item .number)
  | ratio {Γ q} : Fits q → RuleType Γ (.ratio q) (.item (.scalar .ratio))
  | text {Γ s} : IsText s → RuleType Γ (.text s) (.item (.scalar .text))
  | date {Γ d written} : (d.placed written 0).Valid → RuleType Γ (.date d written) (.item .date)
  | time {Γ t written} : (t.placed written 0).Valid →
      RuleType Γ (.time t written) (.item (.scalar .time))
  /-- 6.4: only in the root scope. -/
  | instant {Γ} : Γ.definition = none → RuleType Γ .instant (.item .date)
  /-- A measure literal. Without an owner, in a literal unit. -/
  | quantity {Γ n F u U ω o} : Fits n → u ∈ U → OriginOf Γ ω o → (ω = none → IsLiteralUnit P F u) →
      Γ.UnitBelow P F u → RuleType Γ (.quantity n F u ω) (.item (.measure ⟨F, U, o⟩))
  | self {Γ f} : Γ.definition = some f → RuleType Γ .self (.item (.inst {f}))
  /- Reads. -/
  | parameter {Γ f D x} : Γ.definition = some f → P.definitions[f]? = some D →
      x < D.parameters.length → Γ.Below (·.parameter f x) →
      RuleType Γ (.parameter x) (S.parameter f x)
  | result {Γ f D r} : Γ.definition = some f → P.definitions[f]? = some D →
      r < D.results.length → Γ.Below (·.result f r) → RuleType Γ (.result r) (S.result f r)
  | binder {Γ k T} : Γ.binders[k]? = some T → Γ.VariableBelow k → RuleType Γ (.binder k) T
  | implicit {Γ g} : g < P.implicits.length → Γ.ImplicitBelow g →
      RuleType Γ (.implicit g) (S.implicit g)
  /-- A projection: the type of the field in every definition of its operand fits. -/
  | project {Γ e label ds T} : HasType Γ e (.item (.inst ds)) →
      (∀ d ∈ ds, FieldFits P S d label e T) →
      (∀ d ∈ ds, Γ.FieldBelow P d label (Γ.Passes P e)) → RuleType Γ (.project e label) T
  /-- A projection of a row, which may recur (6.2). -/
  | projectRow {Γ e label d T} : HasType Γ e (.item (.row d)) → FieldFits P S d label e T →
      Γ.FieldBelow P d label True → RuleType Γ (.project e label) T
  /-- An application: not in the body of a list operator, and of a definition listed before. It
  binds distinct parameters, none of them a row parameter, and distinct implicit parameters that are
  not fixed. An argument is a veto term, or has the type of its parameter, which then has no path. A
  literal argument has that type in the scope of the definition that is applied. The application reads
  nothing: what it binds has a level of its own. -/
  | apply {Γ f n arguments providers D} (as bs : Nat → Level) : P.definitions[f]? = some D →
      Γ.body = false →
      (∀ d, Γ.definition = some d → f < d) →
      (arguments.map (·.1)).Nodup → (providers.map (·.1)).Nodup →
      (∀ x literal t, (x, literal, t) ∈ arguments →
        x < D.parameters.length ∧ Rowless (S.parameter f x)) →
      (∀ x t, (x, false, t) ∈ arguments → ¬ IsVeto t → Pathless (S.parameter f x)) →
      (∀ x t, (x, false, t) ∈ arguments → ¬ IsVeto t → HasType (Γ.at (as x)) t (S.parameter f x)) →
      (∀ x t, (x, true, t) ∈ arguments → IsLiteralArgument t) →
      (∀ x t, (x, true, t) ∈ arguments → HasType (Γ.literal f (as x)) t (S.parameter f x)) →
      (∀ x literal t, (x, literal, t) ∈ arguments → Γ.ArgumentBelow f x literal (as x)) →
      (∀ g t, (g, t) ∈ providers → g < P.implicits.length ∧ ¬ S.fixed g) →
      (∀ g t, (g, t) ∈ providers → HasType (Γ.at (bs g)) t (S.implicit g)) →
      (∀ g t, (g, t) ∈ providers → Γ.ProviderBelow g (bs g)) →
      RuleType Γ (.apply f n arguments providers) (.item (.inst {f}))
  /- Primitives, a row each. -/
  /-- Every operator on booleans and scalars. -/
  | plain {Γ op es Es E} : ¬ Shifting op → HasTypes Γ es Es → Table op Es E →
      RuleType Γ (.primitive op es) (.item E)
  | keepSum {Γ op a b j F U o o₁ o₂} : op ∈ [Operator.add, .subtract] →
      HasType Γ a (.item (.measure ⟨F, U, o₁⟩)) → HasType Γ b (.item (.measure ⟨F, U, o₂⟩)) →
      (j = 0 ∧ o = o₁ ∨ j = 1 ∧ o = o₂) → o ≠ .several → (o₁ = o ∨ o₁ = .none) →
      (o₂ = o ∨ o₂ = .none) → RuleType Γ (.keep op [a, b] j) (.item (.measure ⟨F, U, o⟩))
  | looseSum {Γ op a b F U o₁ o₂} : op ∈ [Operator.add, .subtract] →
      HasType Γ a (.item (.measure ⟨F, U, o₁⟩)) → HasType Γ b (.item (.measure ⟨F, U, o₂⟩)) →
      RuleType Γ (.fresh op [a, b] F none) (.item (.measure ⟨F, U, .several⟩))
  | comparison {Γ op a b F U o₁ o₂} : Comparison op →
      HasType Γ a (.item (.measure ⟨F, U, o₁⟩)) → HasType Γ b (.item (.measure ⟨F, U, o₂⟩)) →
      RuleType Γ (.primitive op [a, b]) (.item .boolean)
  | keepLeft {Γ op a b F U o k} : op ∈ [Operator.multiply, .divide] →
      HasType Γ a (.item (.measure ⟨F, U, o⟩)) → HasType Γ b (.item (.scalar k)) → k.Numeric →
      o ≠ .several → RuleType Γ (.keep op [a, b] 0) (.item (.measure ⟨F, U, o⟩))
  | keepRight {Γ a b F U o k} : HasType Γ a (.item (.scalar k)) → k.Numeric →
      HasType Γ b (.item (.measure ⟨F, U, o⟩)) → o ≠ .several →
      RuleType Γ (.keep .multiply [a, b] 1) (.item (.measure ⟨F, U, o⟩))
  | looseLeft {Γ op a b F U o k} : op ∈ [Operator.multiply, .divide] →
      HasType Γ a (.item (.measure ⟨F, U, o⟩)) → HasType Γ b (.item (.scalar k)) → k.Numeric →
      RuleType Γ (.fresh op [a, b] F none) (.item (.measure ⟨F, U, .several⟩))
  | looseRight {Γ a b F U o k} : HasType Γ a (.item (.scalar k)) → k.Numeric →
      HasType Γ b (.item (.measure ⟨F, U, o⟩)) →
      RuleType Γ (.fresh .multiply [a, b] F none) (.item (.measure ⟨F, U, .several⟩))
  | keepAbsolute {Γ a F U o} : HasType Γ a (.item (.measure ⟨F, U, o⟩)) → o ≠ .several →
      RuleType Γ (.keep .absolute [a] 0) (.item (.measure ⟨F, U, o⟩))
  | looseAbsolute {Γ a F U o} : HasType Γ a (.item (.measure ⟨F, U, o⟩)) →
      RuleType Γ (.fresh .absolute [a] F none) (.item (.measure ⟨F, U, .several⟩))
  | keepRound {Γ op a F U o} : op ∈ [Operator.round, .floor, .ceiling] →
      HasType Γ a (.item (.measure ⟨F, U, o⟩)) → o ≠ .several →
      RuleType Γ (.keep op [a] 0) (.item (.measure ⟨F, U, o⟩))
  | keepStep {Γ op a b F U o o₂} : op ∈ [Operator.round, .floor, .ceiling] →
      HasType Γ a (.item (.measure ⟨F, U, o⟩)) → HasType Γ b (.item (.measure ⟨F, U, o₂⟩)) →
      o ≠ .several → (o₂ = o ∨ o₂ = .none) →
      RuleType Γ (.keep op [a, b] 0) (.item (.measure ⟨F, U, o⟩))
  | looseRound {Γ op a F U o} : op ∈ [Operator.round, .floor, .ceiling] →
      HasType Γ a (.item (.measure ⟨F, U, o⟩)) →
      RuleType Γ (.fresh op [a] F none) (.item (.measure ⟨F, U, .several⟩))
  | looseStep {Γ op a b F U o o₂} : op ∈ [Operator.round, .floor, .ceiling] →
      HasType Γ a (.item (.measure ⟨F, U, o⟩)) → HasType Γ b (.item (.measure ⟨F, U, o₂⟩)) →
      RuleType Γ (.fresh op [a, b] F none) (.item (.measure ⟨F, U, .several⟩))
  /-- A product, quotient or power with a measure, as a number. -/
  | scaling {Γ op es Es} : Scaling op → HasTypes Γ es Es → (∃ m, Base.measure m ∈ Es) →
      Table op (Es.map Base.plain) .number → RuleType Γ (.primitive op es) (.item .number)
  /-- A product, quotient or power, as a measure of a family. -/
  | fresh {Γ op es Es G U ω o} : Scaling op → HasTypes Γ es Es →
      Table op (Es.map Base.plain) .number → OriginOf Γ ω o →
      RuleType Γ (.fresh op es G ω) (.item (.measure ⟨G, U, o⟩))
  | shiftDuration {Γ a b F U o} : HasType Γ a (.item .date) →
      HasType Γ b (.item (.measure ⟨F, U, o⟩)) → S.kind F = .duration →
      RuleType Γ (.primitive .shiftDuration [a, b]) (.item .date)
  | shiftCalendar {Γ a b F U o} : HasType Γ a (.item .date) →
      HasType Γ b (.item (.measure ⟨F, U, o⟩)) → S.kind F = .calendar →
      RuleType Γ (.primitive .shiftCalendar [a, b]) (.item .date)
  | spanDuration {Γ a G U ω o} : HasType Γ a (.item (.range (.scalar .date))) →
      S.kind G = .duration → OriginOf Γ ω o →
      RuleType Γ (.fresh .spanDuration [a] G ω) (.item (.measure ⟨G, U, o⟩))
  | spanCalendar {Γ a G U ω o} : HasType Γ a (.item (.range (.scalar .date))) →
      S.kind G = .calendar → OriginOf Γ ω o →
      RuleType Γ (.fresh .spanCalendar [a] G ω) (.item (.measure ⟨G, U, o⟩))
  /-- A magnitude. In a dynamic unit, of a measure with one known owner. -/
  | magnitude {Γ e F u U o} : HasType Γ e (.item (.measure ⟨F, U, o⟩)) → u ∈ U →
      (IsLiteralUnit P F u ∨ ∃ π ds, o = .one π ds) → Γ.UnitBelow P F u →
      RuleType Γ (.magnitude e F u) (.item .number)
  /- Ranges. -/
  | range {Γ a b R} : HasType Γ a (.item (EndType.base R)) → HasType Γ b (.item (EndType.base R)) →
      RuleType Γ (.primitive .range [a, b]) (.item (.range R))
  | lower {Γ e R} : HasType Γ e (.item (.range R)) →
      RuleType Γ (.primitive .lower [e]) (.item (EndType.base R))
  | upper {Γ e R} : HasType Γ e (.item (.range R)) →
      RuleType Γ (.primitive .upper [e]) (.item (EndType.base R))
  | member {Γ a b k} : HasType Γ a (.item (.scalar k)) → HasType Γ b (.item (.range (.scalar k))) →
      RuleType Γ (.primitive .member [a, b]) (.item .boolean)
  | memberMeasure {Γ a b F U o₁ o₂} : HasType Γ a (.item (.measure ⟨F, U, o₁⟩)) →
      HasType Γ b (.item (.range (.measure ⟨F, U, o₂⟩))) →
      RuleType Γ (.primitive .member [a, b]) (.item .boolean)
  /- Junctions, choices and vetoes. -/
  | junction {Γ β es} : (∀ e ∈ es, HasType Γ e (.item .boolean)) →
      RuleType Γ (.junction β es) (.item .boolean)
  | choose {Γ d bs T} : HasType Γ d T → (∀ b ∈ bs, HasType Γ b.1 (.item .boolean)) →
      (∀ b ∈ bs, HasType Γ b.2 T) → RuleType Γ (.choose d bs) T
  | veto {Γ message T} : RuleType Γ (.veto message) T
  | isVeto {Γ e T} : HasType Γ e T → RuleType Γ (.isVeto e) (.item .boolean)
  /- Lists. -/
  | list {Γ es E} : (∀ e ∈ es, HasType Γ e (.item E)) → RuleType Γ (.list es) (.list E es.length)
  | append {Γ a b E n₁ n₂} : HasType Γ a (.list E n₁) → HasType Γ b (.list E n₂) →
      RuleType Γ (.primitive .append [a, b]) (.list E (n₁ + n₂))
  | top {Γ a b E n} : HasType Γ a (.list E n) → HasType Γ b (.item .number) →
      RuleType Γ (.primitive .top [a, b]) (.list E n)
  | end {Γ last e E n} : HasType Γ e (.list E n) → RuleType Γ (.end last e) (.item E)
  /- List operators. They are in the scope of a definition. -/
  | map {Γ e b E E' n} : Γ.definition ≠ none → HasType Γ e (.list E n) →
      HasType (Γ.bind E) b (.item E') →
      RuleType Γ (.each .map e b) (.list (E'.mapOrigin (Origin.escape Γ.binders.length)) n)
  | filter {Γ e b E n} : Γ.definition ≠ none → HasType Γ e (.list E n) →
      HasType (Γ.bind E) b (.item .boolean) → RuleType Γ (.each .filter e b) (.list E n)
  | quantifier {Γ β e b E n} : Γ.definition ≠ none → HasType Γ e (.list E n) →
      HasType (Γ.bind E) b (.item .boolean) → RuleType Γ (.each (.junction β) e b) (.item .boolean)
  | find {Γ e b E n} : Γ.definition ≠ none → HasType Γ e (.list E n) →
      HasType (Γ.bind E) b (.item .boolean) → RuleType Γ (.each .find e b) (.item E)
  | sort {Γ d e b E k n} : Γ.definition ≠ none → HasType Γ e (.list E n) →
      HasType (Γ.bind E) b (.item (.scalar k)) → k.Ordered →
      RuleType Γ (.each (.sort d) e b) (.list E n)
  | sortMeasure {Γ d e b E m n} : Γ.definition ≠ none → HasType Γ e (.list E n) →
      HasType (Γ.bind E) b (.item (.measure m)) → RuleType Γ (.each (.sort d) e b) (.list E n)
  | sum {Γ e b E n} {kind : Amount} : Γ.definition ≠ none → HasType Γ e (.list E n) →
      HasType (Γ.bind E) b (.item (.scalar kind.kind)) →
      RuleType Γ (.each (.sum kind) e b) (.item (.scalar kind.kind))
  /-- A sum of measures of one origin of the scope of the operator. -/
  | total {Γ F ω e b E n U o} : Γ.definition ≠ none → HasType Γ e (.list E n) → OriginOf Γ ω o →
      HasType (Γ.bind E) b (.item (.measure ⟨F, U, o⟩)) →
      RuleType Γ (.total F ω e b) (.item (.measure ⟨F, U, o⟩))
  /-- A sum of measures of any origins. -/
  | looseTotal {Γ F e b E n U o} : Γ.definition ≠ none → HasType Γ e (.list E n) →
      HasType (Γ.bind E) b (.item (.measure ⟨F, U, o⟩)) →
      RuleType Γ (.total F none e b) (.item (.measure ⟨F, U, .several⟩))
  | product {Γ e b E n} {kind : Amount} : Γ.definition ≠ none → HasType Γ e (.list E n) →
      HasType (Γ.bind E) b (.item (.scalar kind.kind)) →
      RuleType Γ (.each (.product kind) e b) (.item (.scalar kind.kind))
  | unique {Γ e b E n ds parts} : Γ.definition ≠ none → HasType Γ e (.list E n) →
      HasType (Γ.bind E) b (.item (.index ds parts 1)) →
      RuleType Γ (.each .unique e b) (.item .boolean)
  | index {Γ e b E n ds parts} : Γ.definition ≠ none → HasType Γ e (.list E n) →
      HasType (Γ.bind E) b (.item (.index ds parts 1)) →
      RuleType Γ (.each .index e b) (.item (.index ds parts n))
  /- Indices. -/
  | entry {Γ e es ds Es parts} : HasType Γ e (.item (.inst ds)) → HasTypes Γ es Es →
      List.Forall₂ Base.IsPart Es parts →
      RuleType Γ (.primitive .entry (e :: es)) (.item (.index ds parts 1))
  | lookup {Γ e es ds Es parts n} : HasType Γ e (.item (.index ds parts n)) → HasTypes Γ es Es →
      List.Forall₂ Base.MatchesPart Es parts →
      RuleType Γ (.primitive .lookup (e :: es)) (.item (.inst ds))

/-- `Γ ⊢ t ≼ T`: the rule of the term gives a type `≼ T`, and both are well formed. -/
inductive HasType : Scope → Term → Ty → Prop
  | fits {Γ t T T'} : RuleType Γ t T' → WellFormed P Γ T' → T'.Fits T → WellFormed P Γ T →
      HasType Γ t T

/-- Terms, each of a type that is not of lists. -/
inductive HasTypes : Scope → List Term → List Base → Prop
  | nil {Γ} : HasTypes Γ [] []
  | cons {Γ e es E Es} : HasType Γ e (.item E) → HasTypes Γ es Es → HasTypes Γ (e :: es) (E :: Es)

/-- `orig`: the origin of an owner: none, or a path with the definitions of its instances. -/
inductive OriginOf : Scope → Option Term → Origin → Prop
  | nobody {Γ} : OriginOf Γ none .none
  | path {Γ ω π ds} : ω.path = some π → HasType Γ ω (.item (.inst ds)) →
      OriginOf Γ (some ω) (.one π ds)

end

/-! ## Programs (6.2, 6.4)

With a ranking, its terms are typed in scopes with a reader, so that they are ranked as they are
typed. -/

/-- The term has the type in the scope, at some level of a lower rank. -/
def TypedBelow (R : Option Ranking) (Γ : Scope) (provider : Bool) (rank : Ranking → Nat) (t : Term)
    (T : Ty) : Prop :=
  ∃ L : Level, (∀ r, R = some r → L.rank < rank r) ∧
    HasType P S (Γ.ranked R provider fun _ => L) t T

/-- What a parameter says of its type, for evaluation: that it is of lists, the rows of a request
value, and the family of its measures with the term of their owner, which spells the path of its
origin. A request value is sized with that owner, in the units of the type: they have lower ranks. -/
structure ParameterFits (R : Option Ranking) (f x : Nat) (p : Parameter) (T : Ty) : Prop where
  list : p.list = true ↔ ∃ E n, T = .list E n
  rows : ∀ d, p.rows = some d ↔ RowsOf T d
  plain : T.base.measured = none → p.measure = none
  unowned : ∀ m, T.base.measured = some m → (∀ π ds, m.origin ≠ .one π ds) →
    p.measure = some (m.family, none)
  owned : ∀ m π ds, T.base.measured = some m → m.origin = .one π ds →
    ∃ ω, p.measure = some (m.family, some ω) ∧ ω.path = some π ∧
      ∃ L : Level, (∀ r, R = some r → L.rank < (r.parameter f x).rank ∧
          ∀ u ∈ m.units, UnitBelow P r m.family u L.rank) ∧
        HasType P S ((Scope.of f).ranked R false fun _ => L) ω (.item (.inst ds))

/-- 4.3, 6.4: a parameter of a definition. Only the rows of a row parameter are rows, and it has no
default. No request gives an index. -/
structure ParameterTyped (R : Option Ranking) (f x : Nat) (p : Parameter) (T : Ty) : Prop where
  wellFormed : WellFormed P (.of f) T
  row : ∀ d, T.base = .row d → RowsOf T d ∧ p.default = none
  noIndex : ∀ ds parts n, T.base ≠ .index ds parts n
  fits : ParameterFits P S R f x p T
  default : ∀ t, p.default = some t →
    TypedBelow P S R (.of f) false (fun r => (r.parameter f x).rank) t T
  predicates : ∀ c ∈ p.predicates,
    HasType P S ((Scope.predicate f T).ranked R false (·.parameter f x)) c.condition (.item .boolean)

/-- 5.1, 6.4: a definition. -/
structure DefinitionTyped (R : Option Ranking) (f : Nat) (D : Definition) : Prop where
  labels : (D.parameters.map (·.label) ++ D.results.map (·.label)).Nodup
  parameters : ∀ (x : Nat) p, D.parameters[x]? = some p →
    ParameterTyped P S R f x p (S.parameter f x)
  results : ∀ (r : Nat) q, D.results[r]? = some q → WellFormed P (.of f) (S.result f r) ∧
    HasType P S ((Scope.of f).ranked R false (·.result f r)) q.body (S.result f r)
  distinct : (D.providers.map (·.1)).Nodup
  providers : ∀ b ∈ D.providers, b.1 < P.implicits.length ∧ ¬ S.fixed b.1 ∧
    TypedBelow P S R (.of f) true (·.implicit b.1) b.2 (S.implicit b.1)

/-- 3.3, 6.4: the scale of a unit of a family. -/
def ScaleTyped (R : Option Ranking) (F u : Nat) : Scale → Prop
  | .literal q => 0 < q ∧ Fits q
  | .dynamic ds => ds ≠ [] ∧ (ds.map (·.1)).Nodup ∧ ∀ d ∈ ds, d.1 < P.definitions.length ∧
      TypedBelow P S R (.of d.1) false (·.unit F u) d.2 (.item .number)

/-- The name of a term that is an application. -/
def Term.name : Term → List Nat
  | .apply _ n _ _ => [n]
  | _ => []

/-- The names of the applications in a term. -/
inductive Names : Term → List Nat → Prop
  | mk {t nss} : List.Forall₂ Names t.parts nss → Names t (t.name ++ nss.flatten)

/-- 6.4: no instance of a definition reads a parameter of an instance type as required: it has a
default, or every application binds it and nothing else makes an instance. -/
def InstancesGiven : Prop := ∀ f D x p ds, P.definitions[f]? = some D → D.parameters[x]? = some p →
  S.parameter f x = .item (.inst ds) → p.default ≠ none ∨
    ((∀ d n arguments providers, Applies P d f n arguments providers → x ∈ arguments.map (·.1)) ∧
      (∀ f' D' y, P.definitions[f']? = some D' → y < D'.parameters.length →
        ¬ RowsOf (S.parameter f' y) f) ∧
      f ≠ P.root)

/-- 6.2, 6.4: the program is well typed with the signature and, if there is a ranking, ranked by
it. -/
structure TypedWith (R : Option Ranking) : Prop where
  root : P.root < P.definitions.length
  definitions : ∀ f D, P.definitions[f]? = some D → DefinitionTyped P S R f D
  units : ∀ F u s, P.unit F u = some s → ScaleTyped P S R F u s
  implicits : ∀ (g : Nat) t, P.implicits[g]? = some t → Free (S.implicit g) ∧
    WellFormed P .root (S.implicit g) ∧
    TypedBelow P S R .root false (·.implicit g) t (S.implicit g)
  instances : InstancesGiven P S
  /-- 5.1: the names of the applications of a definition, or of the root binding terms, are distinct.
  A name in the root binding terms may be one in the terms of the root definition, which 5.1 does not
  allow: here the path of an instance of the first starts with a segment of its own, so it is not
  that of one of the second. -/
  names : ∀ d, ∃ nss, List.Forall₂ Names (P.terms d) nss ∧ nss.flatten.Nodup

/-- 6.4: the program is well typed with the signature. -/
def ProgramTyped : Prop := TypedWith P S none

/-- 6.5: the program is accepted, with some ranking. -/
def Accepted : Prop := ∃ R, TypedWith P S (some R)

/-! ## Requests (7.2) -/

/-- Where a request may reach an instance: its path, its definition, and the parameters that are
bound. A path has positions where `CORE.md` has a pattern. -/
inductive InstanceSite : Key → Nat → List Nat → Prop
  | root : InstanceSite [] P.root []
  | binding {f n arguments providers} : Applies P none f n arguments providers →
      InstanceSite [.root, .application n] f (arguments.map (·.1))
  | application {k d bound f n arguments providers} : InstanceSite k d bound →
      Applies P (some d) f n arguments providers →
      InstanceSite (k ++ [.application n]) f (arguments.map (·.1))
  | row {k d bound D x p d'} (j : Nat) : InstanceSite k d bound → P.definitions[d]? = some D →
      D.parameters[x]? = some p → x ∉ bound → RowsOf (S.parameter d x) d' →
      InstanceSite (k ++ [.label p.label, .position j]) d' []

/-- A key is constrained by an open parameter of a type. -/
inductive Constrains : Key → Ty → Prop
  | mk {k d bound D x p} : InstanceSite P S k d bound → P.definitions[d]? = some D →
      D.parameters[x]? = some p → x ∉ bound →
      Constrains (k ++ [.label p.label]) (S.parameter d x)

/-- A request value that is no list has the shape of a type. -/
inductive ItemShape : GivenItem → Base → Prop
  | boolean {b} : ItemShape (.value (.boolean b)) .boolean
  | number {q} : Fits q → ItemShape (.value (.number q)) .number
  | ratio {q} : Fits q → ItemShape (.value (.ratio q)) (.scalar .ratio)
  | text {s} : IsText s → ItemShape (.value (.text s)) (.scalar .text)
  | date {d written} : (d.placed written 0).Valid → ItemShape (.date d written) .date
  | time {t written} : (t.placed written 0).Valid → ItemShape (.time t written) (.scalar .time)
  /-- Without a path, in a literal unit. -/
  | magnitude {n u m} : Fits n → u ∈ m.units →
      (IsLiteralUnit P m.family u ∨ ∃ π ds, m.origin = .one π ds) →
      ItemShape (.magnitude n u) (.measure m)
  | range {a b R} : ItemShape a (EndType.base R) → ItemShape b (EndType.base R) →
      ItemShape (.range a b) (.range R)

/-- A request value has the shape of a type. -/
inductive Shape : Given → Ty → Prop
  | item {i E} : ItemShape P i E → Shape (.item i) (.item E)
  | list {is E n} : (∀ ds, E ≠ .inst ds) → (∀ d, E ≠ .row d) → is.length ≤ n →
      (∀ i ∈ is, ItemShape P i E) → Shape (.list is) (.list E n)
  | rows {E n m d} : RowsOf (.list E n) d → m ≤ n → Shape (.rows m) (.list E n)

/-- 7.2: the request is well formed: every key is of open parameters, of types that a request can give
values of, and what it gives is invalid or has the shape of the type of each of them; and it gives
nothing below a row that it does not have. -/
structure RequestTyped (σ : Request) : Prop where
  instant : σ.instant.Valid
  finite : {k | σ k ≠ none}.Finite
  constrained : ∀ k, σ k ≠ none → ∃ T, Constrains P S k T
  givable : ∀ k T, σ k ≠ none → Constrains P S k T → ∃ g, Shape P g T
  shaped : ∀ k g T, σ k = some g → Constrains P S k T → g = .invalid ∨ Shape P g T
  rows : ∀ k j k', σ (k ++ .position j :: k') ≠ none → ∃ n, σ k = some (.rows n) ∧ 1 ≤ j ∧ j ≤ n

/-! ## Values, thunks, instances and frames (7.13) -/

variable (σ : Request)

/-- A scalar of a kind of keys. -/
inductive ScalarIs : Scalar → KeyKind → Prop
  | boolean {b} : ScalarIs (.boolean b) .boolean
  | number {q} : ScalarIs (.number q) (.scalar .number)
  | ratio {q} : ScalarIs (.ratio q) (.scalar .ratio)
  | text {s} : ScalarIs (.text s) (.scalar .text)
  | date {d} : ScalarIs (.date d) (.scalar .date)
  | time {t} : ScalarIs (.time t) (.scalar .time)
  | measure {q F} : ScalarIs (.number q) (.family F)

/-- A part of a key, of a type. -/
inductive PartIs : Part → KeyPart → Prop
  | one {v kind} : ScalarIs v kind → PartIs (.one v) ⟨kind, false⟩
  | range {a b kind} : ScalarIs a kind → ScalarIs b kind → PartIs (.range a b) ⟨kind, true⟩

/-- In the frame, the path evaluates to the instance (7.9). -/
def Denotes (Φ : Frame) (π : Path) (i : Instance) : Prop :=
  Evaluates P σ Φ π.term (.value (.instance i))

/-- The owner of a value of an origin, in a frame. -/
def OwnedBy (Φ : Frame) : Origin → Option Instance → Prop
  | .none, w => w = none
  | .one π ds, w => ∃ i, w = some i ∧ i.definition ∈ ds ∧ Denotes P σ Φ π i
  | .several, _ => True

/-- An owner that an origin has in a frame, it has by the other in the other frame. -/
inductive OriginMoves (Φ' Φ : Frame) : Origin → Origin → Prop
  | none : OriginMoves Φ' Φ .none .none
  | one {π' π ds' ds} : ds' ⊆ ds → (∀ i, Denotes P σ Φ' π' i → Denotes P σ Φ π i) →
      OriginMoves Φ' Φ (.one π' ds') (.one π ds)
  | several {o} : OriginMoves Φ' Φ o .several

/-- A measure type in a frame is transported to one in another. -/
structure MeasureMoves (Φ' Φ : Frame) (a b : MeasureType) : Prop where
  family : a.family = b.family
  units : b.units ⊆ a.units
  origin : OriginMoves P σ Φ' Φ a.origin b.origin

/-- A type in a frame is transported to one in another. A row is of the same instance. -/
inductive BaseMoves (Φ' Φ : Frame) : Base → Base → Prop
  | boolean : BaseMoves Φ' Φ .boolean .boolean
  | scalar {k} : BaseMoves Φ' Φ (.scalar k) (.scalar k)
  | measure {a b} : MeasureMoves P σ Φ' Φ a b → BaseMoves Φ' Φ (.measure a) (.measure b)
  | rangeScalar {k} : BaseMoves Φ' Φ (.range (.scalar k)) (.range (.scalar k))
  | rangeMeasure {a b} : MeasureMoves P σ Φ' Φ a b →
      BaseMoves Φ' Φ (.range (.measure a)) (.range (.measure b))
  | inst {ds ds'} : ds ⊆ ds' → BaseMoves Φ' Φ (.inst ds) (.inst ds')
  | row {d} : Φ'.inst = Φ.inst → BaseMoves Φ' Φ (.row d) (.row d)
  | index {ds ds' parts n} : ds ⊆ ds' →
      BaseMoves Φ' Φ (.index ds parts n) (.index ds' parts n)

/-- `T' @ Φ' ⊑ T @ Φ`. -/
inductive Moves (Φ' Φ : Frame) : Ty → Ty → Prop
  | item {E E'} : BaseMoves P σ Φ' Φ E E' → Moves Φ' Φ (.item E) (.item E')
  | list {E E' n} : BaseMoves P σ Φ' Φ E E' → Moves Φ' Φ (.list E n) (.list E' n)

mutual

/-- `Φ ⊨ v : E`, for a type that is not of lists. -/
inductive ItemTyped : Frame → Value → Base → Prop
  | boolean {Φ b} : ItemTyped Φ (.boolean b) .boolean
  | number {Φ q} : ItemTyped Φ (.number q) .number
  | ratio {Φ q} : ItemTyped Φ (.ratio q) (.scalar .ratio)
  | text {Φ s} : ItemTyped Φ (.text s) (.scalar .text)
  | date {Φ d} : ItemTyped Φ (.date d) .date
  | time {Φ t} : ItemTyped Φ (.time t) (.scalar .time)
  /-- The owner is none, or a well typed instance of an owner of the family that declares every
  dynamic unit of the type; and that of the origin. -/
  | measure {Φ q m w} : (∀ i, w = some i → InstanceTyped i) →
      (∀ i, w = some i → Declares P m.family m.units i.definition) → OwnedBy P σ Φ m.origin w →
      ItemTyped Φ (.measure q m.family w) (.measure m)
  | range {Φ a b R} : ItemTyped Φ a (EndType.base R) → ItemTyped Φ b (EndType.base R) →
      ItemTyped Φ (.range a b) (.range R)
  | instance {Φ i ds} : InstanceTyped i → i.definition ∈ ds → ItemTyped Φ (.instance i) (.inst ds)
  /-- A row of the instance of the frame. -/
  | row {Φ i l j d} : Φ.inst = some i → InstanceTyped (.row i l j d) →
      ItemTyped Φ (.instance (.row i l j d)) (.row d)
  | index {Φ es ds parts n} : es.length ≤ n → Sortable es → Distinct es →
      (∀ e ∈ es, InstanceTyped e.1) → (∀ e ∈ es, e.1.definition ∈ ds) →
      (∀ e ∈ es, List.Forall₂ PartIs e.2 parts) → ItemTyped Φ (.index es) (.index ds parts n)

/-- `Φ ⊨ v : T`. -/
inductive ValueTyped : Frame → Value → Ty → Prop
  | item {Φ v E} : ItemTyped Φ v E → ValueTyped Φ v (.item E)
  | list {Φ ls E n} : ls.length ≤ n → (∀ ℓ ∈ ls, ThunkTyped Φ ℓ (.item E)) →
      ValueTyped Φ (.list ls) (.list E n)

/-- A thunk has a type at a frame: its value has, or its term has one in its frame that is
transported to it. A veto term has any. -/
inductive ThunkTyped : Frame → Thunk → Ty → Prop
  | ready {Φ v T} : ValueTyped Φ v T → ThunkTyped Φ (.ready v) T
  | term {Φ Φ' Γ t T T'} : FrameTyped Φ' Γ → HasType P S Γ t T' → Native P Γ.definition t →
      Moves P σ Φ' Φ T' T → ThunkTyped Φ (.term Φ' t) T
  | veto {Φ Φ' Γ message T} : FrameTyped Φ' Γ → ThunkTyped Φ (.term Φ' (.veto message)) T

/-- A well typed instance: the root's, one that a typed application makes in a typed frame, or a row
of an open parameter of a well typed instance. What it binds is typed as the application is. -/
inductive InstanceTyped : Instance → Prop
  | root : InstanceTyped (.root P.root)
  | applied {Φ Γ f n arguments providers} : FrameTyped Φ Γ →
      HasType P S Γ (.apply f n arguments providers) (.item (.inst {f})) →
      Native P Γ.definition (.apply f n arguments providers) →
      InstanceTyped (.applied Φ f n arguments providers)
  | row {i D x p d} (j : Nat) : InstanceTyped i → P.definitionOf i = some D →
      D.parameters[x]? = some p → i.argument x = none → RowsOf (S.parameter i.definition x) d →
      InstanceTyped (.row i p.label j d)

/-- The frame is well typed for the scope: its instance is, and its variables are bound to thunks of
their types. The implicit parameters are bound by applications and definitions, which are typed. -/
inductive FrameTyped : Frame → Scope → Prop
  | root : FrameTyped .root .root
  | mk {i ρ Γ} : InstanceTyped i → Γ.definition = some i.definition →
      ρ.length = Γ.binders.length →
      (∀ (k : Nat) ℓ T, ρ[k]? = some ℓ → Γ.binders[k]? = some T → ThunkTyped (.mk i ρ) ℓ T) →
      FrameTyped (.mk i ρ) Γ
  | provider {i ρ Γ} : InstanceTyped i → Γ.definition = some i.definition →
      ρ.length = Γ.binders.length →
      (∀ (k : Nat) ℓ T, ρ[k]? = some ℓ → Γ.binders[k]? = some T →
        ThunkTyped (.provider i ρ) ℓ T) →
      FrameTyped (.provider i ρ) Γ

end

/-- An outcome of a type: a value of the type, any veto, or waiting for any keys. -/
def OutcomeTyped (Φ : Frame) (o : Outcome) (T : Ty) : Prop :=
  ∀ v, o = .value v → ValueTyped P S σ Φ v T

/-- A term of the program, typed in a typed frame. -/
structure TermTyped (Φ : Frame) (Γ : Scope) (t : Term) (T : Ty) : Prop where
  frame : FrameTyped P S σ Φ Γ
  typed : HasType P S Γ t T
  native : Native P Γ.definition t

/-- A site is typed: its term is, or its parameter is one of a well typed instance. -/
inductive SiteTyped : Site → Prop
  | term {Φ Γ t T} : TermTyped P S σ Φ Γ t T → SiteTyped (.term Φ t)
  | parameter {i D x} : InstanceTyped P S σ i → P.definitionOf i = some D →
      x < D.parameters.length → SiteTyped (.parameter i x)
  /-- A request value is read only of a parameter that nothing binds (7.8). -/
  | given {i D x} : InstanceTyped P S σ i → P.definitionOf i = some D →
      x < D.parameters.length → i.argument x = none → SiteTyped (.given i x)

/-! ## 4. Soundness (theorem 1) -/

/-- The outcome of a typed term has its type. -/
def Soundness : Prop := ProgramTyped P S → RequestTyped P S σ → ∀ Φ Γ t T o,
  TermTyped P S σ Φ Γ t T → Evaluates P σ Φ t o → OutcomeTyped P S σ Φ o T

/-- The outcome of a parameter has its declared type, and so has that of its request value. -/
def ParameterSoundness : Prop := ProgramTyped P S → RequestTyped P S σ → ∀ i x s o,
  (s = .parameter i x ∨ s = .given i x) → SiteTyped P S σ s → Derives P σ s o →
  OutcomeTyped P S σ i.frame o (S.parameter i.definition x)

/-- In a typed frame, the binding of an implicit parameter is a typed term of its type. One that is
fixed has none but the root binding (5.1). -/
def BindingsTyped : Prop := ProgramTyped P S → ∀ Φ Γ g, FrameTyped P S σ Φ Γ →
  (S.fixed g → Φ.binding P g = none) ∧
  ∀ Φ' t, Φ.binding P g = some (Φ', t) → ∃ Γ', TermTyped P S σ Φ' Γ' t (S.implicit g)

/-- Every site that an evaluation reaches is typed. -/
def ReachedTyped : Prop := ProgramTyped P S → RequestTyped P S σ → ∀ s, Reached P σ s →
  SiteTyped P S σ s

/-- In a frame, a value is had with a type: by a typed term, by a parameter of a well typed instance,
or by its request value. -/
inductive Has : Frame → Value → Ty → Prop
  | term {Φ Γ t T v} : TermTyped P S σ Φ Γ t T → Evaluates P σ Φ t (.value v) → Has Φ v T
  | parameter {i x s v} : s = .parameter i x ∨ s = .given i x → SiteTyped P S σ s →
      Derives P σ s (.value v) → Has i.frame v (S.parameter i.definition x)

/-- A value is another one, or a list with an element that has it as its value. -/
inductive Yields : Value → Value → Prop
  | self {v} : Yields v v
  | element {ls ℓ v} : ℓ ∈ ls → Forces P σ ℓ (.value v) → Yields (.list ls) v

/-! ### Limits (3.1, 3.4, 8.2, and the lemma on range order)

Value typing (7.13) does not say these. -/

/-- A part of a key that is no range is within the limits. -/
def Scalar.Within : Scalar → Prop
  | .boolean _ => True
  | .number q => Fits q
  | .ratio q => Fits q
  | .text s => IsText s
  | .date d => d.Valid
  | .time t => t.Valid

/-- A part of a key is within the limits. A range contains a value. -/
def Part.Within : Part → Prop
  | .one v => v.Within
  | .range a b => a.Within ∧ b.Within ∧ a.order b = some .lt

/-- A value is within the limits. The ends of a range are in order. The elements of a list have
values of their own. -/
inductive Value.Within : Value → Prop
  | boolean {b} : Value.Within (.boolean b)
  | number {q} : Fits q → Value.Within (.number q)
  | ratio {q} : Fits q → Value.Within (.ratio q)
  | text {s} : IsText s → Value.Within (.text s)
  | date {d : Date} : d.Valid → Value.Within (.date d)
  | time {t : Time} : t.Valid → Value.Within (.time t)
  | measure {q F w} : Fits q → Value.Within (.measure q F w)
  | range {a b o} : Value.Within a → Value.Within b → order a b = some o → o ≠ .gt →
      Value.Within (.range a b)
  | instance {i} : Value.Within (.instance i)
  | index {es : List (Instance × List Part)} : (∀ e ∈ es, ∀ part ∈ e.2, part.Within) →
      Value.Within (.index es)
  | list {ls} : Value.Within (.list ls)

/-- Every value of a site that an evaluation reaches, and every value of an element of a list, is within
the limits. -/
def ValuesWithin : Prop := ProgramTyped P S → RequestTyped P S σ → ∀ s v u, Reached P σ s →
  Derives P σ s (.value v) → Yields P σ v u → u.Within

/-! ## 11. List keys (theorem 9) -/

/-- Every key of an index of a site that an evaluation reaches, or of an element of a list there,
matches some values, and no values match the keys of two of its entries. -/
def KeysKept : Prop := ProgramTyped P S → RequestTyped P S σ → ∀ s v es, Reached P σ s →
  Derives P σ s (.value v) → Yields P σ v (.index es) →
  (∀ e ∈ es, ∃ vs, Matches e.2 vs) ∧ Distinct es

/-! ## 8. Units and owners (theorem 1, its corollaries, and theorem 6) -/

/-- The value is a measure of a family with an owner, or a range with an end that is one. -/
inductive HasMeasure : Value → Nat → Option Instance → Prop
  | measure {q F w} : HasMeasure (.measure q F w) F w
  | lower {a b F w} : HasMeasure a F w → HasMeasure (.range a b) F w
  | upper {a b F w} : HasMeasure b F w → HasMeasure (.range a b) F w

/-- A measure of a type, under lists and ranges too, is of its family. Of origin none it has no
owner, and of a path it is owned by the instance that the path evaluates to, in the frame of the
list for an element. An owner is a well typed instance, of an owner of the family that declares every
dynamic unit of the type. -/
def OwnersKnown : Prop := ProgramTyped P S → RequestTyped P S σ → ∀ Φ v u T m F w,
  Has P S σ Φ v T → T.base.measured = some m → Yields P σ v u → HasMeasure u F w →
  F = m.family ∧ OwnedBy P σ Φ m.origin w ∧
    ∀ i, w = some i → InstanceTyped P S σ i ∧ Declares P m.family m.units i.definition

/-- The measures that a `keep` reads have the family of its result, and its owner or none. -/
def KeepsOwner : Prop := ProgramTyped P S → RequestTyped P S σ → ∀ Φ Γ op es j T q F w e q' F' w',
  TermTyped P S σ Φ Γ (.keep op es j) T →
  Evaluates P σ Φ (.keep op es j) (.value (.measure q F w)) → e ∈ es →
  Evaluates P σ Φ e (.value (.measure q' F' w')) → F' = F ∧ (w' = w ∨ w' = none)

/-- The terms that take measures of one family. -/
def TakesOneFamily : Term → Prop
  | .primitive op _ => Comparison op ∨
      op ∈ [Operator.add, .subtract, .round, .floor, .ceiling, .range, .member]
  | .keep op _ _ | .fresh op _ _ _ =>
      op ∈ [Operator.add, .subtract, .round, .floor, .ceiling, .absolute]
  | .magnitude _ _ _ | .total _ _ _ _ => True
  | .each (.sort _) _ _ | .each (.sum _) _ _ => True
  | _ => False

/-- The measures that such a term reads are of one family; those of a magnitude and of a sum are of
the family that it names. -/
def OneFamily : Prop := ProgramTyped P S → RequestTyped P S σ → ∀ Φ Γ t T o rs,
  TermTyped P S σ Φ Γ t T → TakesOneFamily t → Reads P σ (.term Φ t) o rs →
  ∃ F, (∀ e G u, t = .magnitude e G u → F = G) ∧ (∀ G ω e b, t = .total G ω e b → F = G) ∧
    ∀ r ∈ rs, ∀ v G w, r.outcome = .value v → HasMeasure v G w → G = F

/-- The ends of a range are of one family, also of one in a list. -/
def RangeFamily : Prop := ProgramTyped P S → RequestTyped P S σ → ∀ Φ v T a b F G w w',
  Has P S σ Φ v T → Yields P σ v (.range a b) → HasMeasure a F w → HasMeasure b G w' → F = G

/-- The unit is literal, or there is an owner, whose definition declares the unit, and the scale is
the term that the definition gives it, in the instance frame of the owner (7.11). -/
def HasScale (F u : Nat) (w : Option Instance) : Prop :=
  IsLiteralUnit P F u ∨ ∃ i ds e, w = some i ∧ P.unit F u = some (.dynamic ds) ∧
    (i.definition, e) ∈ ds ∧ P.scaleTerms F [u] i = [(i.frame, e)]

/-- Every scale that is demanded is there: for a measure literal, in its owner; for a magnitude, in
the value's own owner, which is of the family of the unit; and for a request value, in the owner of
the parameter. -/
def ScalesFound : Prop := ProgramTyped P S → RequestTyped P S σ →
  (∀ Φ Γ n F u ω w T, TermTyped P S σ Φ Γ (.quantity n F u ω) T → Owns P σ Φ ω (.of w) →
    HasScale P F u w) ∧
  (∀ Φ Γ e F u q F' w T, TermTyped P S σ Φ Γ (.magnitude e F u) T →
    Evaluates P σ Φ e (.value (.measure q F' w)) → F' = F ∧ HasScale P F u w) ∧
  (∀ i D x p g F ω w, InstanceTyped P S σ i → P.definitionOf i = some D →
    D.parameters[x]? = some p → i.argument x = none → σ (keyOf i p) = some g →
    p.measure = some (F, ω) → Owns P σ i.frame ω (.of w) → ∀ u ∈ g.units, HasScale P F u w)

end Lemma.Meaning
