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

/-- A measure type: the family, the units it makes available, and the origin of the owners for
every family (4.1). -/
structure MeasureType where
  family : Nat
  units : Finset Nat
  origins : Nat → Origin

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

/-- The types that are not of lists, and the intermediates, which are types of terms only (4.1). -/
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
  /-- A measure of a dimension and of no family: the type of an intermediate. -/
  | intermediate (d : Dimension) (origins : Nat → Origin)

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

/-- 4.1: it is a type: no intermediate. -/
def Base.IsType : Base → Prop
  | .intermediate _ _ => False
  | _ => True

/-- 4.1: it is a type: not that of an intermediate. -/
def Ty.IsType (T : Ty) : Prop := T.base.IsType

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
def Pathless (T : Ty) : Prop :=
  ∀ m G π ds, T.base.measured = some m → m.origins G ≠ .one π ds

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
  origins : ∀ G, (a.origins G).Fits (b.origins G)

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

/-- The name of a unit (3.3). The IR fixes two names, `second` and `month`. -/
inductive UnitName where
  | second
  | month
  | label (l : Nat)

/-- What a declaration says of the scale of a unit (3.3): a literal, a compound, or that definitions
give it. -/
inductive Said where
  | literal (q : ℚ)
  | compound (coefficient : ℚ) (factors : List Factor)
  | dynamic

/-- A declaration: units of a family, each with what it says of it. -/
abbrev Declaration := List (Nat × Said)

/-- What a declaration has to say of a unit with a scale. -/
def Scale.said : Scale → Said
  | .literal q => .literal q
  | .dynamic _ => .dynamic
  | .compound coefficient factors => .compound coefficient factors

/-- What a program is declared with: the kind of every family, the name of every unit, the
declarations of every family, the type of every parameter and of every result of a definition, and
that of every implicit parameter and whether it is fixed (3.3, 5.1). What it says of anything that
the program does not have does not matter. -/
structure Signature where
  kind : Nat → FamilyKind
  name : Nat → Nat → UnitName
  declarations : Nat → List Declaration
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

/-- The scope, read at a level of a ranking, if there is one. Its variables have the rank of that.
-/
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

/-! ## Units and dimensions (3.3) -/

/-- A unit that definitions give its scale. -/
def IsDynamicUnit (F u : Nat) : Prop := ∃ ds, P.unit F u = some (.dynamic ds)

/-- A family with a dynamic unit. -/
def IsDynamic (F : Nat) : Prop := ∃ u, IsDynamicUnit P F u

/-- A family with a compound unit. -/
def IsCompound (F : Nat) : Prop :=
  ∃ u coefficient factors, P.unit F u = some (.compound coefficient factors)

/-- A static unit: its expansion has no dynamic unit, so its scale is the coefficient. -/
def Static (F u : Nat) : Prop := P.unit F u ≠ none ∧ (P.expansion F u).powers = 0

/-- 4.1: a unit is usable at origins when every sizing family of it has a path there. -/
def Usable (F u : Nat) (origins : Nat → Origin) : Prop :=
  ∀ G ∈ P.sizes F u, ∃ π ds, origins G = .one π ds

/-- An exponent within the limits. -/
def IsExponent (n : Int) : Prop := -1024 ≤ n ∧ n ≤ 1024

/-- The dimension of a family: that of its kind, or, for a plain family, itself once, unless it is
compound: then that of its units, which is that of the first. Its factors are of earlier families;
one that is not, counts for nothing. -/
noncomputable def dimension (family : Nat) : Dimension :=
  match S.kind family with
  | .duration => Finsupp.single .duration 1
  | .calendar => Finsupp.single .calendar 1
  | .plain =>
    match P.unit family 0 with
    | some (.compound _ factors) =>
      (factors.map fun f =>
        if _ : f.family < family then f.exponent • dimension f.family else 0).sum
    | _ => Finsupp.single (.family family) 1
termination_by family

/-- The dimension of a unit of a family: for a compound unit the sum, over its factors, of the
dimensions of their families, each times the exponent; otherwise that of the family. -/
noncomputable def unitDimension (family u : Nat) : Dimension :=
  match P.unit family u with
  | some (.compound _ factors) =>
    (factors.map fun f => f.exponent • dimension P S f.family).sum
  | _ => dimension P S family

/-- A base dimension of the program: `duration`, `calendar`, or a plain family of it that is not
compound. -/
def IsBaseDimension : BaseDimension → Prop
  | .duration => True
  | .calendar => True
  | .family F => F < P.families.length ∧ S.kind F = .plain ∧ ¬ IsCompound P F

/-! ## Owners of families (3.3) -/

/-- 3.3: the definition gives the unit its scale. -/
def IsDeclarer (F u f : Nat) : Prop := ∃ ds, P.unit F u = some (.dynamic ds) ∧ ∃ d ∈ ds, d.1 = f

/-- 3.3: the definition is an owner of the family. -/
def IsOwner (F f : Nat) : Prop := ∃ u, IsDeclarer P F u f

/-- The definition is an owner of the family, and it declares every one of some dynamic units of
it. -/
def Declares (F : Nat) (units : Finset Nat) (f : Nat) : Prop :=
  IsOwner P F f ∧ ∀ u ∈ units, IsDeclarer P F u f

/-- 4.3: the root of a path is of the scope. -/
def RootIn (Γ : Scope) : Root → Prop
  | .self => Γ.definition ≠ none
  | .parameter x => ∃ f D, Γ.definition = some f ∧ P.definitions[f]? = some D ∧
      x < D.parameters.length
  | .result r => ∃ f D, Γ.definition = some f ∧ P.definitions[f]? = some D ∧ r < D.results.length
  | .binder k => k < Γ.binders.length

/-- 4.3: the origin of the owners for a family, in a type with some dynamic units of it. -/
def OriginIn (Γ : Scope) (G : Nat) (units : Finset Nat) : Origin → Prop
  | .one π ds => RootIn P Γ π.root ∧ ds.Nonempty ∧ ∀ d ∈ ds, Declares P G units d
  | _ => True

/-- 4.3: a well-formed measure type: of units of the family, one of which at least is static, with
origins for families that the family reaches. -/
structure MeasureIn (Γ : Scope) (m : MeasureType) : Prop where
  some : m.units.Nonempty
  units : ∀ u ∈ m.units, P.unit m.family u ≠ none
  static : ∃ u ∈ m.units, Static P m.family u
  reached : ∀ G, m.origins G ≠ .none → G ∈ P.reach m.family
  origins : ∀ G, OriginIn P Γ G (P.dyn m.family m.units G) (m.origins G)

/-- 4.3: the type of an intermediate is well formed: its dimension is not empty, of base dimensions
of the program with exponents within the limits, and its origins are for dynamic families. -/
structure IntermediateIn (Γ : Scope) (d : Dimension) (origins : Nat → Origin) : Prop where
  nonempty : d ≠ 0
  base : ∀ b ∈ d.support, IsBaseDimension P S b
  exponents : ∀ b, IsExponent (d b)
  dynamic : ∀ G, origins G ≠ .none → IsDynamic P G
  origins : ∀ G, OriginIn P Γ G ∅ (origins G)

/-- Definitions of the program, at least one. -/
def DefinitionsIn (ds : Finset Nat) : Prop := ds.Nonempty ∧ ∀ d ∈ ds, d < P.definitions.length

/-- 4.3: the parts of a key are of families of the program, and only the last is of ranges. -/
def KeyIn (parts : List KeyPart) : Prop :=
  (∀ part ∈ parts, ∀ F, part.kind = .family F → F < P.families.length) ∧
  ∀ (i : Nat) part, parts[i]? = some part → part.range = true → i + 1 = parts.length

/-- 4.1, 4.3: a well-formed type that is not of lists, or intermediate. The ends of a range have an
order. -/
def BaseIn (Γ : Scope) : Base → Prop
  | .boolean => True
  | .scalar _ => True
  | .measure m => MeasureIn P Γ m
  | .range (.scalar k) => k.Ordered
  | .range (.measure m) => MeasureIn P Γ m
  | .inst ds => DefinitionsIn P ds
  | .row d => Γ.definition = some d
  | .index ds parts _ => DefinitionsIn P ds ∧ KeyIn P parts
  | .intermediate d origins => IntermediateIn P S Γ d origins

/-- 4.3: a well-formed type. No element of a list is an intermediate. -/
def WellFormed (Γ : Scope) : Ty → Prop
  | .item E => BaseIn P S Γ E
  | .list E _ => BaseIn P S Γ E ∧ E.IsType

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
  | .quantity _ _ _ ω => ω.map (·.2)
  | .magnitude e _ _ => [e]
  | .measured _ es _ η => η.filterMap (·.2.term) ++ es
  | .total _ η e b => η.filterMap (·.2.term) ++ [e, b]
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
      | .compound _ _ => []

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

/-- Every dynamic unit in the expansion of a unit has a lower rank than a rank. -/
def UnitBelow (R : Ranking) (F u rank : Nat) : Prop :=
  ∀ x ∈ (P.expansion F u).factors, R.unit x.1.1 x.1.2 < rank

/-- Every dynamic unit in the expansion of a unit has a lower rank. -/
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
  | spanTimes : Table .spanDuration [.range (.scalar .time)] .number
  | calendar {op} : op ∈ [Operator.calendarYear, .calendarMonth, .calendarWeek] →
      Table op [.date] (.range (.scalar .date))

/-- The comparisons. -/
def Comparison (op : Operator) : Prop := op ∈ [Operator.less, .atMost, .greater, .atLeast, .is]

/-- The operators that are typed only by rows of their own (6.3). -/
def Shifting (op : Operator) : Prop :=
  op ∈ [Operator.shiftDuration, .shiftCalendar, .spanDuration, .spanCalendar]

/-- The operators that make a measure of another dimension (6.3). -/
def Scaling (op : Operator) : Prop := op ∈ [Operator.multiply, .divide, .power]

/-- The type of the base of a value of a type (3.1). -/
def Base.plain : Base → Base
  | .measure _ => .number
  | .intermediate _ _ => .number
  | E => E

/-! ## Rows of the operator table with measures (6.3) -/

/-- The dimension of an operand that is a measure: that of its family, or that of an
intermediate. -/
inductive Dimensioned : Base → Dimension → Prop
  | measure {m} : Dimensioned (.measure m) (dimension P S m.family)
  | intermediate {d origins} : Dimensioned (.intermediate d origins) d

/-- Where a result of a dimension goes: it is an intermediate of it, or a measure of a family of
it. -/
def Into (d : Dimension) : MeasureOf → Prop
  | .family G => dimension P S G = d
  | .dimension e => e = d

/-- The rows with a measure operand, or a shift, and a result that is no measure: the operator, its
operands, their types, and the type of the result. -/
inductive PlainRow : Operator → List Term → List Base → Base → Prop
  | comparison {op es F U O₁ O₂} : Comparison op →
      PlainRow op es [.measure ⟨F, U, O₁⟩, .measure ⟨F, U, O₂⟩] .boolean
  | comparisonIntermediate {op es d O₁ O₂} : Comparison op →
      PlainRow op es [.intermediate d O₁, .intermediate d O₂] .boolean
  /-- A product, quotient or power whose dimension is empty is a number. -/
  | product {es A B a b} : Dimensioned P S A a → Dimensioned P S B b → a + b = 0 →
      PlainRow .multiply es [A, B] .number
  | quotient {es A B a b} : Dimensioned P S A a → Dimensioned P S B b → a - b = 0 →
      PlainRow .divide es [A, B] .number
  | reciprocal {es B b} : Dimensioned P S B b → -b = 0 → PlainRow .divide es [.number, B] .number
  | power {x A a} {n : Int} : Dimensioned P S A a → n • a = 0 →
      PlainRow .power [x, .number n] [A, .number] .number
  | shiftDuration {es A} : Dimensioned P S A (Finsupp.single .duration 1) →
      PlainRow .shiftDuration es [.date, A] .date
  | shiftCalendar {es A} : Dimensioned P S A (Finsupp.single .calendar 1) →
      PlainRow .shiftCalendar es [.date, A] .date

/-- The rows with a result that is a measure: the operator, its operands, their types, what the
result is of, and its unit set, which matters for a family only. -/
inductive MeasureRow : Operator → List Term → List Base → MeasureOf → Finset Nat → Prop
  | additive {op es F U O₁ O₂} : op ∈ [Operator.add, .subtract] →
      MeasureRow op es [.measure ⟨F, U, O₁⟩, .measure ⟨F, U, O₂⟩] (.family F) U
  | additiveIntermediate {op es d O₁ O₂ U} : op ∈ [Operator.add, .subtract] →
      MeasureRow op es [.intermediate d O₁, .intermediate d O₂] (.dimension d) U
  | absolute {es F U O} : MeasureRow .absolute es [.measure ⟨F, U, O⟩] (.family F) U
  | rounding {op es F U O} : op ∈ [Operator.round, .floor, .ceiling] →
      MeasureRow op es [.measure ⟨F, U, O⟩] (.family F) U
  | stepping {op es F U O₁ O₂} : op ∈ [Operator.round, .floor, .ceiling] →
      MeasureRow op es [.measure ⟨F, U, O₁⟩, .measure ⟨F, U, O₂⟩] (.family F) U
  /-- A measure times or divided by a number or a ratio keeps its dimension: a measure goes into a
  family of it, its own or another, with any unit set; an intermediate stays one or goes into a
  family. -/
  | scaled {op es A k a X U} : op ∈ [Operator.multiply, .divide] → Dimensioned P S A a →
      k.Numeric → Into P S a X → (∀ m, A = .measure m → ∃ G, X = .family G) →
      MeasureRow op es [A, .scalar k] X U
  | scaledLeft {es A k a X U} : Dimensioned P S A a → k.Numeric → Into P S a X →
      (∀ m, A = .measure m → ∃ G, X = .family G) →
      MeasureRow .multiply es [.scalar k, A] X U
  | product {es A B a b X U} : Dimensioned P S A a → Dimensioned P S B b → Into P S (a + b) X →
      MeasureRow .multiply es [A, B] X U
  | quotient {es A B a b X U} : Dimensioned P S A a → Dimensioned P S B b → Into P S (a - b) X →
      MeasureRow .divide es [A, B] X U
  | reciprocal {es B b X U} : Dimensioned P S B b → Into P S (-b) X →
      MeasureRow .divide es [.number, B] X U
  /-- A power with a literal whole exponent. -/
  | power {x A a X U} {n : Int} : Dimensioned P S A a → Into P S (n • a) X →
      MeasureRow .power [x, .number n] [A, .number] X U
  | spanDuration {es k G U} : k = .date ∨ k = .time →
      dimension P S G = Finsupp.single .duration 1 →
      MeasureRow .spanDuration es [.range (.scalar k)] (.family G) U
  | spanCalendar {es G U} : dimension P S G = Finsupp.single .calendar 1 →
      MeasureRow .spanCalendar es [.range (.scalar .date)] (.family G) U

/-- The origins of the owners of an operand: those of a measure, and none for any other. -/
def Base.origins : Base → Nat → Origin
  | .measure m => m.origins
  | .intermediate _ origins => origins
  | _ => fun _ => .none

/-- The type of a result that is a measure: of a family with a unit set, or of an intermediate. -/
def MeasureOf.type (units : Finset Nat) (origins : Nat → Origin) : MeasureOf → Base
  | .family G => .measure ⟨G, units, origins⟩
  | .dimension d => .intermediate d origins

/-- The origins `O` of the result of a primitive, from its descriptor and the types of its operands.
An operand has a family when its origin for it is not none. What an owner that the descriptor names
gives, the rules of typing say. -/
structure ResultOrigins (into : MeasureOf) (η : List (Nat × Taken Term)) (Es : List Base)
    (O : Nat → Origin) : Prop where
  ascending : (η.map (·.1)).Pairwise (· < ·)
  /-- The owner of an operand: every operand that has the family has one path, and that one is of
  them. -/
  operand : ∀ G j, (G, Taken.operand j) ∈ η → ∃ π ds, O G = .one π ds ∧
    (∃ E, Es[j]? = some E ∧ E.origins G ≠ .none) ∧
    ∀ E ∈ Es, E.origins G ≠ .none → ∃ ds', E.origins G = .one π ds' ∧ ds' ⊆ ds
  /-- An owner is named only for a family that no operand has. -/
  named : ∀ G ω, (G, Taken.named ω) ∈ η → ∀ E ∈ Es, E.origins G = .none
  several : ∀ G, (G, Taken.several) ∈ η → O G = .several
  absent : ∀ G, G ∉ η.map (·.1) → O G = .none
  /-- A family that an operand has is dropped only by a result in a family that does not reach
  it. -/
  had : ∀ E ∈ Es, ∀ G, E.origins G ≠ .none →
    G ∈ η.map (·.1) ∨ ∃ F, into = .family F ∧ G ∉ P.reach F

/-- The origins `O` of a sum of measures, from its descriptor and the origins `O'` of the bodies. -/
structure SumOrigins (η : List (Nat × Taken Term)) (O' O : Nat → Origin) : Prop where
  ascending : (η.map (·.1)).Pairwise (· < ·)
  operand : ∀ G j, (G, Taken.operand j) ∉ η
  /-- An owner is named where the bodies have none, or the same path. -/
  named : ∀ G ω π ds, (G, Taken.named ω) ∈ η → O G = .one π ds →
    O' G = .none ∨ ∃ ds', O' G = .one π ds'
  several : ∀ G, (G, Taken.several) ∈ η → O G = .several
  absent : ∀ G, G ∉ η.map (·.1) → O' G = .none ∧ O G = .none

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
  | .measure m => .measure { m with origins := fun G => f (m.origins G) }
  | .range (.measure m) => .range (.measure { m with origins := fun G => f (m.origins G) })
  | .intermediate d origins => .intermediate d fun G => f (origins G)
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
  /-- A measure literal. It names an owner for every sizing family of its unit, and may for others:
  the origin of a family is that of the owner named for it. -/
  | quantity {Γ n F u U ω O} : Fits n → u ∈ U → (ω.map (·.1)).Pairwise (· < ·) →
      (∀ G ∈ P.sizes F u, G ∈ ω.map (·.1)) → (∀ G, OriginOf Γ (ownerOf ω G) (O G)) →
      Γ.UnitBelow P F u → RuleType Γ (.quantity n F u ω) (.item (.measure ⟨F, U, O⟩))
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
  literal argument has that type in the scope of the definition that is applied. The application
  reads nothing: what it binds has a level of its own. -/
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
  /-- A row with a measure operand, or a shift, and a result that is no measure. -/
  | measuredPlain {Γ op es Es E} : HasTypes Γ es Es → PlainRow P S op es Es E →
      RuleType Γ (.primitive op es) (.item E)
  /-- A row with a result that is a measure, with the origins that its descriptor gives. -/
  | measured {Γ op es Es X η U O} : HasTypes Γ es Es → MeasureRow P S op es Es X U →
      ResultOrigins P X η Es O →
      (∀ G ω, (G, Taken.named ω) ∈ η → OriginOf Γ (some ω) (O G)) →
      RuleType Γ (.measured op es X η) (.item (X.type U O))
  /-- A magnitude of a measure of the family, in a unit of its set that is usable. -/
  | magnitude {Γ e F u U O} : HasType Γ e (.item (.measure ⟨F, U, O⟩)) → u ∈ U → Usable P F u O →
      Γ.UnitBelow P F u → RuleType Γ (.magnitude e F u) (.item .number)
  /-- A magnitude of an intermediate, in a unit of a family of its dimension. Its owners declare
  what the expansion of the unit needs. -/
  | magnitudeIntermediate {Γ e F u d O} : HasType Γ e (.item (.intermediate d O)) →
      P.unit F u ≠ none → d = dimension P S F →
      (∀ G ∈ P.sizes F u, ∃ π ds, O G = .one π ds ∧
        ∀ f ∈ ds, Declares P G (P.dyn F {u} G) f) →
      Γ.UnitBelow P F u → RuleType Γ (.magnitude e F u) (.item .number)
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
  | choose {Γ d bs T} : T.IsType → HasType Γ d T → (∀ b ∈ bs, HasType Γ b.1 (.item .boolean)) →
      (∀ b ∈ bs, HasType Γ b.2 T) → RuleType Γ (.choose d bs) T
  | veto {Γ message T} : T.IsType → RuleType Γ (.veto message) T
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
  /-- A sum of measures: its owners are those that the descriptor names, in the scope of the
  operator. -/
  | total {Γ F η e b E n U O' O} : Γ.definition ≠ none → HasType Γ e (.list E n) →
      HasType (Γ.bind E) b (.item (.measure ⟨F, U, O'⟩)) → SumOrigins η O' O →
      (∀ G ω, (G, Taken.named ω) ∈ η → OriginOf Γ (some ω) (O G)) →
      RuleType Γ (.total F η e b) (.item (.measure ⟨F, U, O⟩))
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
  | fits {Γ t T T'} : RuleType Γ t T' → WellFormed P S Γ T' → T'.Fits T → WellFormed P S Γ T →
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
value, and the family of its measures with the terms of its owners: one for every family whose
origin is a path, which it spells. A request value is sized with these owners, in the usable units
of the type: their dynamic units have lower ranks than the parameter. -/
structure ParameterFits (R : Option Ranking) (f x : Nat) (p : Parameter) (T : Ty) : Prop where
  list : p.list = true ↔ ∃ E n, T = .list E n
  rows : ∀ d, p.rows = some d ↔ RowsOf T d
  plain : T.base.measured = none → p.measure = none
  measures : ∀ m, T.base.measured = some m → ∃ ω, p.measure = some (m.family, ω)
  ascending : ∀ F ω, p.measure = some (F, ω) → (ω.map (·.1)).Pairwise (· < ·)
  named : ∀ m F ω G π ds, T.base.measured = some m → p.measure = some (F, ω) →
    m.origins G = .one π ds → G ∈ ω.map (·.1)
  spelled : ∀ m F ω G t, T.base.measured = some m → p.measure = some (F, ω) → (G, t) ∈ ω →
    ∃ π ds, m.origins G = .one π ds ∧ t.path = some π ∧
      ∃ L : Level, (∀ r, R = some r → L.rank < (r.parameter f x).rank) ∧
        HasType P S ((Scope.of f).ranked R false fun _ => L) t (.item (.inst ds))
  units : ∀ m u r, T.base.measured = some m → u ∈ m.units → Usable P m.family u m.origins →
    R = some r → UnitBelow P r m.family u (r.parameter f x).rank

/-- 4.3, 6.4: a parameter of a definition. Only the rows of a row parameter are rows, and it has no
default. No request gives an index. -/
structure ParameterTyped (R : Option Ranking) (f x : Nat) (p : Parameter) (T : Ty) : Prop where
  wellFormed : WellFormed P S (.of f) T
  isType : T.IsType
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
  results : ∀ (r : Nat) q, D.results[r]? = some q → WellFormed P S (.of f) (S.result f r) ∧
    (S.result f r).IsType ∧
    HasType P S ((Scope.of f).ranked R false (·.result f r)) q.body (S.result f r)
  distinct : (D.providers.map (·.1)).Nodup
  providers : ∀ b ∈ D.providers, b.1 < P.implicits.length ∧ ¬ S.fixed b.1 ∧
    TypedBelow P S R (.of f) true (·.implicit b.1) b.2 (S.implicit b.1)

/-- 3.3, 6.4: the scale of a unit of a family. -/
def ScaleTyped (R : Option Ranking) (F u : Nat) : Scale → Prop
  | .literal q => 0 < q ∧ Fits q
  | .dynamic ds => ds ≠ [] ∧ (ds.map (·.1)).Nodup ∧ ∀ d ∈ ds, d.1 < P.definitions.length ∧
      TypedBelow P S R (.of d.1) false (·.unit F u) d.2 (.item .number)
  | .compound q factors => 0 < q ∧ Fits q ∧ factors ≠ [] ∧ ∀ f ∈ factors,
      f.exponent ≠ 0 ∧ IsExponent f.exponent ∧ f.Before F u ∧ P.unit f.family f.unit ≠ none

/-- Two declarations of a family, named by their positions, share a static unit: a step from one to
the other. -/
def Shares (F i j : Nat) : Prop :=
  ∃ δ δ', (S.declarations F)[i]? = some δ ∧ (S.declarations F)[j]? = some δ' ∧
    ∃ u said said', Static P F u ∧ (u, said) ∈ δ ∧ (u, said') ∈ δ'

/-- 6.4: the declarations of a family are connected: from any one a chain leads to any other, in
which each shares a static unit with the next. Declarations that say the same are still two. -/
def DeclarationsConnected (F : Nat) : Prop :=
  ∀ i < (S.declarations F).length, ∀ j < (S.declarations F).length,
    Relation.ReflTransGen (Shares P S F) i j

/-- 3.3, 6.4: a family of the program, with the scales of its units. -/
structure FamilyTyped (F : Nat) (scales : List Scale) : Prop where
  names : ((List.range scales.length).map (S.name F)).Nodup
  /-- With a compound unit, all units are compound. -/
  compound : IsCompound P F → ∀ s ∈ scales, ∃ coefficient factors, s = .compound coefficient factors
  /-- The compound units have one dimension, that of the family, which for a duration or a calendar
  is that of the kind. -/
  dimensions : IsCompound P F → ∀ u < scales.length, unitDimension P S F u = dimension P S F
  /-- It is not empty. -/
  nonempty : IsCompound P F → dimension P S F ≠ 0
  /-- The dimension of every unit, and its expansion, are within the limits. -/
  bounded : ∀ u < scales.length, (∀ b, IsExponent (unitDimension P S F u b)) ∧
    (∀ x, IsExponent ((P.expansion F u).powers x)) ∧ Fits (P.expansion F u).coefficient
  listed : ∀ u < scales.length, ∃ δ ∈ S.declarations F, ∃ said, (u, said) ∈ δ
  /-- Every declaration names units of the family, and says of each what its scale is. -/
  said : ∀ δ ∈ S.declarations F, ∀ u said, (u, said) ∈ δ →
    ∃ s, P.unit F u = some s ∧ s.said = said
  connected : DeclarationsConnected P S F
  second : S.kind F = .duration → ¬ IsCompound P F →
    ∃ u, S.name F u = .second ∧ P.unit F u = some (.literal 1)
  month : S.kind F = .calendar → ¬ IsCompound P F →
    ∃ u, S.name F u = .month ∧ P.unit F u = some (.literal 1)

/-- 6.4: a unit name that two families of the kind duration have, or two of the kind calendar, is
dynamic in both, or static in both with one scale. -/
def NamesAgree : Prop := ∀ F G u v, F ≠ G → P.unit F u ≠ none → P.unit G v ≠ none →
  S.kind F = S.kind G → S.kind F ≠ .plain → S.name F u = S.name G v →
  (IsDynamicUnit P F u ∧ IsDynamicUnit P G v) ∨
    (Static P F u ∧ Static P G v ∧ (P.expansion F u).coefficient = (P.expansion G v).coefficient)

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
  families : ∀ (F : Nat) scales, P.families[F]? = some scales → FamilyTyped P S F scales
  shared : NamesAgree P S
  implicits : ∀ (g : Nat) t, P.implicits[g]? = some t → Free (S.implicit g) ∧
    WellFormed P S .root (S.implicit g) ∧ (S.implicit g).IsType ∧
    TypedBelow P S R .root false (·.implicit g) t (S.implicit g)
  instances : InstancesGiven P S
  /-- 5.1: the names of the applications of a definition, or of the root binding terms, are
  distinct. A name in the root binding terms may be one in the terms of the root definition, which
  5.1 does not allow: here the path of an instance of the first starts with a segment of its own, so
  it is not that of one of the second. -/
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
  /-- In a usable unit. -/
  | magnitude {n u m} : Fits n → u ∈ m.units → Usable P m.family u m.origins →
      ItemShape (.magnitude n u) (.measure m)
  | range {a b R} : ItemShape a (EndType.base R) → ItemShape b (EndType.base R) →
      ItemShape (.range a b) (.range R)

/-- A request value has the shape of a type. -/
inductive Shape : Given → Ty → Prop
  | item {i E} : ItemShape P i E → Shape (.item i) (.item E)
  | list {is E n} : (∀ ds, E ≠ .inst ds) → (∀ d, E ≠ .row d) → is.length ≤ n →
      (∀ i ∈ is, ItemShape P i E) → Shape (.list is) (.list E n)
  | rows {E n m d} : RowsOf (.list E n) d → m ≤ n → Shape (.rows m) (.list E n)

/-- 7.2: the request is well formed: every key is of open parameters, of types that a request can
give values of, and what it gives is invalid or has the shape of the type of each of them; and it
gives nothing below a row that it does not have. -/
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

/-- The owner for a family of a value of an origin, in a frame: none, or one that has the outcomes
that the path has there. -/
def OwnedBy (Φ : Frame) : Origin → Option Thunk → Prop
  | .none, w => w = none
  | .one π _, w => ∃ ℓ, w = some ℓ ∧ ∀ o, Forces P σ ℓ o ↔ Evaluates P σ Φ π.term o
  | .several, _ => True

/-- An origin in a frame is transported to one in another: the path there has the outcomes that the
path here has. -/
inductive OriginMoves (Φ' Φ : Frame) : Origin → Origin → Prop
  | none : OriginMoves Φ' Φ .none .none
  | one {π' π ds' ds} : ds' ⊆ ds →
      (∀ o, Evaluates P σ Φ' π'.term o ↔ Evaluates P σ Φ π.term o) →
      OriginMoves Φ' Φ (.one π' ds') (.one π ds)
  | several {o} : OriginMoves Φ' Φ o .several

/-- A measure type in a frame is transported to one in another. -/
structure MeasureMoves (Φ' Φ : Frame) (a b : MeasureType) : Prop where
  family : a.family = b.family
  units : b.units ⊆ a.units
  origins : ∀ G, OriginMoves P σ Φ' Φ (a.origins G) (b.origins G)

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
  | intermediate {d O' O} : (∀ G, OriginMoves P σ Φ' Φ (O' G) (O G)) →
      BaseMoves Φ' Φ (.intermediate d O') (.intermediate d O)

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
  /-- A measure of a family. Its owners are of families that the family reaches, ascending. Each is
  a thunk of an instance of one of some definitions `ds`, which are owners that declare the dynamic
  units of the family in the type, and are among those of its origin where that is a path. Every
  family is owned as its origin says. -/
  | measure {Φ q m W} (ds : Nat → Finset Nat) : (W.map (·.1)).Pairwise (· < ·) →
      (∀ x ∈ W, x.1 ∈ P.reach m.family) →
      (∀ x ∈ W, ThunkTyped Φ x.2 (.item (.inst (ds x.1)))) →
      (∀ x ∈ W, ∀ f ∈ ds x.1, Declares P x.1 (P.dyn m.family m.units x.1) f) →
      (∀ x ∈ W, ∀ π among, m.origins x.1 = .one π among → ds x.1 ⊆ among) →
      (∀ G, OwnedBy P σ Φ (m.origins G) (ownerOf W G)) →
      ItemTyped Φ (.measure q (.family m.family) W) (.measure m)
  /-- A measure of a dimension, in the same way, with owners of any dynamic families. -/
  | intermediate {Φ q d O W} (ds : Nat → Finset Nat) : (W.map (·.1)).Pairwise (· < ·) →
      (∀ x ∈ W, ThunkTyped Φ x.2 (.item (.inst (ds x.1)))) →
      (∀ x ∈ W, ∀ f ∈ ds x.1, IsOwner P x.1 f) →
      (∀ x ∈ W, ∀ π among, O x.1 = .one π among → ds x.1 ⊆ among) →
      (∀ G, OwnedBy P σ Φ (O G) (ownerOf W G)) →
      ItemTyped Φ (.measure q (.dimension d) W) (.intermediate d O)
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

/-- The frame is well typed for the scope: its instance is, its variables are bound to thunks of
their types, and these types are well formed in the scope, so that their paths are of variables that
the scope has. The implicit parameters are bound by applications and definitions, which are typed. -/
inductive FrameTyped : Frame → Scope → Prop
  | root : FrameTyped .root .root
  | mk {i ρ Γ} : InstanceTyped i → Γ.definition = some i.definition →
      ρ.length = Γ.binders.length →
      (∀ (k : Nat) ℓ T, ρ[k]? = some ℓ → Γ.binders[k]? = some T → ThunkTyped (.mk i ρ) ℓ T) →
      (∀ (k : Nat) T, Γ.binders[k]? = some T → WellFormed P S Γ T) →
      FrameTyped (.mk i ρ) Γ
  | provider {i ρ Γ} : InstanceTyped i → Γ.definition = some i.definition →
      ρ.length = Γ.binders.length →
      (∀ (k : Nat) ℓ T, ρ[k]? = some ℓ → Γ.binders[k]? = some T →
        ThunkTyped (.provider i ρ) ℓ T) →
      (∀ (k : Nat) T, Γ.binders[k]? = some T → WellFormed P S Γ T) →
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

/-- In a frame, a value is had with a type: by a typed term, by a parameter of a well typed
instance, or by its request value. -/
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
  | measure {q X W} : Fits q → Value.Within (.measure q X W)
  | range {a b o} : Value.Within a → Value.Within b → order a b = some o → o ≠ .gt →
      Value.Within (.range a b)
  | instance {i} : Value.Within (.instance i)
  | index {es : List (Instance × List Part)} : (∀ e ∈ es, ∀ part ∈ e.2, part.Within) →
      Value.Within (.index es)
  | list {ls} : Value.Within (.list ls)

/-- Every value of a site that an evaluation reaches, and every value of an element of a list, is
within the limits. -/
def ValuesWithin : Prop := ProgramTyped P S → RequestTyped P S σ → ∀ s v u, Reached P σ s →
  Derives P σ s (.value v) → Yields P σ v u → u.Within

/-! ## 11. List keys (theorem 9) -/

/-- Every key of an index of a site that an evaluation reaches, or of an element of a list there,
matches some values, and no values match the keys of two of its entries. -/
def KeysKept : Prop := ProgramTyped P S → RequestTyped P S σ → ∀ s v es, Reached P σ s →
  Derives P σ s (.value v) → Yields P σ v (.index es) →
  (∀ e ∈ es, ∃ vs, Matches e.2 vs) ∧ Distinct es

/-! ## 8. Units and owners (theorem 1, its corollaries, and theorem 6) -/

/-- The value is a measure of a family or a dimension with owners, or a range with an end that is
one. -/
inductive HasMeasure : Value → MeasureOf → List (Nat × Thunk) → Prop
  | measure {q X W} : HasMeasure (.measure q X W) X W
  | lower {a b X W} : HasMeasure a X W → HasMeasure (.range a b) X W
  | upper {a b X W} : HasMeasure b X W → HasMeasure (.range a b) X W

/-- What the measures of a type are of: the family of a measure, and of the ends of its ranges, or
the dimension of an intermediate. -/
def Base.measureOf : Base → Option MeasureOf
  | .measure m => some (.family m.family)
  | .range (.measure m) => some (.family m.family)
  | .intermediate d _ => some (.dimension d)
  | _ => none

/-- A measure that a value of a type has, under lists and ranges too, is of the family of the type,
or for an intermediate of its dimension. -/
def MeasuresOfType : Prop := ProgramTyped P S → RequestTyped P S σ → ∀ Φ v u T X W,
  Has P S σ Φ v T → Yields P σ v u → HasMeasure u X W → T.base.measureOf = some X

/-- The owner for a family among owners is an instance. -/
def OwnerIs (W : List (Nat × Thunk)) (G : Nat) (i : Instance) : Prop :=
  ∃ ℓ, ownerOf W G = some ℓ ∧ Forces P σ ℓ (.value (.instance i))

/-- A measure of a type, under lists and ranges too, is of its family, and has owners only for
families that this family reaches. For every family: of origin none it has no owner, and of a path
its owner has the outcomes that the path has, in the frame of the list for an element. An owner that
has a value is a well typed instance, of an owner of the family that declares every dynamic unit of
the type, and of a definition of the origin where that is a path. -/
def OwnersKnown : Prop := ProgramTyped P S → RequestTyped P S σ → ∀ Φ v u T m X W,
  Has P S σ Φ v T → T.base.measured = some m → Yields P σ v u → HasMeasure u X W →
  X = .family m.family ∧ ∀ G, OwnedBy P σ Φ (m.origins G) (ownerOf W G) ∧
    ∀ ℓ, ownerOf W G = some ℓ → G ∈ P.reach m.family ∧ ∀ w, Forces P σ ℓ (.value w) →
      ∃ i, w = .instance i ∧ InstanceTyped P S σ i ∧
        Declares P G (P.dyn m.family m.units G) i.definition ∧
        ∀ π ds, m.origins G = .one π ds → i.definition ∈ ds

/-- The same for an intermediate: for every family, it is owned as its origin says, and an owner
that has a value is a well typed instance of an owner of the family. -/
def IntermediateOwnersKnown : Prop := ProgramTyped P S → RequestTyped P S σ → ∀ Φ q X W d O,
  Has P S σ Φ (.measure q X W) (.item (.intermediate d O)) → ∀ G,
  OwnedBy P σ Φ (O G) (ownerOf W G) ∧
    ∀ ℓ, ownerOf W G = some ℓ → ∀ w, Forces P σ ℓ (.value w) →
      ∃ i, w = .instance i ∧ InstanceTyped P S σ i ∧ IsOwner P G i.definition ∧
        ∀ π ds, O G = .one π ds → i.definition ∈ ds

/-- No operand has an owner for the family: the operands have types that a row of the operator reads
for a result of `X`, and none of these has an origin for the family. -/
def NoOperandHas (Γ : Scope) (op : Operator) (es : List Term) (X : MeasureOf) (G : Nat) : Prop :=
  ∃ Es U, HasTypes P S Γ es Es ∧ MeasureRow P S op es Es X U ∧ ∀ E ∈ Es, E.origins G = .none

/-- A primitive names an owner only for a family that no operand's type has an owner for. Every
owner of a value that it gives is that of the operand that the descriptor names for the family,
whose outcomes the owner of every operand value for that family has; or it is one that the
descriptor names a term for, and then no operand value has an owner for that family. -/
def KeepsOwner : Prop := ProgramTyped P S → RequestTyped P S σ → ∀ Φ Γ op es X η T,
  TermTyped P S σ Φ Γ (.measured op es X η) T →
  (∀ G ω, (G, Taken.named ω) ∈ η → NoOperandHas P S Γ op es X G) ∧
  ∀ q Y W G ℓ, Evaluates P σ Φ (.measured op es X η) (.value (.measure q Y W)) →
    ownerOf W G = some ℓ →
    (∃ j e q' Y' W', (G, Taken.operand j) ∈ η ∧ es[j]? = some e ∧
        Evaluates P σ Φ e (.value (.measure q' Y' W')) ∧ ownerOf W' G = some ℓ ∧
        ∀ e' ∈ es, ∀ q'' Y'' W'' ℓ', Evaluates P σ Φ e' (.value (.measure q'' Y'' W'')) →
          ownerOf W'' G = some ℓ' → ∀ o, Forces P σ ℓ' o ↔ Forces P σ ℓ o) ∨
    (∃ ω, (G, Taken.named ω) ∈ η ∧ ℓ = .term Φ ω ∧
        ∀ e' ∈ es, ∀ q'' Y'' W'', Evaluates P σ Φ e' (.value (.measure q'' Y'' W'')) →
          ownerOf W'' G = none)

/-- The terms that take measures of one family, or intermediates of one dimension. -/
def TakesOneFamily : Term → Prop
  | .primitive op _ => Comparison op ∨
      op ∈ [Operator.add, .subtract, .round, .floor, .ceiling, .range, .member]
  | .measured op _ _ _ => op ∈ [Operator.add, .subtract, .round, .floor, .ceiling, .absolute]
  | .magnitude _ _ _ | .total _ _ _ _ => True
  | .each (.sort _) _ _ | .each (.sum _) _ _ => True
  | _ => False

/-- The measures that such a term reads are of one family, or are intermediates of one dimension.
Those of a magnitude are of the family of its unit, or of the dimension of that family, those of a
sum are of the family that it names, and those of a primitive with a result that is a measure are of
what that result is of. -/
def OneFamily : Prop := ProgramTyped P S → RequestTyped P S σ → ∀ Φ Γ t T o rs,
  TermTyped P S σ Φ Γ t T → TakesOneFamily t → Reads P σ (.term Φ t) o rs →
  ∃ X : MeasureOf,
    (∀ e G u, t = .magnitude e G u → X = .family G ∨ X = .dimension (dimension P S G)) ∧
    (∀ G η e b, t = .total G η e b → X = .family G) ∧
    (∀ op es Y η, t = .measured op es Y η → X = Y) ∧
    ∀ r ∈ rs, ∀ v Y W, r.outcome = .value v → HasMeasure v Y W → Y = X

/-- The ends of a range are of one family, also of one in a list. -/
def RangeFamily : Prop := ProgramTyped P S → RequestTyped P S σ → ∀ Φ v T a b X Y W W',
  Has P S σ Φ v T → Yields P σ v (.range a b) → HasMeasure a X W → HasMeasure b Y W' → X = Y

/-- A measure read for the `j`-th part of a key, also as an end of a range, is of the family that
the key gives that part. -/
def FamilyAt (parts : List KeyPart) (j : Nat) (v : Value) : Prop :=
  ∀ X W, HasMeasure v X W → ∃ part F, parts[j]? = some part ∧ part.kind = .family F ∧ X = .family F

/-- `entry` reads every measure of its key in the family that its type gives the part. -/
def EntryFamily : Prop := ProgramTyped P S → RequestTyped P S σ → ∀ Φ Γ e es ds parts n o rs,
  TermTyped P S σ Φ Γ (.primitive .entry (e :: es)) (.item (.index ds parts n)) →
  Reads P σ (.term Φ (.primitive .entry (e :: es))) o rs →
  ∀ (j : Nat) a v, es[j]? = some a → ⟨.term Φ a, .value v⟩ ∈ rs → FamilyAt parts j v

/-- `lookup` reads every measure of its key in the family that the type of the index gives the
part. -/
def LookupFamily : Prop := ProgramTyped P S → RequestTyped P S σ → ∀ Φ Γ e es T o rs,
  TermTyped P S σ Φ Γ (.primitive .lookup (e :: es)) T →
  Reads P σ (.term Φ (.primitive .lookup (e :: es))) o rs →
  ∃ ds parts n, HasType P S Γ e (.item (.index ds parts n)) ∧
    ∀ (j : Nat) a v, es[j]? = some a → ⟨.term Φ a, .value v⟩ ∈ rs → FamilyAt parts j v

/-- What a measure is of has this dimension. -/
noncomputable def MeasureOf.dim : MeasureOf → Dimension
  | .family F => Meaning.dimension P S F
  | .dimension d => d

/-- The dimension and the base magnitude of a number, a ratio or a measure. -/
inductive Amounts : Value → Dimension → ℚ → Prop
  | number {q} : Amounts (.number q) 0 q
  | ratio {q} : Amounts (.ratio q) 0 q
  | measure {q X W} : Amounts (.measure q X W) (X.dim P S) q

/-- The dimension and the exact base magnitude of a product, a quotient or a power, from those of
its operands. A quotient by zero has none, and neither has a power of zero to a negative exponent
(8.2). -/
inductive Computed : Operator → List (Dimension × ℚ) → Dimension → ℚ → Prop
  | product {a x b y} : Computed .multiply [(a, x), (b, y)] (a + b) (x * y)
  | quotient {a x b y} : y ≠ 0 → Computed .divide [(a, x), (b, y)] (a - b) (x / y)
  | power {a x} {n : Int} : x ≠ 0 ∨ 0 ≤ n →
      Computed .power [(a, x), (0, (n : ℚ))] (n • a) (x ^ n)

/-- The term is the primitive on these operands, with a plain result or a measure. -/
def IsPrimitive (t : Term) (op : Operator) (es : List Term) : Prop :=
  t = .primitive op es ∨ ∃ X η, t = .measured op es X η

/-- A product, quotient or power with a measure operand has the computed dimension and the exact
base magnitude: it is a number when that dimension is empty, and otherwise a measure of it, or of a
family of it. -/
def ProductsExact : Prop := ProgramTyped P S → RequestTyped P S σ → ∀ Φ Γ t T op es vs v,
  TermTyped P S σ Φ Γ t T → IsPrimitive t op es → Scaling op →
  List.Forall₂ (fun e w => Evaluates P σ Φ e (.value w)) es vs →
  (∃ q X W, Value.measure q X W ∈ vs) → Evaluates P σ Φ t (.value v) →
  ∃ amounts d q, List.Forall₂ (fun w a => Amounts P S w a.1 a.2) vs amounts ∧
    Computed op amounts d q ∧ (d = 0 → v = .number q) ∧
    (d ≠ 0 → ∃ X W, v = .measure q X W ∧ X.dim P S = d)

/-- The scale of a unit for owners (3.3, 7.11): the coefficient of its expansion, times the powers
of values of the scale terms of its dynamic units, each greater than zero, and each of the term that
the definition of the owner of its family gives it, in the instance frame of that owner. -/
def IsScale (F u : Nat) (W : List (Nat × Thunk)) (s : ℚ) : Prop :=
  P.unit F u ≠ none ∧ ∃ values : List ℚ,
    List.Forall₂ (fun x t => 0 < t ∧ ∃ i Φ e, OwnerIs P σ W x.1.1 i ∧
      P.scaleTerm x.1 i = some (Φ, e) ∧ Evaluates P σ Φ e (.value (.number t)))
      (P.expansion F u).factors values ∧
    s = (P.expansion F u).coefficient *
      (List.zipWith (fun x t => t ^ x.2) (P.expansion F u).factors values).prod

/-- Every scale that makes a value is one: that of a measure literal, for the owners that it names;
that of a magnitude, for the owners of the value; and those of a request value, for the owners of
its parameter. -/
def ScalesExact : Prop := ProgramTyped P S → RequestTyped P S σ →
  (∀ Φ Γ n F u ω T v, TermTyped P S σ Φ Γ (.quantity n F u ω) T →
    Evaluates P σ Φ (.quantity n F u ω) (.value v) →
    ∃ s, IsScale P σ F u (Φ.named ω) s ∧ v = .measure (n * s) (.family F) (Φ.named ω)) ∧
  (∀ Φ Γ e F u T q X W v, TermTyped P S σ Φ Γ (.magnitude e F u) T →
    Evaluates P σ Φ e (.value (.measure q X W)) →
    Evaluates P σ Φ (.magnitude e F u) (.value v) →
    ∃ s, IsScale P σ F u W s ∧ v = .number (q / s)) ∧
  (∀ i D x p g F ω v, InstanceTyped P S σ i → P.definitionOf i = some D →
    D.parameters[x]? = some p → i.argument x = none → σ (keyOf i p) = some g →
    p.measure = some (F, ω) → Derives P σ (.given i x) (.value v) →
    ∃ s : Nat → ℚ, (∀ u ∈ g.units, IsScale P σ F u (i.frame.named ω) (s u)) ∧
      givenOut σ.instant.offset F (i.frame.named ω) (fun u => .ok (s u)) g = some (.value v))

/-- A site that sizing units of a family for owners reads: the term of the owner of a sizing family,
or the scale term of a dynamic unit of an expansion, in the instance frame of the owner of its
family. -/
def SizingRead (F : Nat) (units : List Nat) (W : List (Nat × Thunk)) (s : Site) : Prop :=
  (∃ u ∈ units, ∃ G ∈ P.sizes F u, ∃ Φ t, ownerOf W G = some (.term Φ t) ∧ s = .term Φ t) ∨
  (∃ u ∈ units, ∃ x ∈ (P.expansion F u).factors, ∃ i Φ t, OwnerIs P σ W x.1.1 i ∧
    P.scaleTerm x.1 i = some (Φ, t) ∧ s = .term Φ t)

/-- Sizing reads nothing else: a measure literal only that, a magnitude that and its operand, and a
request value only that. -/
def ScalesRead : Prop :=
  (∀ Φ n F u ω o rs, Reads P σ (.term Φ (.quantity n F u ω)) o rs →
    ∀ r ∈ rs, SizingRead P σ F [u] (Φ.named ω) r.site) ∧
  (∀ Φ e F u o rs, Reads P σ (.term Φ (.magnitude e F u)) o rs →
    ∀ r ∈ rs, r.site = .term Φ e ∨ ∃ q X W, Evaluates P σ Φ e (.value (.measure q X W)) ∧
      SizingRead P σ F [u] W r.site) ∧
  (∀ i D x p g F ω o rs, P.definitionOf i = some D → D.parameters[x]? = some p →
    σ (keyOf i p) = some g → p.measure = some (F, ω) → Reads P σ (.given i x) o rs →
    ∀ r ∈ rs, SizingRead P σ F g.units (i.frame.named ω) r.site)

/-- All declarations of a family that list a unit say one thing of it, and that is its scale. And
the declarations of a family are connected. -/
def DeclarationsAgree : Prop := ProgramTyped P S →
  ∀ (F : Nat) scales, P.families[F]? = some scales →
  (∀ δ ∈ S.declarations F, ∀ u said, (u, said) ∈ δ →
    (∃ s, P.unit F u = some s ∧ s.said = said) ∧
    ∀ δ' ∈ S.declarations F, ∀ said', (u, said') ∈ δ' → said' = said) ∧
  DeclarationsConnected P S F

/-- A number written in a unit and read back in that unit for the same owners is the same number. -/
def ReadBack : Prop := ∀ Φ Φ' e n F u ω v w,
  Evaluates P σ Φ (.quantity n F u ω) (.value v) → Evaluates P σ Φ' e (.value v) →
  Evaluates P σ Φ' (.magnitude e F u) (.value w) → w = .number n

/-- The unit exists, and every dynamic unit in its expansion finds its scale: its family has an
owner, and where that has a value it is an instance whose definition declares the unit, and the
scale is the term that the definition gives it, in the instance frame of the owner (7.11). -/
def HasScale (F u : Nat) (W : List (Nat × Thunk)) : Prop :=
  P.unit F u ≠ none ∧ ∀ x ∈ (P.expansion F u).factors, ∃ ℓ, ownerOf W x.1.1 = some ℓ ∧
    ∀ w, Forces P σ ℓ (.value w) → ∃ i ds e, w = .instance i ∧
      P.unit x.1.1 x.1.2 = some (.dynamic ds) ∧ (i.definition, e) ∈ ds ∧
      P.scaleTerm x.1 i = some (i.frame, e)

/-- Every scale that is demanded is there: for a measure literal, in the owners that it names; for a
magnitude, in the value's own owners, where the value is of the family of the unit or of its
dimension; and for a request value, in the owners of the parameter. -/
def ScalesFound : Prop := ProgramTyped P S → RequestTyped P S σ →
  (∀ Φ Γ n F u ω T, TermTyped P S σ Φ Γ (.quantity n F u ω) T →
    HasScale P σ F u (Φ.named ω)) ∧
  (∀ Φ Γ e F u q X W T, TermTyped P S σ Φ Γ (.magnitude e F u) T →
    Evaluates P σ Φ e (.value (.measure q X W)) →
    (X = .family F ∨ X = .dimension (dimension P S F)) ∧ HasScale P σ F u W) ∧
  (∀ i D x p g F ω, InstanceTyped P S σ i → P.definitionOf i = some D →
    D.parameters[x]? = some p → i.argument x = none → σ (keyOf i p) = some g →
    p.measure = some (F, ω) → ∀ u ∈ g.units, HasScale P σ F u (i.frame.named ω))

/-- A value reads as a number in a unit: where a magnitude in that unit of a term with this value
has a value, that value is the number. -/
def ReadsAs (F u : Nat) (v : Value) (n : ℚ) : Prop := ∀ Φ e w,
  Evaluates P σ Φ e (.value v) → Evaluates P σ Φ (.magnitude e F u) (.value w) → w = .number n

/-- What a request writes in units reads back from its value: a number in a unit reads as itself,
and a range of two such numbers is a range with ends that read as them, in either order, since a
range puts its ends in order. -/
def ItemReadsBack (F : Nat) : GivenItem → Value → Prop
  | .magnitude n u, v => ReadsAs P σ F u v n
  | .range (.magnitude n u) (.magnitude m t), v => ∃ a b, v = .range a b ∧
      (ReadsAs P σ F u a n ∧ ReadsAs P σ F t b m ∨ ReadsAs P σ F t a m ∧ ReadsAs P σ F u b n)
  | _, _ => True

/-- A number that a request writes in a unit and that is read back in that unit from the request
value is the same number: in a value, in the ends of a range, and in the elements of a list. -/
def ReadBackGiven : Prop := ∀ i D x p g F ω v, P.definitionOf i = some D →
  D.parameters[x]? = some p → i.argument x = none → σ (keyOf i p) = some g →
  p.measure = some (F, ω) → Derives P σ (.given i x) (.value v) →
  (∀ item, g = .item item → ItemReadsBack P σ F item v) ∧
  ∀ items, g = .list items → ∃ values : List Value,
    v = .list (values.map .ready) ∧ List.Forall₂ (ItemReadsBack P σ F) items values

/-! ## 12. Every use of a scale (theorem 6)

`ScalesExact` speaks of calculations that give a value. These speak of every outcome. -/

/-- The values of the scale terms of the dynamic units in the expansion of a unit for owners, in
the order of the expansion: each is that of the term that the definition of the owner of its family
gives the unit, in the instance frame of that owner (7.11). -/
def ScaleValues (F u : Nat) (W : List (Nat × Thunk)) (values : List ℚ) : Prop :=
  List.Forall₂ (fun x t => ∃ i Φ e, OwnerIs P σ W x.1.1 i ∧ P.scaleTerm x.1 i = some (Φ, e) ∧
    Evaluates P σ Φ e (.value (.number t))) (P.expansion F u).factors values

/-- The powers of these values by the exponents of the expansion. -/
noncomputable def scalePowers (F u : Nat) (values : List ℚ) : List ℚ :=
  List.zipWith (fun x t => t ^ x.2) (P.expansion F u).factors values

/-- Every power, and every product of the coefficient with the powers up to one of them, is within
the limit of exact arithmetic (7.11, 8.2). -/
def WithinExact (coefficient : ℚ) (powers : List ℚ) : Prop :=
  (∀ q ∈ powers, Fits q) ∧ ∀ k < powers.length, Fits (coefficient * (powers.take (k + 1)).prod)

/-- The scale of a unit for owners, as a calculation has it (7.11). All of it rests on the values of
the declarers' scale terms: the veto that the scale is not positive, where one of them is at most
zero; the veto of the limit, where all are greater than zero and a power or a product is beyond it;
and otherwise the coefficient times the powers, which is greater than zero. -/
inductive ScaleOf (F u : Nat) (W : List (Nat × Thunk)) : Except Cause ℚ → Prop
  | notPositive {values} : ScaleValues P σ F u W values → (∃ t ∈ values, t ≤ 0) →
      ScaleOf F u W (.error .scaleNotPositive)
  | beyond {values} : ScaleValues P σ F u W values → (∀ t ∈ values, 0 < t) →
      ¬ WithinExact (P.expansion F u).coefficient (scalePowers P F u values) →
      ScaleOf F u W (.error .beyondExact)
  | scale {values s} : ScaleValues P σ F u W values → (∀ t ∈ values, 0 < t) →
      WithinExact (P.expansion F u).coefficient (scalePowers P F u values) →
      s = (P.expansion F u).coefficient * (scalePowers P F u values).prod → 0 < s →
      ScaleOf F u W (.ok s)

/-- What a calculation with a scale `x` comes to: the veto of the scale; or, with a scale `s`, the
value of the number `number s`, and the veto of the limit where that number is beyond it. -/
inductive UsesScale (x : Except Cause ℚ) (number : ℚ → ℚ) (value : ℚ → Value) : Outcome → Prop
  | veto {m} : x = .error m → UsesScale x number value (.veto m)
  | value {s} : x = .ok s → Fits (number s) → UsesScale x number value (.value (value (number s)))
  | beyond {s} : x = .ok s → ¬ Fits (number s) → UsesScale x number value (.veto .beyondExact)

/-- An outcome that comes from what is read: a veto that a read has, or waiting where a read
waits. -/
def FromReads (o : Outcome) (rs : List Read) : Prop :=
  (∃ m, o = .veto m ∧ ∃ r ∈ rs, r.outcome = .veto m) ∨
    (∃ N, o = .waits N ∧ ∃ r ∈ rs, ∃ M, r.outcome = .waits M)

/-- The numbers in units that a request value that is no list writes. -/
def GivenItem.magnitudes : GivenItem → List (ℚ × Nat)
  | .magnitude n u => [(n, u)]
  | .range a b => a.magnitudes ++ b.magnitudes
  | _ => []

/-- The numbers in units that a request value writes. -/
def Given.magnitudes : Given → List (ℚ × Nat)
  | .item i => i.magnitudes
  | .list items => items.flatMap GivenItem.magnitudes
  | _ => []

/-- A range with an end that is not a number in a unit. -/
def GivenItem.Mixed : GivenItem → Prop
  | .range (.magnitude _ _) (.magnitude _ _) => False
  | .range _ _ => True
  | _ => False

/-- A request value that is such a range, or a list with one. -/
def Given.Mixed : Given → Prop
  | .item i => i.Mixed
  | .list items => ∃ i ∈ items, i.Mixed
  | _ => False

/-- Every calculation with a scale, whatever its outcome, a veto too: its outcome comes from what
it reads, or it is that of the scale that the declarers' values give. This is said of a measure
literal, of a magnitude, with the scale for the owners of the value, and of a request value, with a
scale for each of its units. A request value does not wait but for what it reads. One that is vetoed
has the veto of one of its numbers in a unit: that of the scale of the unit, or the limit that the
number times the scale is beyond. The only other veto is that two ends of a range have no ordering,
which no range of two numbers in units has. -/
def ScalesUsed : Prop := ProgramTyped P S → RequestTyped P S σ →
  (∀ Φ Γ n F u ω T o rs, TermTyped P S σ Φ Γ (.quantity n F u ω) T →
    Reads P σ (.term Φ (.quantity n F u ω)) o rs →
    FromReads o rs ∨ ∃ x, ScaleOf P σ F u (Φ.named ω) x ∧
      UsesScale x (n * ·) (fun q => .measure q (.family F) (Φ.named ω)) o) ∧
  (∀ Φ Γ e F u T o rs, TermTyped P S σ Φ Γ (.magnitude e F u) T →
    Reads P σ (.term Φ (.magnitude e F u)) o rs →
    FromReads o rs ∨ ∃ q X W x, Evaluates P σ Φ e (.value (.measure q X W)) ∧
      ScaleOf P σ F u W x ∧ UsesScale x (q / ·) .number o) ∧
  (∀ i D x p g F ω o rs, InstanceTyped P S σ i → P.definitionOf i = some D →
    D.parameters[x]? = some p → i.argument x = none → σ (keyOf i p) = some g → g.Items →
    p.measure = some (F, ω) → Reads P σ (.given i x) o rs →
    FromReads o rs ∨ ∃ s : Nat → Except Cause ℚ,
      (∀ u ∈ g.units, ScaleOf P σ F u (i.frame.named ω) (s u)) ∧
      givenOut σ.instant.offset F (i.frame.named ω) s g = some o ∧
      (∀ N, o ≠ .waits N) ∧
      ∀ m, o = .veto m → (m = .noOrdering ∧ g.Mixed) ∨ ∃ n u, (n, u) ∈ g.magnitudes ∧
        UsesScale (s u) (n * ·) (fun q => .measure q (.family F) (i.frame.named ω)) (.veto m))

/-- A site that calculates with the scale of unit `u` of `F` for owners `W` (7.8, 7.11). -/
inductive ScaleUse : Site → Nat → Nat → List (Nat × Thunk) → Prop
  | quantity {Φ n F u ω} : ScaleUse (.term Φ (.quantity n F u ω)) F u (Φ.named ω)
  | magnitude {Φ e F u q X W} : Evaluates P σ Φ e (.value (.measure q X W)) →
      ScaleUse (.term Φ (.magnitude e F u)) F u W
  | given {i D x p g F ω u} : P.definitionOf i = some D → D.parameters[x]? = some p →
      i.argument x = none → σ (keyOf i p) = some g → p.measure = some (F, ω) → u ∈ g.units →
      ScaleUse (.given i x) F u (i.frame.named ω)

/-- The veto that a scale is not positive comes only from a declarer's value of at most zero: it is
that of a demanded site that reads no veto and calculates with a scale, and the term that an owner
gives a dynamic unit of the expansion of that unit has such a value. -/
def NotPositiveSource : Prop := ProgramTyped P S → RequestTyped P S σ → ∀ s, Reached P σ s →
  Derives P σ s (.veto .scaleNotPositive) →
  ∃ t rs F u W, Demanded P σ s t ∧ Reads P σ t (.veto .scaleNotPositive) rs ∧
    (∀ r ∈ rs, ¬ r.outcome.IsVeto) ∧ ScaleUse P σ t F u W ∧
    ∃ x ∈ (P.expansion F u).factors, ∃ i Φ e v, OwnerIs P σ W x.1.1 i ∧
      P.scaleTerm x.1 i = some (Φ, e) ∧ Evaluates P σ Φ e (.value (.number v)) ∧ v ≤ 0

/-- What an item of a request value becomes, with the scales `s` of the units and the owners `W`
(7.8): a number in a unit becomes the measure of the number times the scale of the unit, of the
family, with the owners, and that product is within the limit. A range becomes the range of what its
ends become, the smaller first (7.12). Of any other item nothing is said here. -/
def ItemScaled (F : Nat) (W : List (Nat × Thunk)) (s : Nat → ℚ) : GivenItem → Value → Prop
  | .magnitude n u, v => Fits (n * s u) ∧ v = .measure (n * s u) (.family F) W
  | .range a b, v => ∃ x y, ItemScaled F W s a x ∧ ItemScaled F W s b y ∧
      ((order x y = some .lt ∨ order x y = some .eq) ∧ v = .range x y ∨
        order x y = some .gt ∧ v = .range y x)
  | _, _ => True

/-- A request value of a parameter of a measure that is a value is made with scales that the
declarers' values give, one for each of its units, and with these every number in a unit becomes its
measure: in a value, in the ends of a range, and in the elements of a list. -/
def GivenScaled : Prop := ProgramTyped P S → RequestTyped P S σ → ∀ i D x p g F ω v,
  InstanceTyped P S σ i → P.definitionOf i = some D → D.parameters[x]? = some p →
  i.argument x = none → σ (keyOf i p) = some g → p.measure = some (F, ω) →
  Derives P σ (.given i x) (.value v) →
  ∃ s : Nat → ℚ, (∀ u ∈ g.units, ScaleOf P σ F u (i.frame.named ω) (.ok (s u))) ∧
    (∀ item, g = .item item → ItemScaled F (i.frame.named ω) s item v) ∧
    ∀ items, g = .list items → ∃ values : List Value,
      v = .list (values.map .ready) ∧
        List.Forall₂ (ItemScaled F (i.frame.named ω) s) items values

/-! ## 13. The keys of indices (theorem 6) -/

/-- A value that is read for a part of a key, of a kind of keys (6.3), and what the part holds of
it: a boolean or a scalar of that kind itself, and of a measure of that family its base
magnitude. -/
inductive KeyBase : Value → KeyKind → Scalar → Prop
  | boolean {b} : KeyBase (.boolean b) .boolean (.boolean b)
  | number {q} : KeyBase (.number q) (.scalar .number) (.number q)
  | ratio {q} : KeyBase (.ratio q) (.scalar .ratio) (.ratio q)
  | text {s} : KeyBase (.text s) (.scalar .text) (.text s)
  | date {d} : KeyBase (.date d) (.scalar .date) (.date d)
  | time {t} : KeyBase (.time t) (.scalar .time) (.time t)
  | measure {q F W} : KeyBase (.measure q (.family F) W) (.family F) (.number q)

/-- A value for a part of a key: one value, or a range of two. -/
inductive KeyValue : Value → KeyPart → Part → Prop
  | one {v kind s} : KeyBase v kind s → KeyValue v ⟨kind, false⟩ (.one s)
  | range {a b kind s t} : KeyBase a kind s → KeyBase b kind t →
      KeyValue (.range a b) ⟨kind, true⟩ (.range s t)

/-- Values for the parts of a key, one each. -/
inductive KeyValues : List Value → List KeyPart → List Part → Prop
  | nil : KeyValues [] [] []
  | cons {v vs p parts k key} : KeyValue v p k → KeyValues vs parts key →
      KeyValues (v :: vs) (p :: parts) (k :: key)

/-- The entry is made for the site: an `entry` that the site demands has the index of this one entry
as its value. Its instance is that of the first operand, and its key is of the values of the others,
which are of the kinds and the families that `parts` give. -/
def MadeFor (s : Site) (parts : List KeyPart) (x : Instance × List Part) : Prop :=
  ∃ Φ a as vs, Demanded P σ s (.term Φ (.primitive .entry (a :: as))) ∧
    Derives P σ (.term Φ (.primitive .entry (a :: as))) (.value (.index [x])) ∧
    Evaluates P σ Φ a (.value (.instance x.1)) ∧
    List.Forall₂ (fun e v => Evaluates P σ Φ e (.value v)) as vs ∧ KeyValues vs parts x.2

/-- Every entry of an index that a term of a reached site has as its value is made for that site by
an `entry`, from values of the kinds and the families that the parts of the type of the term give:
the type of an index gives the family of every part, and its keys hold base magnitudes. -/
def EntriesMade : Prop := ProgramTyped P S → RequestTyped P S σ → ∀ Φ Γ t ds parts n es,
  Reached P σ (.term Φ t) → TermTyped P S σ Φ Γ t (.item (.index ds parts n)) →
  Derives P σ (.term Φ t) (.value (.index es)) → ∀ x ∈ es, MadeFor P σ (.term Φ t) parts x

/-- The keys that `unique` and `index` compare are those of the entries of the values of the body,
one index for each element of the list, and no others. `unique` says whether no two of these
entries conflict, and `index` gives them all, in order, where none do. The body has the type of an
index, and whichever such type it has, every entry is made for the operator from values of the
families that the parts of that type give. -/
def KeysCompared : Prop := ProgramTyped P S → RequestTyped P S σ → ∀ Φ Γ op e b T v,
  op = .unique ∨ op = .index → Reached P σ (.term Φ (.each op e b)) →
  TermTyped P S σ Φ Γ (.each op e b) T → Derives P σ (.term Φ (.each op e b)) (.value v) →
  ∃ ls, ∃ bodies : List (List (Instance × List Part)),
    Derives P σ (.term Φ e) (.value (.list ls)) ∧
    List.Forall₂ (fun ℓ es => Derives P σ (.term (Φ.extend ℓ) b) (.value (.index es))) ls bodies ∧
    (op = .unique → ∃ r, v = .boolean r ∧ (r = true ↔ Distinct bodies.flatten)) ∧
    (op = .index → v = .index bodies.flatten ∧ Distinct bodies.flatten) ∧
    (∃ E n ds parts, HasType P S Γ e (.list E n) ∧
      HasType P S (Γ.bind E) b (.item (.index ds parts 1))) ∧
    ∀ E n ds parts, HasType P S Γ e (.list E n) →
      HasType P S (Γ.bind E) b (.item (.index ds parts 1)) →
      ∀ x ∈ bodies.flatten, MadeFor P σ (.term Φ (.each op e b)) parts x

/-! ## 14. The owners of a sum (3.3) -/

/-- A sum of measures takes the owners that it names, and never another in place of one that an
addend has. It names a term for a family only where the type of the body has no owner for it, or has
as its origin the path that the term spells. The owners of its value are those that it names, and no
others. An owner that an addend has for a family has the outcomes of the owner of the sum, unless
the descriptor says that the sum forgets it, and then the sum has none. -/
def SumKeepsOwner : Prop := ProgramTyped P S → RequestTyped P S σ → ∀ Φ Γ F η e b T,
  TermTyped P S σ Φ Γ (.total F η e b) T →
  (∀ G ω, (G, Taken.named ω) ∈ η → ∃ π E n U O, ω.path = some π ∧
    HasType P S Γ e (.list E n) ∧ HasType P S (Γ.bind E) b (.item (.measure ⟨F, U, O⟩)) ∧
    (O G = .none ∨ ∃ ds, O G = .one π ds)) ∧
  ∀ q Y W, Evaluates P σ Φ (.total F η e b) (.value (.measure q Y W)) →
    (∀ G ℓ, ownerOf W G = some ℓ ↔ ∃ ω, (G, Taken.named ω) ∈ η ∧ ℓ = .term Φ ω) ∧
    ∀ ls k q' Y' W' G ℓ', Evaluates P σ Φ e (.value (.list ls)) → k ∈ ls →
      Evaluates P σ (Φ.extend k) b (.value (.measure q' Y' W')) → ownerOf W' G = some ℓ' →
      (∃ ℓ, ownerOf W G = some ℓ ∧ ∀ o, Forces P σ ℓ' o ↔ Forces P σ ℓ o) ∨
        (ownerOf W G = none ∧ (G, Taken.several) ∈ η)

end Lemma.Meaning
