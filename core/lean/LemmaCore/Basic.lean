module

public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Inverse
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Arctan

/-!
# Syntax and values of the Lemma IR

Transcribes `CORE.md`:
- 2: labels;
- 3.1: values and their bases; 3.2: outcomes and reasons; 3.3: families, owners, origins
  and paths;
- 4.1: types;
- 5.1: programs; 5.2: terms;
- 7.1: thunks, implicit bindings, instances and frames (the values that hold them);
- 7.2: request values and requests;
- 8.1: the primitive interface and the primitive contract; 8.2: the operator table;
- 8.2, 8.3: the messages of the fixed veto sites and the numeric primitives (`NumDef`).

Numbers and ratios are exact rationals (`Rat`). The approximate functions of 8.3 are
defined from the exact real values of Mathlib (`Real`). Dates, times and offsets are
abstract types of a `Carrier`: what they are is fixed by the primitive interface and the
contract (8.1).
-/

@[expose] public section
namespace LemmaCore

/-! ## Labels and indices (`CORE.md` 2) -/

/-- A label: the name of a parameter, a result, a binder or an application (`CORE.md` 2).
Labels are entries of a table of the program; two labels are equal when they are the
same entry. -/
abbrev Label := Nat

/-- A definition, as its index in the program's definitions (`CORE.md` 5.1). -/
abbrev DefId := Nat

/-- A measure family, as its index in the program's families (`CORE.md` 3.3, 5.1). -/
abbrev FamId := Nat

/-- An implicit parameter, as its index in the program's implicits (`CORE.md` 5.1). -/
abbrev ImplId := Nat

/-- The abstract carriers of dates, times and offsets (`CORE.md` 3.4, 8.1). -/
structure Carrier where
  Date : Type
  Time : Type
  Offset : Type

/-! ## Kinds (`CORE.md` 3.1, 4.1) -/

/-- Scalar kinds `k` (`CORE.md` 4.1). -/
inductive Kind where
  | number | ratio | text | date | time

/-- The scalar kinds of range ends and of the ordered types: `k ∈ { number, ratio, date,
time }` (`CORE.md` 4.1). -/
inductive RKind where
  | number | ratio | date | time

def RKind.kind : RKind → Kind
  | .number => .number
  | .ratio => .ratio
  | .date => .date
  | .time => .time

/-- The kinds `k ∈ { number, ratio }` of a sum descriptor `ζ` (`CORE.md` 5.2). -/
inductive NKind where
  | number | ratio

def NKind.kind : NKind → Kind
  | .number => .number
  | .ratio => .ratio

/-- The kind `kd` of a measure family (`CORE.md` 3.3). -/
inductive FamKind where
  | plain | duration | calendar

/-! ## Literals (`CORE.md` 5.2) -/

/-- A scalar or boolean literal `c` (`CORE.md` 5.2). -/
inductive Lit (C : Carrier) where
  | bool (b : Bool)
  | num (q : Rat)
  | ratio (q : Rat)
  | text (s : String)
  | date (d : C.Date)
  | time (t : C.Time)

/-- The kind of a scalar literal; a boolean has none. -/
def Lit.kind? {C : Carrier} : Lit C → Option Kind
  | .bool _ => none
  | .num _ => some .number
  | .ratio _ => some .ratio
  | .text _ => some .text
  | .date _ => some .date
  | .time _ => some .time

/-! ## Paths and origins (`CORE.md` 3.3) -/

/-- The root `r` of a path: a parameter, a result or an element binder (`CORE.md` 3.3). -/
inductive Root where
  | param (x : Label)
  | result (r : Label)
  | binder (y : Label)

def Root.label : Root → Label
  | .param x => x
  | .result r => r
  | .binder y => y

/-- A segment `l⟨D̄⟩` of a path: a field label with its definition set (`CORE.md` 3.3). -/
structure Seg where
  label : Label
  defs : List DefId

/-- A path `π ::= self | r.l₁⟨D̄₁⟩…lₙ⟨D̄ₙ⟩` (`CORE.md` 3.3). -/
inductive Path where
  | self
  | read (r : Root) (segs : List Seg)

/-- A path without its definition sets: what origin equality compares (`CORE.md` 3.3). -/
inductive EPath where
  | self
  | read (r : Root) (labels : List Label)

def Path.erase : Path → EPath
  | .self => .self
  | .read r segs => .read r (segs.map (·.label))

/-- Two paths are equal as origins when they have the same root and the same labels; the
definition sets do not take part (`CORE.md` 3.3). -/
def Path.Same (π π' : Path) : Prop := π.erase = π'.erase

/-- A path mentions the element binder `y` when its root is `y`. -/
def Path.mentions (y : Label) : Path → Prop
  | .read (.binder y') _ => y' = y
  | _ => False

/-- An origin `o ::= · | one(π) | several` (`CORE.md` 3.3). -/
inductive Origin where
  | dot
  | one (π : Path)
  | several

/-- Origin equality (`CORE.md` 3.3). -/
inductive Origin.Same : Origin → Origin → Prop where
  | dot : Origin.Same .dot .dot
  | one {π π' : Path} : π.Same π' → Origin.Same (.one π) (.one π')
  | several : Origin.Same .several .several

def Origin.mentions (y : Label) : Origin → Prop
  | .one π => π.mentions y
  | _ => False

/-! ## Types (`CORE.md` 4.1) -/

/-- A unit of a family, as its index in the family's units (`CORE.md` 3.3). -/
abbrev UnitIdx := Nat

/-- Range end types `R ::= scalar(k) | measure(F, U, o)`, `k ∈ { number, ratio, date, time }`;
they are also the ordered types (`CORE.md` 4.1). The unit set `U` is a set of units of `F`,
written as a list. -/
inductive RTy where
  | scalar (k : RKind)
  | measure (F : FamId) (U : List UnitIdx) (o : Origin)

/-- Types `T ::= boolean | scalar(k) | measure(F, U, o) | range(R) | list(T) | inst(D̄)`
(`CORE.md` 4.1). -/
inductive Ty where
  | boolean
  | scalar (k : Kind)
  | measure (F : FamId) (U : List UnitIdx) (o : Origin)
  | range (R : RTy)
  | list (T : Ty)
  | inst (ds : List DefId)

def RTy.toTy : RTy → Ty
  | .scalar k => .scalar k.kind
  | .measure F U o => .measure F U o

def RTy.mapOrigin (f : Origin → Origin) : RTy → RTy
  | .scalar k => .scalar k
  | .measure F U o => .measure F U (f o)

/-- Maps every origin of a type, under lists and ranges too. -/
def Ty.mapOrigin (f : Origin → Origin) : Ty → Ty
  | .boolean => .boolean
  | .scalar k => .scalar k
  | .measure F U o => .measure F U (f o)
  | .range R => .range (R.mapOrigin f)
  | .list T => .list (T.mapOrigin f)
  | .inst ds => .inst ds

/-- The measure types of a type, as family, unit set and origin, under lists and ranges
too. -/
def Ty.measures : Ty → List (FamId × List UnitIdx × Origin)
  | .measure F U o => [(F, U, o)]
  | .range (.measure F U o) => [(F, U, o)]
  | .list T => T.measures
  | _ => []

/-- The origins of a type, under lists and ranges too. -/
def Ty.origins (T : Ty) : List Origin := T.measures.map (·.2.2)

/-- The families of a type, under lists and ranges too. -/
def Ty.families (T : Ty) : List FamId := T.measures.map (·.1)

/-- A type contains an instance type. -/
def Ty.hasInst : Ty → Bool
  | .inst _ => true
  | .list T => T.hasInst
  | _ => false

/-- A type has no origin `one(π)`. -/
def Ty.NoOne (T : Ty) : Prop := ∀ π, Origin.one π ∉ T.origins

/-! ## Terms (`CORE.md` 5.2) -/

/-- The owner `ω ::= none | π` of a measure literal and of a fresh result (`CORE.md` 5.2). -/
inductive Owner where
  | none
  | path (π : Path)

/-- The result descriptor `ρ ::= plain | keep(j) | loose(F) | fresh(G, ω)` of a primitive
(`CORE.md` 5.2). `j` counts operands from 1. -/
inductive Desc where
  | plain
  | keep (j : Nat)
  | loose (F : FamId)
  | fresh (G : FamId) (ω : Owner)

/-- The result descriptor `ζ ::= k | own(F, ω) | loose(F)` of a sum (`CORE.md` 5.2). -/
inductive SumDesc where
  | kind (k : NKind)
  | own (F : FamId) (ω : Owner)
  | loose (F : FamId)

/-- A unit named with its family. `e in u` names its unit this way, because the ranking
(`CORE.md` 6.2) reads the node of `u` without a typing derivation. -/
structure UnitRef where
  fam : FamId
  idx : UnitIdx

/-- A literal argument `κ ::= n u | range(n₁ u₁, n₂ u₂)`, in units of the family of the
parameter it binds (`CORE.md` 5.2). -/
inductive LitArg where
  | lit (n : Rat) (u : UnitIdx)
  | range (n₁ : Rat) (u₁ : UnitIdx) (n₂ : Rat) (u₂ : UnitIdx)

/-- The kind `vk ::= user | computation` of a veto term (`CORE.md` 5.2). -/
inductive VetoKind where
  | user | computation

/-- The direction `dir ::= asc | desc` of a sort (`CORE.md` 5.2). -/
inductive Dir where
  | asc | desc

/-- The primitive operators of the operator table (`CORE.md` 8.2). -/
inductive Op where
  | add | sub | mod | mul | div | pow | abs
  | round | floor | ceil
  | sqrt | sin | cos | tan | asin | acos | atan | log | exp
  | lt | le | gt | ge | is | not
  | toNumber | toRatio | toTime | textLength
  | shiftDuration | shiftCalendar | spanDuration | spanCalendar
  | calendarYear | calendarMonth | calendarWeek

/-- Terms `e` (`CORE.md` 5.2). -/
inductive Term (C : Carrier) where
  /-- `c`: a scalar or boolean literal. -/
  | lit (c : Lit C)
  /-- `lit(n, F, u, ω)`: magnitude `n` in unit `u` of `F`, with owner `ω`. -/
  | measLit (n : Rat) (F : FamId) (u : UnitIdx) (ω : Owner)
  /-- `x`: a parameter. -/
  | param (x : Label)
  /-- `r`: a result. -/
  | result (r : Label)
  /-- `y`: an element binder. -/
  | binder (y : Label)
  /-- `?g`: an implicit read. -/
  | implicit (g : ImplId)
  /-- `e.l⟨D̄⟩`: projection of field `l`; `D̄` the definitions `e` may be an instance of. -/
  | project (e : Term C) (l : Label) (ds : List DefId)
  /-- `f[n](x̄ = ē; z̄ = κ̄) with ?ḡ := ē'`: application of `f` named `n`. `args` pairs each
  parameter label `xᵢ` with `eᵢ`, `lits` each `zⱼ` with `κⱼ`, and `provs` each implicit
  `gₖ` (an `ImplId`) with `e'ₖ`. Both term lists are written `List (Nat × Term C)`, one
  nested type, as `Label` and `ImplId` are both `Nat`. -/
  | apply (f : DefId) (n : Label) (args : List (Nat × Term C)) (lits : List (Label × LitArg))
      (provs : List (Nat × Term C))
  /-- `prim(op, ē, ρ)`. -/
  | prim (op : Op) (es : List (Term C)) (ρ : Desc)
  /-- `e in u`. -/
  | inUnit (e : Term C) (u : UnitRef)
  /-- `range(e₁, e₂)`. -/
  | range (e₁ e₂ : Term C)
  /-- `lower(e)`. -/
  | lower (e : Term C)
  /-- `upper(e)`. -/
  | upper (e : Term C)
  /-- `member(e, e')`. -/
  | member (e e' : Term C)
  /-- `and(ē)`. -/
  | and (es : List (Term C))
  /-- `or(ē)`. -/
  | or (es : List (Term C))
  /-- `choose(e₀; c₁ ⇒ e₁; …; cₙ ⇒ eₙ)`: default `e₀`, branches in order, the last true
  wins. -/
  | choose (e₀ : Term C) (bs : List (Term C × Term C))
  /-- `veto(vk, m)`. -/
  | veto (vk : VetoKind) (m : String)
  /-- `is_veto(e)`. -/
  | isVeto (e : Term C)
  /-- `[e₁, …, eₙ]`. -/
  | list (es : List (Term C))
  /-- `e₁ ++ e₂`. -/
  | append (e₁ e₂ : Term C)
  /-- `map(e, y. e')`. -/
  | map (e : Term C) (y : Label) (e' : Term C)
  /-- `filter(e, y. c)`. -/
  | filter (e : Term C) (y : Label) (c : Term C)
  /-- `sort(e, y. e', dir)`. -/
  | sort (e : Term C) (y : Label) (e' : Term C) (dir : Dir)
  /-- `find(e, y. c)`. -/
  | find (e : Term C) (y : Label) (c : Term C)
  /-- `any(e, y. c)`. -/
  | any (e : Term C) (y : Label) (c : Term C)
  /-- `all(e, y. c)`. -/
  | all (e : Term C) (y : Label) (c : Term C)
  /-- `sum(e, y. e', ζ)`. -/
  | sum (e : Term C) (y : Label) (e' : Term C) (ζ : SumDesc)
  /-- `product(e, y. e')`. -/
  | product (e : Term C) (y : Label) (e' : Term C)
  /-- `top(e, e')`. -/
  | top (e e' : Term C)
  /-- `first(e)`. -/
  | first (e : Term C)
  /-- `last(e)`. -/
  | last (e : Term C)

namespace Term
variable {C : Carrier}

/-- The immediate subterms of a term. A measure literal's owner path and a descriptor's
owner path are paths, not subterms. -/
def children : Term C → List (Term C)
  | .project e _ _ | .inUnit e _ | .lower e | .upper e | .isVeto e | .first e | .last e => [e]
  | .apply _ _ args _ provs => args.map (·.2) ++ provs.map (·.2)
  | .prim _ es _ | .and es | .or es | .list es => es
  | .range a b | .member a b | .append a b | .top a b => [a, b]
  | .choose e₀ bs => e₀ :: bs.flatMap (fun b => [b.1, b.2])
  | .map e _ b | .filter e _ b | .sort e _ b _ | .find e _ b | .any e _ b | .all e _ b
  | .sum e _ b _ | .product e _ b => [e, b]
  | _ => []

/-- The immediate subterms except the providers of an application. -/
def plainChildren : Term C → List (Term C)
  | .apply _ _ args _ _ => args.map (·.2)
  | t => t.children

/-- The list operand, binder and body of a list operator with a binder (`CORE.md` 5.2). -/
def listOp? : Term C → Option (Term C × Label × Term C)
  | .map e y b | .filter e y b | .sort e y b _ | .find e y b | .any e y b | .all e y b
  | .sum e y b _ | .product e y b => some (e, y, b)
  | _ => none

/-- A list operator, with or without a binder (`CORE.md` 5.2). -/
def IsListOp (t : Term C) : Prop :=
  (∃ e y b, t.listOp? = some (e, y, b)) ∨ (∃ a b, t = .top a b) ∨ (∃ e, t = .first e)
    ∨ (∃ e, t = .last e) ∨ (∃ a b, t = .append a b)

mutual
/-- The labels of the element binders of the list operators in a term, one entry per
operator. -/
def binders : Term C → List Label
  | .project e _ _ | .inUnit e _ | .lower e | .upper e | .isVeto e | .first e | .last e =>
      e.binders
  | .apply _ _ args _ provs => bindersArgs args ++ bindersArgs provs
  | .prim _ es _ | .and es | .or es | .list es => bindersList es
  | .range a b | .member a b | .append a b | .top a b => a.binders ++ b.binders
  | .choose e₀ bs => e₀.binders ++ bindersBranches bs
  | .map e y b | .filter e y b | .sort e y b _ | .find e y b | .any e y b | .all e y b
  | .sum e y b _ | .product e y b => e.binders ++ y :: b.binders
  | _ => []

def bindersList : List (Term C) → List Label
  | [] => []
  | e :: es => e.binders ++ bindersList es

def bindersArgs : List (Nat × Term C) → List Label
  | [] => []
  | (_, e) :: es => e.binders ++ bindersArgs es

def bindersBranches : List (Term C × Term C) → List Label
  | [] => []
  | (c, e) :: bs => c.binders ++ e.binders ++ bindersBranches bs
end

end Term

def Root.toTerm {C : Carrier} : Root → Term C
  | .param x => .param x
  | .result r => .result r
  | .binder y => .binder y

/-- The term a path `r.l₁⟨D̄₁⟩…lₙ⟨D̄ₙ⟩` spells: the read of `r` followed by the projections
(`CORE.md` 3.3). `self` is not a term; its rule is the path rule of 7.9. -/
def Path.spell {C : Carrier} (r : Root) (segs : List Seg) : Term C :=
  segs.foldl (fun e s => .project e s.label s.defs) r.toTerm

/-- The path a term spells, when it is a read followed by projections. -/
def Term.asPath? {C : Carrier} : Term C → Option (Root × List Seg)
  | .param x => some (.param x, [])
  | .result r => some (.result r, [])
  | .binder y => some (.binder y, [])
  | .project e l ds => (e.asPath?).map (fun p => (p.1, p.2 ++ [⟨l, ds⟩]))
  | _ => none

/-! ## Programs (`CORE.md` 5.1) -/

/-- A predicate `(y. c, m)` of a refinement (`CORE.md` 4.4). -/
structure Pred (C : Carrier) where
  binder : Label
  cond : Term C
  msg : String

/-- A parameter `x : T [:= e] refine φ` (`CORE.md` 5.1). -/
structure Param (C : Carrier) where
  name : Label
  ty : Ty
  default : Option (Term C)
  refine : List (Pred C)

/-- A result `l : T = e` (`CORE.md` 5.1). -/
structure Result (C : Carrier) where
  name : Label
  ty : Ty
  body : Term C

/-- A definition `def D (p̄; r̄) with ?g₁ := e₁, …, ?gₘ := eₘ` (`CORE.md` 5.1). -/
structure Def (C : Carrier) where
  params : List (Param C)
  results : List (Result C)
  providers : List (ImplId × Term C)

/-- The scale `s ::= q | D₁ ↦ e₁, …, Dₘ ↦ eₘ` of a unit (`CORE.md` 3.3, 5.1): a literal in
`ℚ` (a literal unit), or its declarers `Dⱼ`, each with a scale term `eⱼ` of `Dⱼ` (a dynamic
unit). The declarers are a non-empty set, written as a list (`WellTyped.families`). -/
inductive Scale (C : Carrier) where
  | lit (s : Rat)
  | dyn (decls : List (DefId × Term C))

/-- A unit `u = s` of a family: its name and its scale (`CORE.md` 5.1). -/
structure FamUnit (C : Carrier) where
  name : Label
  scale : Scale C

/-- A family `F : kind kd, units u₁ = s₁, …, uₙ = sₙ` (`CORE.md` 5.1). -/
structure Family (C : Carrier) where
  kind : FamKind
  units : List (FamUnit C)

/-- A root binding `b ::= instant | e` (`CORE.md` 5.1). -/
inductive RootBinding (C : Carrier) where
  | instant
  | term (e : Term C)

/-- An implicit `?g : T, root binding b` (`CORE.md` 5.1). -/
structure Implicit (C : Carrier) where
  ty : Ty
  root : RootBinding C

/-- A program `(def̄, families, implicits)` (`CORE.md` 5.1), with the indices of `?now` and
`?effective` (`CORE.md` 6.4, 9). -/
structure Program (C : Carrier) where
  defs : List (Def C)
  families : List (Family C)
  implicits : List (Implicit C)
  now : ImplId
  effective : ImplId

namespace Def
variable {C : Carrier}

def param? (d : Def C) (x : Label) : Option (Param C) := d.params.find? (·.name == x)

def result? (d : Def C) (r : Label) : Option (Result C) := d.results.find? (·.name == r)

def paramTy? (d : Def C) (x : Label) : Option Ty := (d.param? x).map (·.ty)

def resultTy? (d : Def C) (r : Label) : Option Ty := (d.result? r).map (·.ty)

/-- The declared type of field `l`: a parameter or a result of the definition. -/
def fieldTy? (d : Def C) (l : Label) : Option Ty := (d.paramTy? l).or (d.resultTy? l)

/-- The labels of the parameters. -/
def paramNames (d : Def C) : List Label := d.params.map (·.name)

end Def

namespace Family
variable {C : Carrier}

/-- The scale of unit `u`. -/
def scale? (fam : Family C) (u : UnitIdx) : Option (Scale C) := (fam.units[u]?).map (·.scale)

/-- `u` is a literal unit of the family. -/
def UnitLiteral (fam : Family C) (u : UnitIdx) : Prop := ∃ s, fam.scale? u = some (.lit s)

/-- `u` is a dynamic unit of the family. -/
def UnitDynamic (fam : Family C) (u : UnitIdx) : Prop := ∃ ds, fam.scale? u = some (.dyn ds)

/-- `D` is a declarer of the dynamic unit `u`, with the scale term `e` (`CORE.md` 3.3). -/
def Declares (fam : Family C) (D : DefId) (u : UnitIdx) (e : Term C) : Prop :=
  ∃ ds, fam.scale? u = some (.dyn ds) ∧ (D, e) ∈ ds

/-- `D` is an owner of the family: a declarer of one of its dynamic units (`CORE.md` 3.3). -/
def Owner (fam : Family C) (D : DefId) : Prop := ∃ u e, fam.Declares D u e

/-- `D` is an owner of the family that declares every dynamic unit of `U` (`CORE.md` 4.3,
7.13). -/
def OwnerFor (fam : Family C) (U : List UnitIdx) (D : DefId) : Prop :=
  fam.Owner D ∧ ∀ u ∈ U, fam.UnitDynamic u → ∃ e, fam.Declares D u e

/-- A family with a dynamic unit is dynamic (`CORE.md` 3.3). -/
def Dynamic (fam : Family C) : Prop := ∃ u, fam.UnitDynamic u

/-- A family without a dynamic unit is static (`CORE.md` 3.3). -/
def Static (fam : Family C) : Prop := ¬ fam.Dynamic

/-- `U` is a non-empty set of units of the family (`CORE.md` 4.1, 4.3). -/
def UnitSet (fam : Family C) (U : List UnitIdx) : Prop := U ≠ [] ∧ ∀ u ∈ U, u < fam.units.length

/-- `U` holds a literal unit of the family (`CORE.md` 4.2, 4.3). -/
def HasLiteral (fam : Family C) (U : List UnitIdx) : Prop := ∃ u ∈ U, fam.UnitLiteral u

end Family

namespace Program
variable {C : Carrier}

def def? (P : Program C) (D : DefId) : Option (Def C) := P.defs[D]?

def fam? (P : Program C) (F : FamId) : Option (Family C) := P.families[F]?

def impl? (P : Program C) (g : ImplId) : Option (Implicit C) := P.implicits[g]?

def implTy? (P : Program C) (g : ImplId) : Option Ty := (P.impl? g).map (·.ty)

def paramTy? (P : Program C) (f : DefId) (x : Label) : Option Ty :=
  (P.def? f).bind (·.paramTy? x)

def resultTy? (P : Program C) (f : DefId) (r : Label) : Option Ty :=
  (P.def? f).bind (·.resultTy? r)

def fieldTy? (P : Program C) (D : DefId) (l : Label) : Option Ty :=
  (P.def? D).bind (·.fieldTy? l)

/-- The scale terms that `D` declares (`CORE.md` 6.2, 7.2). -/
def scaleTerms (P : Program C) (D : DefId) : List (Term C) :=
  P.families.flatMap (fun fam => fam.units.flatMap (fun un => match un.scale with
    | .dyn ds => (ds.filter (·.1 == D)).map (·.2)
    | .lit _ => []))

/-- The terms of a definition `D`: its default terms, predicates, result bodies, provider
terms, and the scale terms `D` declares (`CORE.md` 6.2, 7.2). -/
def defTerms (P : Program C) (D : DefId) : List (Term C) :=
  let own : List (Term C) := match P.def? D with
    | some d =>
        d.params.flatMap (fun p => p.default.toList ++ p.refine.map (·.cond))
          ++ d.results.map (·.body) ++ d.providers.map (·.2)
    | none => []
  own ++ P.scaleTerms D

/-- The root binding terms (`CORE.md` 5.1). -/
def rootTerms (P : Program C) : List (Term C) :=
  P.implicits.filterMap (fun ι => match ι.root with | .term e => some e | .instant => none)

/-- The terms of a context: of a definition, or the root binding terms for `none` (the
root scope, `CORE.md` 6.3). -/
def ctxTerms (P : Program C) : Option DefId → List (Term C)
  | some D => P.defTerms D
  | none => P.rootTerms

/-- The terms of a context that are not provider terms of a definition: its default terms,
predicates, result bodies and declared scale terms, or the root binding terms for `none`. -/
def plainTerms (P : Program C) : Option DefId → List (Term C)
  | some D =>
      (match P.def? D with
        | some d =>
            d.params.flatMap (fun p => p.default.toList ++ p.refine.map (·.cond))
              ++ d.results.map (·.body)
        | none => []) ++ P.scaleTerms D
  | none => P.rootTerms

end Program

/-! ## Request keys and instance paths (`CORE.md` 5.3, 7.2) -/

/-- A segment of an instance path: a label or a position (`CORE.md` 5.3). A label is never
equal to a position. -/
inductive KeySeg where
  | label (l : Label)
  | pos (j : Nat)

/-- An instance path, and a request key: an instance path followed by a parameter
(`CORE.md` 5.3). -/
abbrev Key := List KeySeg

/-! ## Values, thunks, instances and frames (`CORE.md` 3.1, 7.1) -/

mutual
  /-- Values `v` (`CORE.md` 3.1). -/
  inductive Value (C : Carrier) where
    | bool (b : Bool)
    | num (q : Rat)
    | ratio (q : Rat)
    | text (s : String)
    | date (d : C.Date)
    | time (t : C.Time)
    /-- `meas(q, F, w)`: base magnitude `q` of family `F`, owner `w`. -/
    | meas (q : Rat) (F : FamId) (w : Option (Inst C))
    /-- `range(v_lo, v_hi)`. -/
    | range (lo hi : Value C)
    /-- `list(ℓ̄)`. -/
    | list (ℓs : List (Thunk C))
    /-- `inst(i)`. -/
    | inst (i : Inst C)

  /-- A thunk: a ready value, or a term with the frame it is evaluated in (`CORE.md` 7.1). -/
  inductive Thunk (C : Carrier) where
    | ready (v : Value C)
    | term (e : Term C) (Φ : Frame C)

  /-- An implicit binding: a thunk, or the marker `root` (`CORE.md` 7.1). -/
  inductive IBind (C : Carrier) where
    | root
    | thunk (ℓ : Thunk C)

  /-- A bound parameter of an instance: a thunk, or a literal argument `κ` (`CORE.md` 7.1). -/
  inductive Bound (C : Carrier) where
    | thunk (ℓ : Thunk C)
    | lit (κ : LitArg)

  /-- An instance `inst(f, p, A, E)`: definition `f`, path `p`, bound parameters `A`, and the
  implicit bindings `E` it received (`CORE.md` 7.1). -/
  inductive Inst (C : Carrier) where
    | mk (f : DefId) (p : Key) (A : List (Label × Bound C)) (E : List (ImplId × IBind C))

  /-- A frame `Φ = (i, E, B)`: instance, implicit bindings, element bindings (`CORE.md` 7.1). -/
  inductive Frame (C : Carrier) where
    | mk (i : Inst C) (E : List (ImplId × IBind C)) (B : List (Label × Thunk C))
end

namespace Inst
variable {C : Carrier}
def def_ : Inst C → DefId | .mk f _ _ _ => f
def path : Inst C → Key | .mk _ p _ _ => p
def args : Inst C → List (Label × Bound C) | .mk _ _ A _ => A
def env : Inst C → List (ImplId × IBind C) | .mk _ _ _ E => E

/-- The instance frame `(i, E_f ++ E, [])` of `i = inst(f, p, A, E)`, where `E_f` binds each
provider `?g := e` of `f`'s definition `d` to the thunk of `e` in `(i, E, [])`
(`CORE.md` 7.1). -/
def frame (d : Def C) (i : Inst C) : Frame C :=
  .mk i (d.providers.map (fun p => (p.1, .thunk (.term p.2 (.mk i i.env [])))) ++ i.env) []
end Inst

namespace Frame
variable {C : Carrier}
def inst : Frame C → Inst C | .mk i _ _ => i
def env : Frame C → List (ImplId × IBind C) | .mk _ E _ => E
def binders : Frame C → List (Label × Thunk C) | .mk _ _ B => B

/-- The nearest binding of an implicit: the first in `E` (`CORE.md` 7.1). -/
def implicit? (Φ : Frame C) (g : ImplId) : Option (IBind C) := Φ.env.lookup g

/-- The nearest binding of an element binder: the last in `B` (`CORE.md` 7.1). -/
def binder? (Φ : Frame C) (y : Label) : Option (Thunk C) := Φ.binders.reverse.lookup y
end Frame

namespace Value
variable {C : Carrier}

/-- The base of a value: `base(meas(q, F, w)) = num(q)`, every other value itself
(`CORE.md` 3.1). -/
def base : Value C → Value C
  | .meas q _ _ => .num q
  | v => v

/-- The kind of a scalar; other values have none (`CORE.md` 3.1). -/
def kind? : Value C → Option Kind
  | .num _ => some .number
  | .ratio _ => some .ratio
  | .text _ => some .text
  | .date _ => some .date
  | .time _ => some .time
  | _ => none

end Value

def Lit.toValue {C : Carrier} : Lit C → Value C
  | .bool b => .bool b
  | .num q => .num q
  | .ratio q => .ratio q
  | .text s => .text s
  | .date d => .date d
  | .time t => .time t

/-! ## Outcomes and reasons (`CORE.md` 3.2) -/

/-- Veto reasons (`CORE.md` 3.2). The keys of `missing` are a set, written as a list. -/
inductive Reason where
  | missing (K : List Key)
  | computation (m : String)
  | invalidData (k : Key) (m : String)
  | user (m : String)

/-- Outcomes `out ::= val(v) | veto(r)` (`CORE.md` 3.2). -/
inductive Outcome (C : Carrier) where
  | val (v : Value C)
  | veto (r : Reason)

/-! ## Requests (`CORE.md` 7.2) -/

/-- A request value: a boolean or a scalar; a magnitude `n` in a unit `u`; a range of two
such values; a list of such values; or a row count `n` (`CORE.md` 7.2). -/
inductive ReqVal (C : Carrier) where
  | lit (c : Lit C)
  | mag (n : Rat) (u : UnitIdx)
  | range (a b : ReqVal C)
  | list (vs : List (ReqVal C))
  | rows (n : Nat)

/-- A request: a root definition `f₀`, an instant `t`, and a finite map from keys to
request values, given as its entries (`CORE.md` 7.2). -/
structure Request (C : Carrier) where
  root : DefId
  instant : C.Date
  values : List (Key × ReqVal C)

/-! ## The operator table (`CORE.md` 8.2) -/

/-- The kind of a base operand or result of a primitive: a boolean, a scalar of kind `k`,
or a range of scalars of kind `k` (`CORE.md` 8.2). -/
inductive BKind where
  | boolean
  | scalar (k : Kind)
  | range (k : RKind)

def BKind.toTy : BKind → Ty
  | .boolean => .boolean
  | .scalar k => .scalar k
  | .range k => .range (.scalar k)

/-- A base value has a base kind. -/
inductive Value.HasBKind {C : Carrier} : Value C → BKind → Prop where
  | bool {b : Bool} : Value.HasBKind (.bool b) .boolean
  | scalar {v : Value C} {k : Kind} : v.kind? = some k → Value.HasBKind v (.scalar k)
  | range {lo hi : Value C} {k : RKind} : lo.kind? = some k.kind → hi.kind? = some k.kind →
      Value.HasBKind (.range lo hi) (.range k)

/-- The operator table: `OpRow op ks b` when `op` takes base operands of kinds `ks` to a
result of kind `b` (`CORE.md` 8.2). One constructor per row. -/
inductive OpRow : Op → List BKind → BKind → Prop where
  /-- `add`, `sub`, `mod`: `(number, number)`, `(ratio, ratio)`, the operands' kind. -/
  | addSubMod {op : Op} {k : NKind} : op ∈ [.add, .sub, .mod] →
      OpRow op [.scalar k.kind, .scalar k.kind] (.scalar k.kind)
  /-- `mul`: `(number, number)`, `(number, ratio)`, `(ratio, number)`, `number`. -/
  | mulNumber {a b : NKind} :
      (a, b) ∈ [(.number, .number), (.number, .ratio), (.ratio, .number)] →
      OpRow .mul [.scalar a.kind, .scalar b.kind] (.scalar .number)
  /-- `mul`: `(ratio, ratio)`, `ratio`. -/
  | mulRatio : OpRow .mul [.scalar .ratio, .scalar .ratio] (.scalar .ratio)
  /-- `div`: `(number, number)`, `(number, ratio)`, `number`. -/
  | divNumber {b : NKind} : OpRow .div [.scalar .number, .scalar b.kind] (.scalar .number)
  /-- `div`: `(ratio, number)`, `(ratio, ratio)`, `ratio`. -/
  | divRatio {b : NKind} : OpRow .div [.scalar .ratio, .scalar b.kind] (.scalar .ratio)
  /-- `pow`: `(number, number)`, `(number, ratio)`, `number`. -/
  | powNumber {b : NKind} : OpRow .pow [.scalar .number, .scalar b.kind] (.scalar .number)
  /-- `pow`: `(ratio, number)`, `(ratio, ratio)`, `ratio`. -/
  | powRatio {b : NKind} : OpRow .pow [.scalar .ratio, .scalar b.kind] (.scalar .ratio)
  /-- `abs`: `(k)`, `k ∈ { number, ratio }`, `k`. -/
  | abs {k : NKind} : OpRow .abs [.scalar k.kind] (.scalar k.kind)
  /-- `round`, `floor`, `ceil`: `(k)` or `(k, k)` with a step, `k ∈ { number, ratio }`, `k`. -/
  | round {op : Op} {k : NKind} {ks : List BKind} : op ∈ [.round, .floor, .ceil] →
      (ks = [.scalar k.kind] ∨ ks = [.scalar k.kind, .scalar k.kind]) →
      OpRow op ks (.scalar k.kind)
  /-- `sqrt`, `sin`, `cos`, `tan`, `asin`, `acos`, `atan`, `log`, `exp`: `(number)`, `number`. -/
  | approx {op : Op} : op ∈ [.sqrt, .sin, .cos, .tan, .asin, .acos, .atan, .log, .exp] →
      OpRow op [.scalar .number] (.scalar .number)
  /-- `lt`, `le`, `gt`, `ge`: `(k, k)`, `k` ordered, `boolean`. -/
  | order {op : Op} {k : RKind} : op ∈ [.lt, .le, .gt, .ge] →
      OpRow op [.scalar k.kind, .scalar k.kind] .boolean
  /-- `is`: `(boolean, boolean)`, `boolean`. -/
  | isBool : OpRow .is [.boolean, .boolean] .boolean
  /-- `is`: `(k, k)` for every kind `k`, `boolean`. -/
  | isScalar {k : Kind} : OpRow .is [.scalar k, .scalar k] .boolean
  /-- `not`: `(boolean)`, `boolean`. -/
  | not : OpRow .not [.boolean] .boolean
  /-- `to_number`: `(ratio)`, `number`. -/
  | toNumber : OpRow .toNumber [.scalar .ratio] (.scalar .number)
  /-- `to_ratio`: `(number)`, `ratio`. -/
  | toRatio : OpRow .toRatio [.scalar .number] (.scalar .ratio)
  /-- `to_time`: `(date)`, `time`. -/
  | toTime : OpRow .toTime [.scalar .date] (.scalar .time)
  /-- `text_length`: `(text)`, `number`. -/
  | textLength : OpRow .textLength [.scalar .text] (.scalar .number)
  /-- `shift_duration`, `shift_calendar`: `(date, number)`, `date`. -/
  | shift {op : Op} : op ∈ [.shiftDuration, .shiftCalendar] →
      OpRow op [.scalar .date, .scalar .number] (.scalar .date)
  /-- `span_duration`, `span_calendar`: `(range(date))`, `number`. -/
  | span {op : Op} : op ∈ [.spanDuration, .spanCalendar] →
      OpRow op [.range .date] (.scalar .number)
  /-- `calendar_year`, `calendar_month`, `calendar_week`: `(date)`, `range(date)`. -/
  | calendar {op : Op} : op ∈ [.calendarYear, .calendarMonth, .calendarWeek] →
      OpRow op [.scalar .date] (.range .date)

/-! ## Messages of the fixed veto sites (`CORE.md` 3.2, 8.2, 8.3) -/

def msgNoOrdering : String := "the values have no ordering"
def msgScale : String := "the scale of the unit is not positive"
def msgEmpty : String := "the list is empty"
def msgCount : String := "the count is not a whole number"
def msgNoMatch : String := "no element matches"
def msgDivZero : String := "division by zero"
def msgLimit : String := "beyond the limit of exact arithmetic"
def msgList : String := "the list is too long"
def msgStep : String := "the step is not positive"
def msgDomain : String := "outside the domain of the function"
def msgMicros : String := "the seconds are not a whole number of microseconds"
def msgMonths : String := "the months are not a whole number"
def msgDateRange : String := "the date is out of range"

/-! ## The numeric primitives (`CORE.md` 8.2, 8.3) -/

/-- What a numeric primitive gives on rationals: a rational, or `computation(m)`. -/
inductive NumOut where
  | val (q : ℚ)
  | computation (m : String)

/-- The limit of exact arithmetic (`CORE.md` 8.2, 8.3): a result whose numerator or
denominator has more than 32,768 bits vetoes with `computation("beyond the limit of exact
arithmetic")`. -/
def NumOut.limit (q : ℚ) : NumOut :=
  if q.num.natAbs < 2 ^ 32768 ∧ q.den < 2 ^ 32768 then .val q else .computation msgLimit

/-- The limit on the length of a list that `++` makes (`CORE.md` 7.10): 2^20 elements. -/
def maxList : ℕ := 2 ^ 20

/-- `round` to an integer: the nearest integer, an exact half away from zero
(`CORE.md` 8.2). -/
def roundHalfAway (q : ℚ) : ℤ := if 0 ≤ q then ⌊q + 1 / 2⌋ else -⌊-q + 1 / 2⌋

/-- Rounding by `R` with a step `s` (`CORE.md` 8.2): to the whole multiple `s · R(q / s)`
when `s > 0`, exact in ℚ; otherwise `computation("the step is not positive")`. -/
def stepRound (R : ℚ → ℤ) (q s : ℚ) : NumOut :=
  if 0 < s then .val (s * R (q / s)) else .computation msgStep

/-- The value `q` of an approximate function whose exact real value is `r` (`CORE.md` 8.3):
`r` itself when it is rational; otherwise `N / 10^28`, with `N` the integer nearest to
`r · 10^28`. -/
def Approx (r : ℝ) (q : ℚ) : Prop :=
  (q : ℝ) = r ∨
    ((∀ q' : ℚ, (q' : ℝ) ≠ r) ∧ ∃ N : ℤ, q = N / 10 ^ 28 ∧ |r * 10 ^ 28 - N| < 1 / 2)

/-- The result of an approximate function whose exact real value is `r` (`CORE.md` 8.3):
its value, under the limit of exact arithmetic. -/
def ApproxOut (r : ℝ) (o : NumOut) : Prop := ∃ q, Approx r q ∧ o = .limit q

/-- `x ^ y` (`CORE.md` 8.2, 8.3). With an integer exponent: exact in ℚ, and `0` to a
negative exponent is `computation("division by zero")`. With `y = p/q` in lowest terms and
`q > 1`, the approximate function on its domain: `x > 0`; `x = 0` with `y > 0`, where the
result is `0` (`y < 0` is `computation("division by zero")`); `x < 0` with `q` odd, where
the value is the real root `(-1)^p · |x|^y`. Every other operand is outside the domain. -/
def PowDef (x y : ℚ) (o : NumOut) : Prop :=
  if y.den = 1 then
    o = if x = 0 ∧ y.num < 0 then .computation msgDivZero else .limit (x ^ y.num)
  else if 0 < x then ApproxOut ((x : ℝ) ^ (y : ℝ)) o
  else if x = 0 then o = if 0 < y then .val 0 else .computation msgDivZero
  else if y.den % 2 = 1 then ApproxOut ((-1 : ℝ) ^ y.num * |(x : ℝ)| ^ (y : ℝ)) o
  else o = .computation msgDomain

/-- An approximate function `f` on its domain `dom` (`CORE.md` 8.3): outside it,
`computation("outside the domain of the function")`. -/
def OnDomain (dom : Prop) [Decidable dom] (r : ℝ) (o : NumOut) : Prop :=
  if dom then ApproxOut r o else o = .computation msgDomain

/-- The numeric primitives on the rationals of their operands (`CORE.md` 8.2, 8.3):
`NumDef op q̄ out`. The rational arithmetic (`mod` floored), the rounding, `abs`, `to_number`
and `to_ratio` of 8.2, and the approximate functions of 8.3, with angles in radians and
`log` the natural logarithm. No other operator is numeric. -/
def NumDef : Op → List ℚ → NumOut → Prop
  | .add, [a, b], o => o = .limit (a + b)
  | .sub, [a, b], o => o = .limit (a - b)
  | .mul, [a, b], o => o = .limit (a * b)
  | .div, [a, b], o => o = if b = 0 then .computation msgDivZero else .limit (a / b)
  | .mod, [a, b], o => o = if b = 0 then .computation msgDivZero else .limit (a - b * ⌊a / b⌋)
  | .pow, [a, b], o => PowDef a b o
  | .abs, [a], o => o = .val |a|
  | .round, [a], o => o = .val (roundHalfAway a)
  | .round, [a, s], o => o = stepRound roundHalfAway a s
  | .floor, [a], o => o = .val ⌊a⌋
  | .floor, [a, s], o => o = stepRound Int.floor a s
  | .ceil, [a], o => o = .val ⌈a⌉
  | .ceil, [a, s], o => o = stepRound Int.ceil a s
  | .sqrt, [x], o => OnDomain (0 ≤ x) (Real.sqrt x) o
  | .exp, [x], o => ApproxOut (Real.exp x) o
  | .log, [x], o => OnDomain (0 < x) (Real.log x) o
  | .sin, [x], o => ApproxOut (Real.sin x) o
  | .cos, [x], o => ApproxOut (Real.cos x) o
  | .tan, [x], o => ApproxOut (Real.tan x) o
  | .asin, [x], o => OnDomain (-1 ≤ x ∧ x ≤ 1) (Real.arcsin x) o
  | .acos, [x], o => OnDomain (-1 ≤ x ∧ x ≤ 1) (Real.arccos x) o
  | .atan, [x], o => ApproxOut (Real.arctan x) o
  | .toNumber, [a], o => o = .val a
  | .toRatio, [a], o => o = .val a
  | _, _, _ => False

/-! ## The calendar (`CORE.md` 3.4, 8.4) -/

/-- A year is a leap year of the Gregorian calendar. -/
def LeapYear (y : ℤ) : Prop := y % 4 = 0 ∧ (y % 100 ≠ 0 ∨ y % 400 = 0)

instance (y : ℤ) : Decidable (LeapYear y) := by unfold LeapYear; infer_instance

/-- The number of days of month `m` of year `y`. -/
def monthDays (y m : ℤ) : ℤ :=
  if m = 2 then (if LeapYear y then 29 else 28)
  else if m = 4 ∨ m = 6 ∨ m = 9 ∨ m = 11 then 30 else 31

/-- The days of year `y` before month `m`. -/
def daysBeforeMonth (y m : ℤ) : ℤ :=
  ((List.range 12).map (fun i : ℕ => if (i : ℤ) + 1 < m then monthDays y (i + 1) else 0)).sum

/-- The number of day `d` of month `m` of year `y`, counted from `0` at 0001-01-01. -/
def dayNumber (y m d : ℤ) : ℤ :=
  365 * (y - 1) + (y - 1) / 4 - (y - 1) / 100 + (y - 1) / 400 + daysBeforeMonth y m + (d - 1)

/-- Day number `n` is day `d` of month `m` of year `y`. -/
def IsCivil (n y m d : ℤ) : Prop :=
  1 ≤ m ∧ m ≤ 12 ∧ 1 ≤ d ∧ d ≤ monthDays y m ∧ n = dayNumber y m d

/-- The microseconds of a day. -/
def dayMicros : ℤ := 86400000000

/-- The end of the representable dates, the years 0001 to 9999 (`CORE.md` 3.4), in
microseconds from 0001-01-01. -/
def endMicros : ℤ := dayNumber 10000 1 1 * dayMicros

/-- `l'` is the wall clock `l`, in microseconds from 0001-01-01, moved by `n` months, with
the day clamped to the last day of the target month and the time of day kept
(`CORE.md` 8.4). -/
def ShiftMonths (l n l' : ℤ) : Prop :=
  ∃ y m d y' m', IsCivil (l / dayMicros) y m d ∧ 1 ≤ m' ∧ m' ≤ 12 ∧
    12 * y' + m' = 12 * y + m + n ∧
    l' = dayNumber y' m' (min d (monthDays y' m')) * dayMicros + l % dayMicros

/-- The first day of the year, month or week containing day number `n`, and the first day
of the next (`CORE.md` 8.4). Weeks start on Monday, as day `0`, 0001-01-01, does. -/
def CalendarSpan : Op → ℤ → ℤ → ℤ → Prop
  | .calendarYear, n, a, b => ∃ y m d, IsCivil n y m d ∧ a = dayNumber y 1 1 ∧
      b = dayNumber (y + 1) 1 1
  | .calendarMonth, n, a, b => ∃ y m d, IsCivil n y m d ∧ a = dayNumber y m 1 ∧
      b = a + monthDays y m
  | .calendarWeek, n, a, b => a = n - n % 7 ∧ b = a + 7
  | _, _, _, _ => False

/-! ## The primitive interface and contract (`CORE.md` 8.1) -/

/-- What a primitive returns: `val(v)` or `computation(m)` (`CORE.md` 8.1). -/
inductive PrimOut (C : Carrier) where
  | val (v : Value C)
  | computation (m : String)

/-- The rational of a base value of kind `number` or `ratio`. -/
def Value.rat? {C : Carrier} : Value C → Option ℚ
  | .num q | .ratio q => some q
  | _ => none

/-- A numeric result as a primitive result of the row's result kind `b`: `ratio(q)` for
`ratio`, `num(q)` for `number`. -/
def NumOut.toPrim {C : Carrier} (b : BKind) : NumOut → PrimOut C
  | .val q => .val (match b with
      | .scalar .ratio => .ratio q
      | _ => .num q)
  | .computation m => .computation m

/-- The primitive interface (`CORE.md` 8.1). -/
structure Prim (C : Carrier) where
  /-- `apply(op, v̄)`: the primitive `op` on the base values `v̄`. -/
  apply : Op → List (Value C) → PrimOut C
  /-- The ordering of two base values of one ordered kind; `none` where it is not defined. -/
  compare : Value C → Value C → Option Ordering
  /-- Equality on booleans and on scalars of one kind. -/
  equal : Value C → Value C → Bool
  /-- The wall clock of a date in its offset, in microseconds from 0001-01-01: the start of
  the day for a calendar day (`CORE.md` 3.4). -/
  dateLocal : C.Date → ℤ
  /-- A date is a calendar day, not an instant (`CORE.md` 3.4). -/
  isDay : C.Date → Bool
  /-- The time of day of a time, in microseconds from midnight (`CORE.md` 3.4). -/
  timeLocal : C.Time → ℤ
  /-- An offset from UTC, in microseconds (`CORE.md` 3.4). -/
  offsetMicros : C.Offset → ℤ
  /-- The offset a date carries, if any (`CORE.md` 3.4). -/
  dateOffset : C.Date → Option C.Offset
  /-- The offset a time carries, if any (`CORE.md` 3.4). -/
  timeOffset : C.Time → Option C.Offset
  /-- Placing a date without an offset in an offset (`CORE.md` 3.4). -/
  placeDate : C.Offset → C.Date → C.Date
  /-- Placing a time without an offset in an offset (`CORE.md` 3.4). -/
  placeTime : C.Offset → C.Time → C.Time

namespace Prim
variable {C : Carrier}

/-- `base(a) ≤ base(b)` by the ordering of the interface. -/
def Le (pr : Prim C) (a b : Value C) : Prop :=
  pr.compare a.base b.base = some .lt ∨ pr.compare a.base b.base = some .eq

/-- The date `d` is the instant `u`, in microseconds of UTC from 0001-01-01: it carries an
offset, which its wall clock is ahead by (`CORE.md` 3.4). -/
def Instant (pr : Prim C) (d : C.Date) (u : ℤ) : Prop :=
  ∃ o, pr.dateOffset d = some o ∧ u = pr.dateLocal d - pr.offsetMicros o

/-- A date primitive whose result is the date with wall clock `l`, a calendar day exactly
when `day`, in the offset of `d`; `computation("the date is out of range")` when that is
not representable (`CORE.md` 3.4, 8.4). -/
def DateOut (pr : Prim C) (d : C.Date) (l : ℤ) (day : Bool) (o : PrimOut C) : Prop :=
  if 0 ≤ l ∧ l < endMicros then
    ∃ d', o = .val (.date d') ∧ pr.dateLocal d' = l ∧ pr.isDay d' = day ∧
      pr.dateOffset d' = pr.dateOffset d
  else o = .computation msgDateRange

/-- The interface's description of its ordering, equality and placement (`CORE.md` 3.4,
8.1). -/
structure Interface (pr : Prim C) : Prop where
  /-- The ordering on numbers and on ratios is the order of ℚ (`CORE.md` 3.1). -/
  compare_num : ∀ a b, pr.compare (.num a) (.num b) = some (Ord.compare a b)
  compare_ratio : ∀ a b, pr.compare (.ratio a) (.ratio b) = some (Ord.compare a b)
  /-- The ordering is defined on dates. -/
  compare_date : ∀ a b, (pr.compare (.date a) (.date b)).isSome
  /-- The ordering is defined on two times exactly when their offsets are equal. -/
  compare_time : ∀ a b,
    (pr.compare (.time a) (.time b)).isSome ↔ pr.timeOffset a = pr.timeOffset b
  /-- A date is representable; a calendar day is the start of its day; a time is a time of
  day; equal offsets are the same number of microseconds. -/
  date_range : ∀ d, 0 ≤ pr.dateLocal d ∧ pr.dateLocal d < endMicros
  day_start : ∀ d, pr.isDay d = true → pr.dateLocal d % dayMicros = 0
  time_range : ∀ t, 0 ≤ pr.timeLocal t ∧ pr.timeLocal t < dayMicros
  /-- Dates that carry an offset are ordered as instants. -/
  compare_instant : ∀ a b u v, pr.Instant a u → pr.Instant b v →
    pr.compare (.date a) (.date b) = some (Ord.compare u v)
  /-- Times of one offset are ordered by their times of day. -/
  compare_local : ∀ a b, pr.timeOffset a = pr.timeOffset b →
    pr.compare (.time a) (.time b) = some (Ord.compare (pr.timeLocal a) (pr.timeLocal b))
  /-- Equality is structural on booleans, numbers, ratios and texts. -/
  equal_bool : ∀ a b, pr.equal (.bool a) (.bool b) = true ↔ a = b
  equal_num : ∀ a b, pr.equal (.num a) (.num b) = true ↔ a = b
  equal_ratio : ∀ a b, pr.equal (.ratio a) (.ratio b) = true ↔ a = b
  equal_text : ∀ a b, pr.equal (.text a) (.text b) = true ↔ a = b
  /-- Two dates are equal when each is at or before the other. -/
  equal_date : ∀ a b, pr.equal (.date a) (.date b) = true ↔
    (pr.Le (.date a) (.date b) ∧ pr.Le (.date b) (.date a))
  /-- Two times are equal when their offsets and their times of day are equal. -/
  equal_time : ∀ a b, pr.equal (.time a) (.time b) = true ↔
    (pr.timeOffset a = pr.timeOffset b ∧ pr.compare (.time a) (.time b) = some .eq)
  /-- A date without an offset placed in `o` carries `o`; a date with an offset keeps it. -/
  place_date : ∀ o d, pr.dateOffset d = none → pr.dateOffset (pr.placeDate o d) = some o
  keep_date : ∀ o d, (pr.dateOffset d).isSome → pr.placeDate o d = d
  /-- Placing keeps the wall clock. -/
  place_date_local : ∀ o d, pr.dateLocal (pr.placeDate o d) = pr.dateLocal d ∧
    pr.isDay (pr.placeDate o d) = pr.isDay d
  place_time_local : ∀ o t, pr.timeLocal (pr.placeTime o t) = pr.timeLocal t
  /-- A time without an offset placed in `o` carries `o`; a time with an offset keeps it. -/
  place_time : ∀ o t, pr.timeOffset t = none → pr.timeOffset (pr.placeTime o t) = some o
  keep_time : ∀ o t, (pr.timeOffset t).isSome → pr.placeTime o t = t

/-- An ordering operator's result on an ordering read by `t`, and `computation("the values
have no ordering")` where the ordering is not defined (`CORE.md` 8.2). -/
def ordOut (t : Ordering → Bool) : Option Ordering → PrimOut C
  | some c => .val (.bool (t c))
  | none => .computation msgNoOrdering

/-- The primitive contract (`CORE.md` 8.1): soundness, definition and flatness. The
definition part fixes every primitive. -/
structure Contract (pr : Prim C) : Prop where
  /-- Soundness: a primitive applied to operands of the kinds the operator table admits
  returns `val(v)` with `v` of the stated kind, or `computation(m)`. -/
  apply_sound : ∀ op ks b vs, OpRow op ks b → vs.length = ks.length →
    (∀ p ∈ vs.zip ks, p.1.HasBKind p.2) →
    (∃ m, pr.apply op vs = .computation m) ∨ (∃ v, pr.apply op vs = .val v ∧ v.HasBKind b)
  /-- Soundness: every range a primitive returns has `base(lo) ≤ base(hi)`. -/
  range_sound : ∀ op vs lo hi, pr.apply op vs = .val (.range lo hi) → pr.Le lo hi
  /-- Soundness: the ordering is a total preorder on each ordered kind where it is defined:
  reflexive where defined, reversed by swapping, and transitive on defined comparisons, so
  that an undefined comparison (across kinds, or two times with different offsets) is no
  premise. -/
  compare_refl : ∀ a, (pr.compare a a).isSome → pr.compare a a = some .eq
  compare_swap : ∀ a b, pr.compare b a = (pr.compare a b).map Ordering.swap
  compare_trans : ∀ a b c, pr.Le a b → pr.Le b c → pr.Le a c
  /-- Definition: on operands of the kinds the operator table admits, the rational
  arithmetic, the rounding, `abs`, `to_number` and `to_ratio` (8.2) and the approximate
  functions (8.3) are `NumDef`, as values of the row's result kind. -/
  numeric : ∀ op ks b vs qs o, OpRow op ks b → vs.length = ks.length →
    (∀ p ∈ vs.zip ks, p.1.HasBKind p.2) → vs.mapM Value.rat? = some qs → NumDef op qs o →
    pr.apply op vs = o.toPrim b
  /-- Definition: `lt`, `le`, `gt` and `ge` on two scalars of one ordered kind follow the
  ordering, and give `computation("the values have no ordering")` where it is not defined,
  as on two times with different offsets (8.2). -/
  order : ∀ (k : RKind) a b, a.kind? = some k.kind → b.kind? = some k.kind →
    pr.apply .lt [a, b] = ordOut (· == .lt) (pr.compare a b) ∧
    pr.apply .le [a, b] = ordOut (· != .gt) (pr.compare a b) ∧
    pr.apply .gt [a, b] = ordOut (· == .gt) (pr.compare a b) ∧
    pr.apply .ge [a, b] = ordOut (· != .lt) (pr.compare a b)
  /-- Definition: `is` on two booleans or on two scalars of one kind is their equality, so
  `false` on two times with different offsets (8.2). -/
  equality : ∀ a b,
    ((∃ x y, a = .bool x ∧ b = .bool y) ∨ ∃ k, a.kind? = some k ∧ b.kind? = some k) →
    pr.apply .is [a, b] = .val (.bool (pr.equal a b))
  /-- Definition: `not` is negation (8.2). -/
  not : ∀ x, pr.apply .not [.bool x] = .val (.bool (!x))
  /-- Definition: `shift_duration(d, n)` is the instant `n` seconds after `d`, and vetoes
  when `n` is not a whole number of microseconds (8.4). -/
  shift_duration : ∀ d n,
    (∀ k : ℤ, n * 1000000 = k →
      pr.DateOut d (pr.dateLocal d + k) false (pr.apply .shiftDuration [.date d, .num n])) ∧
    ((∀ k : ℤ, n * 1000000 ≠ k) →
      pr.apply .shiftDuration [.date d, .num n] = .computation msgMicros)
  /-- Definition: `shift_calendar(d, n)` is `d` moved by `n` months, a calendar day again
  when `d` is one, and vetoes when `n` is not a whole number (8.4). -/
  shift_calendar : ∀ d n,
    (∀ (k : ℤ) l, n = k → ShiftMonths (pr.dateLocal d) k l →
      pr.DateOut d l (pr.isDay d) (pr.apply .shiftCalendar [.date d, .num n])) ∧
    ((∀ k : ℤ, n ≠ k) → pr.apply .shiftCalendar [.date d, .num n] = .computation msgMonths)
  /-- Definition: `span_duration(range(a, b))` is the seconds from `a` to `b` (8.4). -/
  span_duration : ∀ a b u v, pr.Instant a u → pr.Instant b v → pr.Le (.date a) (.date b) →
    pr.apply .spanDuration [.range (.date a) (.date b)] = .val (.num ((v - u : ℤ) / 1000000))
  /-- Definition: `span_calendar(range(a, b))` is the greatest `n` with
  `shift_calendar(a, n) ≤ b` (8.4). -/
  span_calendar : ∀ a b, (pr.dateOffset a).isSome → (pr.dateOffset b).isSome →
    pr.Le (.date a) (.date b) →
    ∃ n : ℤ, pr.apply .spanCalendar [.range (.date a) (.date b)] = .val (.num n) ∧
      (∃ d, pr.apply .shiftCalendar [.date a, .num n] = .val (.date d) ∧
        pr.Le (.date d) (.date b)) ∧
      ∀ (m : ℤ) d, pr.apply .shiftCalendar [.date a, .num m] = .val (.date d) →
        pr.Le (.date d) (.date b) → m ≤ n
  /-- Definition: `text_length(s)` is the number of Unicode code points of `s` (8.4). -/
  text_length : ∀ s, pr.apply .textLength [.text s] = .val (.num s.length)
  /-- Definition: `to_time(d)` is the time of day of `d` with its offset (8.4). -/
  to_time : ∀ d, ∃ t, pr.apply .toTime [.date d] = .val (.time t) ∧
    pr.timeLocal t = pr.dateLocal d % dayMicros ∧ pr.timeOffset t = pr.dateOffset d
  /-- Definition: `calendar_year`, `calendar_month` and `calendar_week` of `d` are the range
  from the first day of the year, month or week containing `d` to the first day of the next,
  calendar days in the offset of `d`; a day that is not representable vetoes (8.4). -/
  calendar : ∀ op d a b, CalendarSpan op (pr.dateLocal d / dayMicros) a b →
    if 0 ≤ a ∧ b * dayMicros < endMicros then
      ∃ lo hi, pr.apply op [.date d] = .val (.range (.date lo) (.date hi)) ∧
        pr.dateLocal lo = a * dayMicros ∧ pr.dateLocal hi = b * dayMicros ∧
        pr.isDay lo = true ∧ pr.isDay hi = true ∧
        pr.dateOffset lo = pr.dateOffset d ∧ pr.dateOffset hi = pr.dateOffset d
    else pr.apply op [.date d] = .computation msgDateRange
  /-- Definition: `shift_duration` keeps the offset of its date (8.4). -/
  shift_offset : ∀ d n d', pr.apply .shiftDuration [.date d, .num n] = .val (.date d') →
    pr.dateOffset d' = pr.dateOffset d
  /-- Definition: for a date `d` with an offset, `shift_duration(d, 1/1000000)`, when it is
  a date, is the least date after `d`: instants have a resolution of one microsecond (3.4,
  8.4). -/
  micro_next : ∀ d d', (pr.dateOffset d).isSome →
    pr.apply .shiftDuration [.date d, .num (1 / 1000000)] = .val (.date d') →
    pr.compare (.date d) (.date d') = some .lt ∧
      ∀ x, pr.compare (.date d) (.date x) = some .lt → pr.compare (.date d') (.date x) ≠ some .gt
  /-- Definition: for a date `d` with an offset, `shift_duration(d, 1/1000000)` vetoes only
  when no date in `d`'s offset is after `d`, its result being outside the representable
  dates (3.4, 8.4). -/
  micro_last : ∀ d m, (pr.dateOffset d).isSome →
    pr.apply .shiftDuration [.date d, .num (1 / 1000000)] = .computation m →
    ∀ x, pr.dateOffset x = pr.dateOffset d → pr.compare (.date d) (.date x) ≠ some .lt
  /-- Definition: for dates `s ≤ b ≤ t` where `s` has an offset and `t` has the offset of
  `s`, `span_duration` gives the seconds `n` from `s` to `b`, and `shift_duration(s, n)` is
  the instant of `b` (8.4). -/
  span_shift : ∀ s b t, (pr.dateOffset s).isSome → pr.dateOffset t = pr.dateOffset s →
    pr.Le (.date s) (.date b) → pr.Le (.date b) (.date t) →
    ∃ n b', pr.apply .spanDuration [.range (.date s) (.date b)] = .val (.num n) ∧
      pr.apply .shiftDuration [.date s, .num n] = .val (.date b') ∧
      pr.compare (.date b') (.date b) = some .eq
  /-- Flatness: a primitive returns a boolean, a scalar, or a range of two scalars. -/
  flat : ∀ op vs v, pr.apply op vs = .val v →
    (∃ b, v = .bool b) ∨ (v.kind?).isSome
      ∨ (∃ lo hi, v = .range lo hi ∧ (lo.kind?).isSome ∧ (hi.kind?).isSome)

end Prim

end LemmaCore
