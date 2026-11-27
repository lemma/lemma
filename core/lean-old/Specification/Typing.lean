import Specification.Frames

/-! The types of values, of outcomes and of frames (`CORE.md` 7.13). -/

open Aeneas Aeneas.Std Result

namespace Lemma.Specification

open evaluation.values evaluation.answer ir.program evaluation.request planning planning.rejections planning.layout

/-! ## Places -/

/-- A place is valid: its term is of the scope of its frame. -/
def Valid (p : Program) (frames : List Frame) (pl : Place) : Prop :=
  ∃ frame node, frames[pl.frame.val]? = some frame ∧ p.terms.val[pl.term.val]? = some node ∧
    frame.scope = node.scope

/-- Where a place is in the order of evaluation: by rank, then by depth among providers, then by
instance, a later one before, then by layer. -/
structure Key where
  rank : Nat
  depth : Nat
  layer : Nat
  inst : Nat

/-- A place of the first key is evaluated before one of the second. -/
def Key.Below (a b : Key) : Prop :=
  a.rank < b.rank ∨ (a.rank = b.rank ∧ (a.depth < b.depth ∨ (a.depth = b.depth ∧
    (b.inst < a.inst ∨ (a.inst = b.inst ∧ a.layer < b.layer)))))

/-- The level of a term, in the ranking of its program. -/
noncomputable def levelAt (p : Program) (e : Usize) : planning.ranking.Level :=
  match (rankingOf p).terms.val[e.val]? with
  | some l => l
  | none => ⟨0#usize, 0#usize⟩

noncomputable def keyOf (p : Program) (e : Usize) (frame : Frame) : Key :=
  ⟨(levelAt p e).rank.val, frame.depth.val, (levelAt p e).layer.val, frame.instance.val⟩

/-- The key of a place. -/
noncomputable def keyAt (p : Program) (frames : List Frame) (pl : Place) : Key :=
  match frames[pl.frame.val]? with
  | some f => keyOf p pl.term f
  | none => ⟨0, 0, 0, 0⟩

/-! ## Values (7.13) -/

/-- 7.13: the definition is an owner of the family of a measure type, and it declares every dynamic
unit of the type. -/
def Declares (p : Program) (m : MeasureType) (d : Usize) : Prop :=
  IsOwner p m.family d ∧ ∀ u ∈ m.units.val, IsDeclared p m.family u d

/-- 7.13: the owner of a value of a measure type (3.3) is an instance of an owner of the family that
declares every dynamic unit of the type. -/
def OwnerIs (p : Program) (frames : List Frame) (m : MeasureType) (owner : Option Usize) : Prop :=
  match m.owned with
  | .None => owner = none
  | .By path => ∃ w f d, owner = some w ∧ frames[w.val]? = some f ∧
      scopeAt p f = some (.Definition d) ∧ Declares p m d ∧ d ∈ path.definitions.val
  | .Several => ∀ w, owner = some w → ∃ f d, frames[w.val]? = some f ∧
      scopeAt p f = some (.Definition d) ∧ Declares p m d

/-- An end of a range as a value. -/
def endItem : End → Item
  | .Number q => .Number q
  | .Ratio q => .Ratio q
  | .Date d => .Date d
  | .Time t => .Time t
  | .Measure m => .Measure m

/-- 3.1: the ends of a range are in order. -/
def OrderedRange (x : evaluation.values.Range) : Prop :=
  ∃ o, compareVals (endVal x.lower) (endVal x.upper) = some o ∧ o ≠ .gt

/-- 7.13: an end of a kind of keys. -/
inductive EndIs : End → KeyKind → Prop
  | number {q} : Exact q → EndIs (.Number q) .Number
  | ratio {q} : Exact q → EndIs (.Ratio q) .Ratio
  | date {d} : Calendar.ValidDate d → EndIs (.Date d) .Date
  | time {t} : Calendar.ValidTime t → EndIs (.Time t) .Time
  | measure {q family} : Exact q → EndIs (.Number q) (.Measure family)

/-- 7.13: a part of a key. A range of a key contains some value. -/
inductive PartIs : KeyItem → KeyPart → Prop
  | boolean {b} : PartIs (.Boolean b) ⟨.Boolean, false⟩
  | text {t} : IsText t.val → PartIs (.Text t) ⟨.Text, false⟩
  | end' {e kind} : EndIs e kind → PartIs (.End e) ⟨kind, false⟩
  | range {x : evaluation.values.Range} {kind} : EndIs x.lower kind → EndIs x.upper kind →
      compareVals (endVal x.lower) (endVal x.upper) = some .lt → PartIs (.Range x) ⟨kind, true⟩

/-- 7.13: an index of a type. The positions of its entries are in the order of their keys, all of
which have an order with each other and do not conflict. -/
structure IndexIs (p : Program) (frames : List Frame) (x : evaluation.values.Index) (T : IndexType) :
    Prop where
  length : x.entries.val.length ≤ T.length.val
  rows : ∀ e ∈ x.entries.val, ∃ frame d, frames[e.row.val]? = some frame ∧
    scopeAt p frame = some (.Definition d) ∧ d ∈ T.definitions.val
  keys : ∀ e ∈ x.entries.val, List.Forall₂ PartIs e.key.val T.key.val
  positions : (x.order.val.map (·.val)).Perm (List.range x.entries.val.length)
  comparable : ¬ Unordered (x.entries.val.map entryVal)
  distinct : Distinct (x.entries.val.map entryVal)
  ascending : x.order.val.Pairwise fun i j => ∀ a b, x.entries.val[i.val]? = some a →
    x.entries.val[j.val]? = some b → compareKeys (keyVal a.key.val) (keyVal b.key.val) = some .lt

/-- 7.13: a value, that is no list, of a type, read in an instance. Its numbers are within the
limit, and a row is one of a parameter of the instance. -/
inductive ItemIs (p : Program) (frames : List Frame) (inst : Nat) : Item → Base → Prop
  | boolean {b T} : baseKind T = some .Boolean → ItemIs p frames inst (.Boolean b) T
  | number {r T} : baseKind T = some .Number → Exact r → ItemIs p frames inst (.Number r) T
  | ratio {r T} : baseKind T = some .Ratio → Exact r → ItemIs p frames inst (.Ratio r) T
  | instance' {i ds frame d} : frames[i.val]? = some frame →
      scopeAt p frame = some (.Definition d) → d ∈ ds.val →
      ItemIs p frames inst (.Instance i) (.Instance ds)
  | row {i frame pl j d} : frames[i.val]? = some frame →
      scopeAt p frame = some (.Definition d) → frame.origin = .Row pl j → pl.frame.val = inst →
      ItemIs p frames inst (.Instance i) (.Row d)
  | measure {v T} : v.family = T.family → Exact v.magnitude →
      OwnerIs p frames T v.owner → ItemIs p frames inst (.Measure v) (.Measure T)
  | text {t T} : baseKind T = some .Text → IsText t.val → ItemIs p frames inst (.Text t) T
  | date {d T} : baseKind T = some .Date → Calendar.ValidDate d → ItemIs p frames inst (.Date d) T
  | time {t T} : baseKind T = some .Time → Calendar.ValidTime t → ItemIs p frames inst (.Time t) T
  | range {x T} : ItemIs p frames inst (endItem x.lower) (endBase T) →
      ItemIs p frames inst (endItem x.upper) (endBase T) → OrderedRange x →
      ItemIs p frames inst (.Range x) (.Range T)
  | index {x T} : IndexIs p frames x T → ItemIs p frames inst (.Index x) (.Index T)

/-- The owners of the values of an origin are owners of the other: equal paths are not asked for, as
a path says which instance only in its own scope. -/
inductive OwnedWithin : Owned → Owned → Prop
  | none : OwnedWithin .None .None
  | by' {a b} : (∀ d ∈ a.definitions.val, d ∈ b.definitions.val) → OwnedWithin (.By a) (.By b)
  | several {a} : OwnedWithin a .Several

/-- The values of a type, in any scope, are values of the other. -/
inductive BaseWithin : Base → Base → Prop
  | fits {a b} : BaseFits a b → BaseWithin a b
  | measure {a b} : UnitsFit a b → OwnedWithin a.owned b.owned →
      BaseWithin (.Measure a) (.Measure b)
  | range {a b} : UnitsFit a b → OwnedWithin a.owned b.owned →
      BaseWithin (.Range (.Measure a)) (.Range (.Measure b))

/-- A place whose value is an element, of a type, of a list at a key. -/
structure PlaceIs (p : Program) (frames : List Frame) (key : Key) (pl : Place) (T : Base) :
    Prop where
  valid : Valid p frames pl
  below : (keyAt p frames pl).Below key
  typed : ∃ node, p.terms.val[pl.term.val]? = some node ∧ node.ty.list = none ∧
    BaseWithin node.ty.base T
  read : ∀ node x, p.terms.val[pl.term.val]? = some node → node.term ≠ .Given x
  row : ∀ d, T = .Row d → (keyAt p frames pl).inst = key.inst

/-- An element, of a type, of a list at a key. -/
inductive ElementIs (p : Program) (frames : List Frame) (key : Key) : Element → Base → Prop
  | ready {i T} : ItemIs p frames key.inst i T → ElementIs p frames key (.Ready i) T
  | place {pl T} : PlaceIs p frames key pl T → ElementIs p frames key (.Place pl) T

/-- A value of a type at a key. -/
inductive ValueIs (p : Program) (frames : List Frame) (key : Key) : Value → Ty → Prop
  | item {i T} : T.list = none → ItemIs p frames key.inst i T.base →
      ValueIs p frames key (.Item i) T
  | list {es T} : T.list ≠ none → es.val.length ≤ lengthOf T →
      (∀ e ∈ es.val, ElementIs p frames key e T.base) → ValueIs p frames key (.List es) T

/-- What a variable of a type is bound to, at a key. -/
inductive BoundIs (p : Program) (frames : List Frame) (key : Key) : Bound → Ty → Prop
  | ready {v T} : ValueIs p frames key v T → BoundIs p frames key (.Ready v) T
  | place {pl T} : T.list = none → PlaceIs p frames key pl T.base →
      BoundIs p frames key (.Place pl) T

/-- An outcome of a type: a value of the type, any veto, or waiting for any keys. -/
def OutcomeIs (p : Program) (frames : List Frame) (key : Key) (o : Outcome) (T : Ty) : Prop :=
  ∀ v, o = .Value v → ValueIs p frames key v T

/-- The outcome has the type of the term of the place. -/
def WellTyped (p : Program) (frames : List Frame) (pl : Place) (o : Outcome) : Prop :=
  ∀ node, p.terms.val[pl.term.val]? = some node → OutcomeIs p frames (keyAt p frames pl) o node.ty

/-! ## Frames -/

/-- What the variables of a scope are bound to, in an instance. -/
structure VariablesOk (p : Program) (frames : List Frame) (depth inst : Nat) (vs : List Variable)
    (ls : List planning.ranking.Level) (bounds : List Bound) : Prop where
  count : bounds.length = vs.length
  covered : vs.length ≤ ls.length
  bound : ∀ (k : Nat) b v l, bounds[k]? = some b → vs[k]? = some v → ls[k]? = some l →
    BoundIs p frames ⟨l.rank.val, depth, l.layer.val, inst⟩ b v.declared

/-- The bindings that a frame has received are of the implicit parameters. One that is fixed has its
root binding. -/
structure BindingsOk (p : Program) (frames : List Frame) (outer : List Binding) : Prop where
  count : outer.length = p.implicits.val.length
  bound : ∀ (g : Nat) pl, outer[g]? = some (.Place pl) → ∃ implicit,
    p.implicits.val[g]? = some implicit ∧ Valid p frames pl ∧
    HasType p pl.term implicit.declared ∧ implicit.fixed = false ∧
    ∃ u : Usize, u.val = g ∧ BoundBelow p (rankingOf p) pl.term u

/-- The depth of a frame, where it is among the frames: that of the providers of an instance is
more than that of what they are made from. -/
structure DepthOk (frames : List Frame) (i : Nat) (frame : Frame) (scope : Scope) : Prop where
  provider : ∀ d, scope = .Provider d → frame.depth.val = 2 * i
  application : ∀ d pl, scope = .Definition d → frame.origin = .Application pl →
    frame.depth.val = 2 * pl.frame.val + 1
  row : ∀ d pl j, scope = .Definition d → frame.origin = .Row pl j → ∃ caller,
    frames[pl.frame.val]? = some caller ∧ frame.depth = caller.depth
  predicate : ∀ pl, frame.origin = .Predicate pl → ∃ caller,
    frames[pl.frame.val]? = some caller ∧ frame.depth = caller.depth
  element : ∀ pl j, frame.origin = .Element pl j → ∃ caller,
    frames[pl.frame.val]? = some caller ∧ frame.depth = caller.depth
  bindings : ∀ (g : Nat) pl, frame.implicits.val[g]? = some (.Place pl) → pl.frame.val < i
  within : frame.depth.val ≤ 2 * i
  first : scope = .Root → frame.instance.val = 2
  root : ∀ d, scope = .Definition d → frame.origin = .Root → frame.depth.val = 0

/-- What every frame satisfies. -/
structure FrameOk (p : Program) (frames : List Frame) (i : Nat) (frame : Frame) (scope : Scope) :
    Prop where
  atScope : scopeAt p frame = some scope
  /-- The instance frame of its instance. -/
  instance' : ∀ d, definitionOf scope = some d → ∃ inst definition,
    frames[frame.instance.val]? = some inst ∧ inst.instance = frame.instance ∧
    p.definitions.val[d.val]? = some definition ∧ inst.scope = definition.scope ∧
    inst.part = frame.part ∧ inst.depth.val ≤ frame.depth.val
  own : ∀ d, scope = .Definition d → frame.instance.val = i
  bindings : BindingsOk p frames frame.implicits.val
  bounds : VariablesOk p frames frame.depth.val frame.instance.val (variablesOf p frame.scope)
    (variableLevels (rankingOf p) frame.scope) frame.variables.val
  deep : DepthOk frames i frame scope

end Lemma.Specification
