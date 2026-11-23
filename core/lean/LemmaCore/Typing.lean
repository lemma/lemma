module

public import LemmaCore.Basic

/-!
# Static semantics of the Lemma IR

Transcribes `CORE.md`:
- 4.2: subsumption; 4.3: well-formed types;
- 6.1: scopes and indices; 6.2: the ranking and the heights; 6.3: the typing judgment,
  with unit sets and origins inside measure types (one judgment), mutual with the
  well-formed types of 4.3; 6.4: program well-formedness;
  6.5: acceptance;
- 7.2: instance sites, constrained keys and well-formed requests (`ReqOK`);
- 7.13: the typing of values, thunks, instances, implicit bindings and frames.

Value typing (7.13) reads "`π` has outcome `out` in `Φ`", the path rule of 7.9, which is
evaluation. It is stated here relative to an evaluation relation `ev : EvalRel C`; the
dynamic semantics instantiates `ev` with the judgment `P, σ, Φ ⊢ e ⇓ out` of 7.1.
-/

@[expose] public section
namespace LemmaCore

variable {C : Carrier}

/-! ## Scopes (`CORE.md` 6.3) -/

/-- A scope `Γ`: the current definition and the types of the element binders in scope.
The root scope `Γ_root` has no definition and no binders (`CORE.md` 6.3). -/
structure Scope where
  defn : Option DefId
  binders : List (Label × Ty)

namespace Scope

/-- The root scope `Γ_root` (`CORE.md` 6.3). -/
def root : Scope := ⟨none, []⟩

/-- `Γ, y : T`. -/
def push (Γ : Scope) (y : Label) (T : Ty) : Scope := ⟨Γ.defn, Γ.binders ++ [(y, T)]⟩

/-- The type of binder `y`: the last binding. -/
def binder? (Γ : Scope) (y : Label) : Option Ty := Γ.binders.reverse.lookup y

end Scope

/-! ## Subsumption (`CORE.md` 4.2) -/

/-- The order on origins: `o ≼ o` and `o ≼ several` (`CORE.md` 4.2). Reflexivity is up to
origin equality (`CORE.md` 3.3). -/
inductive OSub : Origin → Origin → Prop where
  | refl {o o' : Origin} : o.Same o' → OSub o o'
  | several {o : Origin} : OSub o .several

/-- `U` holds a literal unit of `F` when `o` is `·` or `several` (`CORE.md` 4.2, 4.3). -/
def LiteralAt (P : Program C) (F : FamId) (U : List UnitIdx) (o : Origin) : Prop :=
  (o = .dot ∨ o = .several) → ∃ fam, P.fam? F = some fam ∧ fam.HasLiteral U

/-- Subsumption `T ≼ T'` (`CORE.md` 4.2). Unit sets are ordered by inclusion, reversed:
subsumption forgets units. That the target is non-empty and at `·` or `several` holds a
literal unit is its well-formedness, a premise of every rule that uses subsumption. -/
inductive TSub : Ty → Ty → Prop where
  | refl {T : Ty} : TSub T T
  | measure {F : FamId} {U U' : List UnitIdx} {o o' : Origin} :
      (∀ u ∈ U', u ∈ U) → OSub o o' → TSub (.measure F U o) (.measure F U' o')
  | range {F : FamId} {U U' : List UnitIdx} {o o' : Origin} :
      (∀ u ∈ U', u ∈ U) → OSub o o' →
      TSub (.range (.measure F U o)) (.range (.measure F U' o'))
  | list {T T' : Ty} : TSub T T' → TSub (.list T) (.list T')
  | inst {ds ds' : List DefId} : (∀ d ∈ ds, d ∈ ds') → TSub (.inst ds) (.inst ds')

/-! ## Auxiliary maps on types (`CORE.md` 6.3) -/

/-- The type of a literal: `c : boolean` or `c : scalar(k)` for its kind (`CORE.md` 6.3). -/
def Lit.ty : Lit C → Ty
  | .bool _ => .boolean
  | .num _ => .scalar .number
  | .ratio _ => .scalar .ratio
  | .text _ => .scalar .text
  | .date _ => .scalar .date
  | .time _ => .scalar .time

/-- `lift_e` on one origin, for the projection `e.l⟨D̄⟩` (`CORE.md` 6.3): `·` and `several`
stay; `one(self)` becomes `one(e)` and `one(p.l̄)` becomes `one(e.p⟨D̄⟩.l̄)` when `e` is a
path; both become `several` when `e` is not a path. -/
def Origin.lift (e : Term C) (ds : List DefId) : Origin → Origin
  | .dot => .dot
  | .several => .several
  | .one .self =>
      match e.asPath? with
      | some (r, segs) => .one (.read r segs)
      | none => .several
  | .one (.read p segs') =>
      match e.asPath? with
      | some (r, segs) => .one (.read r (segs ++ ⟨p.label, ds⟩ :: segs'))
      | none => .several

/-- `lift_e` on a type (`CORE.md` 6.3). -/
def Ty.lift (T : Ty) (e : Term C) (ds : List DefId) : Ty := T.mapOrigin (Origin.lift e ds)

/-- `esc_y` on one origin: an origin that mentions `y` becomes `several` (`CORE.md` 6.3). -/
def Origin.escape (y : Label) : Origin → Origin
  | .one (.read (.binder y') segs) => if y' = y then .several else .one (.read (.binder y') segs)
  | o => o

/-- `esc_y` on a type (`CORE.md` 6.3). -/
def Ty.esc (T : Ty) (y : Label) : Ty := T.mapOrigin (Origin.escape y)

/-- The base kind of an operand of the `mul`, `div` and `pow` rows over measures: a
measure is read as `number` (`CORE.md` 6.3). -/
def Ty.arith? : Ty → Option BKind
  | .measure _ _ _ => some (.scalar .number)
  | .scalar .number => some (.scalar .number)
  | .scalar .ratio => some (.scalar .ratio)
  | _ => none

/-- `t ∈ { number, ratio }`. -/
def Ty.NumOrRatio (t : Ty) : Prop := t = .scalar .number ∨ t = .scalar .ratio

/-- `t` is a measure type `measure(F, U, o)`. -/
def Ty.IsMeasure (t : Ty) : Prop := ∃ F U o, t = .measure F U o

/-- The operand shapes of the `mul` and `div` rows with one measure (`CORE.md` 6.3): `mul`
with the measure at position `j` and the other operand a `number` or a `ratio`; `div` with
the measure as the numerator. -/
inductive Scaled : Op → List Ty → FamId → List UnitIdx → Origin → Nat → Prop where
  | mulLeft {t : Ty} {F : FamId} {U : List UnitIdx} {o : Origin} :
      t.NumOrRatio → Scaled .mul [.measure F U o, t] F U o 1
  | mulRight {t : Ty} {F : FamId} {U : List UnitIdx} {o : Origin} :
      t.NumOrRatio → Scaled .mul [t, .measure F U o] F U o 2
  | div {t : Ty} {F : FamId} {U : List UnitIdx} {o : Origin} :
      t.NumOrRatio → Scaled .div [.measure F U o, t] F U o 1

/-- `R₁` and `R₂` are the same scalar kind, or measures of one family at one unit set
(`CORE.md` 6.3, Ranges). -/
inductive SameBase : RTy → RTy → Prop where
  | scalar {k : RKind} : SameBase (.scalar k) (.scalar k)
  | measure {F : FamId} {U : List UnitIdx} {o₁ o₂ : Origin} :
      SameBase (.measure F U o₁) (.measure F U o₂)

/-- A literal argument the Application rule admits for a parameter of type `T` of `f`
(`CORE.md` 6.3): `n u`, respectively `range(n₁ u₁, n₂ u₂)`, with `T` equal to
`measure(F, U, one(π))`, respectively `range(measure(F, U, one(π)))`, for a dynamic family
`F`, a path `π` of `f`'s scope, and units `u`, `u₁`, `u₂` of `U`. That `F` is dynamic and
`π` is a path of `f`'s scope is the well-formedness of `T`, a declared type of `f`
(`WellTyped.declared`, `MeasWF.one`). -/
inductive LitArgOK : Ty → LitArg → Prop where
  | lit {F : FamId} {U : List UnitIdx} {π : Path} {n : Rat} {u : UnitIdx} :
      u ∈ U → LitArgOK (.measure F U (.one π)) (.lit n u)
  | range {F : FamId} {U : List UnitIdx} {π : Path} {n₁ n₂ : Rat} {u₁ u₂ : UnitIdx} :
      u₁ ∈ U → u₂ ∈ U →
      LitArgOK (.range (.measure F U (.one π))) (.range n₁ u₁ n₂ u₂)

/-- `orig(G, ω)` (`CORE.md` 6.3): `orig(G, none) = ·`; `orig(G, π) = one(π)`. Every rule
that uses it has the well-formedness of the type it gives as a premise, which at `one(π)`
makes `G` dynamic and every definition `π` may evaluate to an owner of `G` (`CORE.md` 4.3,
`MeasWF.one`); so `orig` is total here. -/
def Owner.orig : Owner → Origin
  | .none => .dot
  | .path π => .one π

/-! ## The typing judgment and well-formed types (`CORE.md` 4.3, 6.3) -/

mutual

/-- The typing judgment `Γ ⊢ e : T` (`CORE.md` 6.3). One constructor per rule. Every
judgment holds only for a type well formed in `Γ` (4.3): each rule whose type is not
`boolean` or `scalar(k)` has the premise `TyWF P Γ T` on the type it gives. -/
inductive HasTy (P : Program C) : Scope → Term C → Ty → Prop where
  /-- Subsumption. -/
  | sub {Γ : Scope} {e : Term C} {T T' : Ty} :
      HasTy P Γ e T → TSub T T' → TyWF P Γ T' → HasTy P Γ e T'
  /-- Literal. -/
  | lit {Γ : Scope} {c : Lit C} : HasTy P Γ (.lit c) c.ty
  /-- Measure literal, `ω = none`: `u ∈ U` a literal unit, origin `·`. -/
  | measLitNone {Γ : Scope} {n : Rat} {F : FamId} {fam : Family C} {U : List UnitIdx}
      {u : UnitIdx} :
      P.fam? F = some fam → u ∈ U → fam.UnitLiteral u → TyWF P Γ (.measure F U .dot) →
      HasTy P Γ (.measLit n F u .none) (.measure F U .dot)
  /-- Measure literal, `ω = π`: `u ∈ U`, origin `orig(F, π) = one(π)`, so `F` dynamic. -/
  | measLitOwned {Γ : Scope} {n : Rat} {F : FamId} {U : List UnitIdx} {u : UnitIdx}
      {π : Path} :
      u ∈ U → TyWF P Γ (.measure F U (.one π)) →
      HasTy P Γ (.measLit n F u (.path π)) (.measure F U (.one π))
  /-- Parameter: its declared type. -/
  | param {Γ : Scope} {D : DefId} {x : Label} {T : Ty} :
      Γ.defn = some D → P.paramTy? D x = some T → TyWF P Γ T → HasTy P Γ (.param x) T
  /-- Result: its declared type. -/
  | result {Γ : Scope} {D : DefId} {r : Label} {T : Ty} :
      Γ.defn = some D → P.resultTy? D r = some T → TyWF P Γ T → HasTy P Γ (.result r) T
  /-- Binder: the element type of its list. -/
  | binder {Γ : Scope} {y : Label} {T : Ty} :
      Γ.binder? y = some T → TyWF P Γ T → HasTy P Γ (.binder y) T
  /-- Implicit read: its declared type. -/
  | implicit {Γ : Scope} {g : ImplId} {T : Ty} :
      P.implTy? g = some T → TyWF P Γ T → HasTy P Γ (.implicit g) T
  /-- Projection: `Γ ⊢ e : inst(D̄)`, `l` a field of every `D' ∈ D̄`, and
  `lift_e(T_{D'.l}) ≼ T` for each. -/
  | project {Γ : Scope} {e : Term C} {l : Label} {ds : List DefId} {T : Ty} :
      HasTy P Γ e (.inst ds) →
      (∀ D ∈ ds, ∃ T', P.fieldTy? D l = some T' ∧ TSub (T'.lift e ds) T) → TyWF P Γ T →
      HasTy P Γ (.project e l ds) T
  /-- Application: `x̄` and `z̄` distinct parameters of `f`; each argument a veto term or of
  its parameter's type without an origin `one(π)`; each literal argument admitted for its
  parameter; each provider term of its implicit's type. A premise on a looked-up type is
  split into an `isSome` premise and a premise on every value, as Lean admits no inductive
  occurrence under `∃`. -/
  | apply {Γ : Scope} {f : DefId} {d : Def C} {n : Label} {args : List (Nat × Term C)}
      {lits : List (Label × LitArg)} {provs : List (Nat × Term C)} :
      P.def? f = some d →
      (args.map (·.1) ++ lits.map (·.1)).Nodup →
      (∀ a ∈ args, (d.paramTy? a.1).isSome) →
      (∀ a ∈ args, ∀ T, d.paramTy? a.1 = some T → ArgTy P Γ a.2 T) →
      (∀ z ∈ lits, ∃ T, d.paramTy? z.1 = some T ∧ LitArgOK T z.2) →
      (∀ q ∈ provs, (P.implTy? q.1).isSome) →
      (∀ q ∈ provs, ∀ T, P.implTy? q.1 = some T → HasTy P Γ q.2 T) →
      TyWF P Γ (.inst [f]) →
      HasTy P Γ (.apply f n args lits provs) (.inst [f])
  /-- Primitive: `Γ ⊢ eᵢ : tᵢ` and a row of the table of 6.3 for `op`, `t̄` and `ρ`. -/
  | prim {Γ : Scope} {op : Op} {es : List (Term C)} {ts : List Ty} {ρ : Desc} {T : Ty} :
      es.length = ts.length → (∀ p ∈ es.zip ts, HasTy P Γ p.1 p.2) →
      PrimTy P op ts ρ T → TyWF P Γ T → HasTy P Γ (.prim op es ρ) T
  /-- Magnitude: `Γ ⊢ e : measure(F, U, o)` and `u ∈ U`; `o = one(π)` when `u` is
  dynamic. -/
  | inUnit {Γ : Scope} {e : Term C} {u : UnitRef} {U : List UnitIdx} {o : Origin}
      {fam : Family C} :
      HasTy P Γ e (.measure u.fam U o) → P.fam? u.fam = some fam → u.idx ∈ U →
      (fam.UnitDynamic u.idx → ∃ π, o = .one π) →
      HasTy P Γ (.inUnit e u) (.scalar .number)
  /-- Ranges: `range(e₁, e₂) : range(R)`. -/
  | range {Γ : Scope} {e₁ e₂ : Term C} {R : RTy} :
      HasTy P Γ e₁ R.toTy → HasTy P Γ e₂ R.toTy → TyWF P Γ (.range R) →
      HasTy P Γ (.range e₁ e₂) (.range R)
  /-- Ranges: `lower(e) : R`. -/
  | lower {Γ : Scope} {e : Term C} {R : RTy} :
      HasTy P Γ e (.range R) → TyWF P Γ R.toTy → HasTy P Γ (.lower e) R.toTy
  /-- Ranges: `upper(e) : R`. -/
  | upper {Γ : Scope} {e : Term C} {R : RTy} :
      HasTy P Γ e (.range R) → TyWF P Γ R.toTy → HasTy P Γ (.upper e) R.toTy
  /-- Ranges: `member(e, e') : boolean`, `R₁` and `R₂` the same scalar kind or measures of
  one family at one unit set. -/
  | member {Γ : Scope} {e e' : Term C} {R₁ R₂ : RTy} :
      HasTy P Γ e R₁.toTy → HasTy P Γ e' (.range R₂) → SameBase R₁ R₂ →
      HasTy P Γ (.member e e') .boolean
  /-- Junctions: `and(ē) : boolean`. -/
  | and {Γ : Scope} {es : List (Term C)} :
      (∀ e ∈ es, HasTy P Γ e .boolean) → HasTy P Γ (.and es) .boolean
  /-- Junctions: `or(ē) : boolean`. -/
  | or {Γ : Scope} {es : List (Term C)} :
      (∀ e ∈ es, HasTy P Γ e .boolean) → HasTy P Γ (.or es) .boolean
  /-- Choice. -/
  | choose {Γ : Scope} {e₀ : Term C} {bs : List (Term C × Term C)} {T : Ty} :
      HasTy P Γ e₀ T → (∀ b ∈ bs, HasTy P Γ b.1 .boolean) → (∀ b ∈ bs, HasTy P Γ b.2 T) →
      TyWF P Γ T → HasTy P Γ (.choose e₀ bs) T
  /-- Veto: every type. -/
  | veto {Γ : Scope} {vk : VetoKind} {m : String} {T : Ty} :
      TyWF P Γ T → HasTy P Γ (.veto vk m) T
  /-- Veto probe. -/
  | isVeto {Γ : Scope} {e : Term C} {T : Ty} : HasTy P Γ e T → HasTy P Γ (.isVeto e) .boolean
  /-- Lists: `[e₁, …, eₙ] : list(T)`. -/
  | list {Γ : Scope} {es : List (Term C)} {T : Ty} :
      (∀ e ∈ es, HasTy P Γ e T) → TyWF P Γ (.list T) → HasTy P Γ (.list es) (.list T)
  /-- Lists: `e₁ ++ e₂ : list(T)`. -/
  | append {Γ : Scope} {e₁ e₂ : Term C} {T : Ty} :
      HasTy P Γ e₁ (.list T) → HasTy P Γ e₂ (.list T) → TyWF P Γ (.list T) →
      HasTy P Γ (.append e₁ e₂) (.list T)
  /-- `map(e, y. e') : list(esc_y(T'))`. -/
  | map {Γ : Scope} {e e' : Term C} {y : Label} {T T' : Ty} :
      HasTy P Γ e (.list T) → HasTy P (Γ.push y T) e' T' → TyWF P Γ (.list (T'.esc y)) →
      HasTy P Γ (.map e y e') (.list (T'.esc y))
  /-- `filter(e, y. c) : list(T)`. -/
  | filter {Γ : Scope} {e c : Term C} {y : Label} {T : Ty} :
      HasTy P Γ e (.list T) → HasTy P (Γ.push y T) c .boolean → TyWF P Γ (.list T) →
      HasTy P Γ (.filter e y c) (.list T)
  /-- `any(e, y. c) : boolean`. -/
  | any {Γ : Scope} {e c : Term C} {y : Label} {T : Ty} :
      HasTy P Γ e (.list T) → HasTy P (Γ.push y T) c .boolean →
      HasTy P Γ (.any e y c) .boolean
  /-- `all(e, y. c) : boolean`. -/
  | all {Γ : Scope} {e c : Term C} {y : Label} {T : Ty} :
      HasTy P Γ e (.list T) → HasTy P (Γ.push y T) c .boolean →
      HasTy P Γ (.all e y c) .boolean
  /-- `find(e, y. c) : T`. -/
  | find {Γ : Scope} {e c : Term C} {y : Label} {T : Ty} :
      HasTy P Γ e (.list T) → HasTy P (Γ.push y T) c .boolean → TyWF P Γ T →
      HasTy P Γ (.find e y c) T
  /-- `sort(e, y. e', dir) : list(T)`, with `T'` ordered. -/
  | sort {Γ : Scope} {e e' : Term C} {y : Label} {dir : Dir} {T : Ty} {R : RTy} :
      HasTy P Γ e (.list T) → HasTy P (Γ.push y T) e' R.toTy → TyWF P Γ (.list T) →
      HasTy P Γ (.sort e y e' dir) (.list T)
  /-- `sum(e, y. e', k) : scalar(k)`. -/
  | sumKind {Γ : Scope} {e e' : Term C} {y : Label} {T : Ty} {k : NKind} :
      HasTy P Γ e (.list T) → HasTy P (Γ.push y T) e' (.scalar k.kind) →
      HasTy P Γ (.sum e y e' (.kind k)) (.scalar k.kind)
  /-- `sum(e, y. e', own(F, ω)) : measure(F, U, orig(F, ω))`, `orig(F, ω)` not mentioning
  `y`. -/
  | sumOwn {Γ : Scope} {e e' : Term C} {y : Label} {T : Ty} {F : FamId} {U : List UnitIdx}
      {ω : Owner} :
      HasTy P Γ e (.list T) → ¬ ω.orig.mentions y →
      HasTy P (Γ.push y T) e' (.measure F U ω.orig) → TyWF P Γ (.measure F U ω.orig) →
      HasTy P Γ (.sum e y e' (.own F ω)) (.measure F U ω.orig)
  /-- `sum(e, y. e', loose(F)) : measure(F, U, several)`. -/
  | sumLoose {Γ : Scope} {e e' : Term C} {y : Label} {T : Ty} {F : FamId} {U : List UnitIdx}
      {o' : Origin} :
      HasTy P Γ e (.list T) → HasTy P (Γ.push y T) e' (.measure F U o') →
      TyWF P Γ (.measure F U .several) →
      HasTy P Γ (.sum e y e' (.loose F)) (.measure F U .several)
  /-- `product(e, y. e') : scalar(k)`, `k ∈ { number, ratio }`. -/
  | product {Γ : Scope} {e e' : Term C} {y : Label} {T : Ty} {k : NKind} :
      HasTy P Γ e (.list T) → HasTy P (Γ.push y T) e' (.scalar k.kind) →
      HasTy P Γ (.product e y e') (.scalar k.kind)
  /-- `top(e, e') : list(T)`. -/
  | top {Γ : Scope} {e e' : Term C} {T : Ty} :
      HasTy P Γ e (.list T) → HasTy P Γ e' (.scalar .number) → TyWF P Γ (.list T) →
      HasTy P Γ (.top e e') (.list T)
  /-- `first(e) : T`. -/
  | first {Γ : Scope} {e : Term C} {T : Ty} :
      HasTy P Γ e (.list T) → TyWF P Γ T → HasTy P Γ (.first e) T
  /-- `last(e) : T`. -/
  | last {Γ : Scope} {e : Term C} {T : Ty} :
      HasTy P Γ e (.list T) → TyWF P Γ T → HasTy P Γ (.last e) T

/-- Paths: a path is typed as the term it spells; `self : inst([D])` with `D` the
definition of `Γ` (`CORE.md` 6.3). No rule types `self` in `Γ_root`. -/
inductive PathTy (P : Program C) : Scope → Path → Ty → Prop where
  | self {Γ : Scope} {D : DefId} {T : Ty} :
      Γ.defn = some D → TSub (.inst [D]) T → TyWF P Γ T → PathTy P Γ .self T
  | read {Γ : Scope} {r : Root} {segs : List Seg} {T : Ty} :
      HasTy P Γ (Path.spell r segs) T → PathTy P Γ (.read r segs) T

/-- An argument of an application for a parameter of type `T` (`CORE.md` 6.3, Application):
a veto term, or a term of type `T` with `T` without an origin `one(π)`. -/
inductive ArgTy (P : Program C) : Scope → Term C → Ty → Prop where
  | veto {Γ : Scope} {vk : VetoKind} {m : String} {T : Ty} : ArgTy P Γ (.veto vk m) T
  | typed {Γ : Scope} {e : Term C} {T : Ty} : HasTy P Γ e T → T.NoOne → ArgTy P Γ e T

/-- The rows of the Primitive rule (`CORE.md` 6.3): `PrimTy P op t̄ ρ T` when the row for
`op`, operand types `t̄` and descriptor `ρ` gives type `T`. One constructor per row. In
every row that names a family `F`, the measure operands and the result have one unit set
`U`; in the `plain` and `fresh` rows of `mul`, `div` and `pow` each measure operand has its
own. -/
inductive PrimTy (P : Program C) : Op → List Ty → Desc → Ty → Prop where
  /-- Every `op` except `shift_*` and `span_*`, on booleans and scalars, by the operator
  table; `plain`. -/
  | table {op : Op} {ks : List BKind} {b : BKind} :
      op ∉ [.shiftDuration, .shiftCalendar, .spanDuration, .spanCalendar] → OpRow op ks b →
      PrimTy P op (ks.map BKind.toTy) .plain b.toTy
  /-- `add`, `sub` with `keep(j)`: `oⱼ = o ≠ several`, both `oᵢ ∈ { o, · }`. -/
  | addKeep {op : Op} {F : FamId} {U : List UnitIdx} {o o₁ o₂ : Origin}
      {j : Nat} :
      op ∈ [.add, .sub] → ((j = 1 ∧ o₁ = o) ∨ (j = 2 ∧ o₂ = o)) → o ≠ .several →
      (o₁ = o ∨ o₁ = .dot) → (o₂ = o ∨ o₂ = .dot) →
      PrimTy P op [.measure F U o₁, .measure F U o₂] (.keep j) (.measure F U o)
  /-- `add`, `sub` with `loose(F)`. -/
  | addLoose {op : Op} {F : FamId} {U : List UnitIdx} {o₁ o₂ : Origin} :
      op ∈ [.add, .sub] →
      PrimTy P op [.measure F U o₁, .measure F U o₂] (.loose F) (.measure F U .several)
  /-- `lt`, `le`, `gt`, `ge`, `is` on two measures of one family; `plain`. -/
  | compare {op : Op} {F : FamId} {U : List UnitIdx} {o₁ o₂ : Origin} :
      op ∈ [.lt, .le, .gt, .ge, .is] →
      PrimTy P op [.measure F U o₁, .measure F U o₂] .plain .boolean
  /-- `mul` with `keep(j)`: `tⱼ = measure(F, U, o)`, `o ≠ several`, the other a `number` or
  a `ratio`. -/
  | mulKeep {ts : List Ty} {F : FamId} {U : List UnitIdx} {o : Origin} {j : Nat} :
      Scaled .mul ts F U o j → o ≠ .several → PrimTy P .mul ts (.keep j) (.measure F U o)
  /-- `div` with `keep(1)`: `t₁ = measure(F, U, o)`, `o ≠ several`, `t₂` a `number` or a
  `ratio`. -/
  | divKeep {ts : List Ty} {F : FamId} {U : List UnitIdx} {o : Origin} :
      Scaled .div ts F U o 1 → o ≠ .several → PrimTy P .div ts (.keep 1) (.measure F U o)
  /-- `mul`, `div` with `loose(F)`: as the two rows above, with any `o`. -/
  | scaledLoose {op : Op} {ts : List Ty} {F : FamId} {U : List UnitIdx}
      {o : Origin} {j : Nat} :
      Scaled op ts F U o j → PrimTy P op ts (.loose F) (.measure F U .several)
  /-- `abs` with `keep(1)`: `o ≠ several`. -/
  | absKeep {F : FamId} {U : List UnitIdx} {o : Origin} :
      o ≠ .several → PrimTy P .abs [.measure F U o] (.keep 1) (.measure F U o)
  /-- `abs` with `loose(F)`. -/
  | absLoose {F : FamId} {U : List UnitIdx} {o₁ : Origin} :
      PrimTy P .abs [.measure F U o₁] (.loose F) (.measure F U .several)
  /-- `round`, `floor`, `ceil` with `keep(1)`: `o ≠ several`, an optional step of origin
  `o` or `·`. -/
  | roundKeep {op : Op} {ts : List Ty} {F : FamId} {U : List UnitIdx}
      {o : Origin} :
      op ∈ [.round, .floor, .ceil] → o ≠ .several →
      (ts = [.measure F U o] ∨
        ∃ o₂, ts = [.measure F U o, .measure F U o₂] ∧ (o₂ = o ∨ o₂ = .dot)) →
      PrimTy P op ts (.keep 1) (.measure F U o)
  /-- `round`, `floor`, `ceil` with `loose(F)`, with an optional step. -/
  | roundLoose {op : Op} {ts : List Ty} {F : FamId} {U : List UnitIdx}
      {o₁ : Origin} :
      op ∈ [.round, .floor, .ceil] →
      (ts = [.measure F U o₁] ∨ ∃ o₂, ts = [.measure F U o₁, .measure F U o₂]) →
      PrimTy P op ts (.loose F) (.measure F U .several)
  /-- `mul`, `div`, `pow` on measures, numbers and ratios, at least one a measure, whose
  base kinds the operator table takes to `number`; `plain`, type `scalar(number)`. Two
  scalar operands are typed by the operator table row. -/
  | arith {op : Op} {t₁ t₂ : Ty} {k₁ k₂ : BKind} :
      op ∈ [.mul, .div, .pow] → t₁.arith? = some k₁ → t₂.arith? = some k₂ →
      (t₁.IsMeasure ∨ t₂.IsMeasure) → OpRow op [k₁, k₂] (.scalar .number) →
      PrimTy P op [t₁, t₂] .plain (.scalar .number)
  /-- `mul`, `div`, `pow` as the row above, with `fresh(G, ω)`: type
  `measure(G, U, orig(G, ω))`, `G` a family of the program (`CORE.md` 4.5) and `U` any unit
  set of `G`. -/
  | arithFresh {op : Op} {t₁ t₂ : Ty} {k₁ k₂ : BKind} {G : FamId}
      {U : List UnitIdx} {ω : Owner} :
      op ∈ [.mul, .div, .pow] → t₁.arith? = some k₁ → t₂.arith? = some k₂ →
      OpRow op [k₁, k₂] (.scalar .number) →
      PrimTy P op [t₁, t₂] (.fresh G ω) (.measure G U ω.orig)
  /-- `shift_duration`, `shift_calendar`: a date and a measure of a `duration`,
  respectively `calendar`, family; `plain`. -/
  | shift {op : Op} {kd : FamKind} {F : FamId} {fam : Family C}
      {U : List UnitIdx} {o : Origin} :
      ((op = .shiftDuration ∧ kd = .duration) ∨ (op = .shiftCalendar ∧ kd = .calendar)) →
      P.fam? F = some fam → fam.kind = kd →
      PrimTy P op [.scalar .date, .measure F U o] .plain (.scalar .date)
  /-- `span_duration`, `span_calendar`: a range of dates, with `fresh(G, ω)`, `kind(G)`
  `duration`, respectively `calendar`. -/
  | span {op : Op} {kd : FamKind} {G : FamId} {fam : Family C}
      {U : List UnitIdx} {ω : Owner} :
      ((op = .spanDuration ∧ kd = .duration) ∨ (op = .spanCalendar ∧ kd = .calendar)) →
      P.fam? G = some fam → fam.kind = kd →
      PrimTy P op [.range (.scalar .date)] (.fresh G ω) (.measure G U ω.orig)

/-- A well-formed type in `Γ` (`CORE.md` 4.3): every measure type is well formed
(`MeasWF`), and every instance type names a non-empty set of definitions of the program;
under lists and ranges too. -/
inductive TyWF (P : Program C) : Scope → Ty → Prop where
  | boolean {Γ : Scope} : TyWF P Γ .boolean
  | scalar {Γ : Scope} {k : Kind} : TyWF P Γ (.scalar k)
  | measure {Γ : Scope} {F : FamId} {U : List UnitIdx} {o : Origin} :
      MeasWF P Γ F U o → TyWF P Γ (.measure F U o)
  | rangeScalar {Γ : Scope} {k : RKind} : TyWF P Γ (.range (.scalar k))
  | rangeMeasure {Γ : Scope} {F : FamId} {U : List UnitIdx} {o : Origin} :
      MeasWF P Γ F U o → TyWF P Γ (.range (.measure F U o))
  | list {Γ : Scope} {T : Ty} : TyWF P Γ T → TyWF P Γ (.list T)
  | inst {Γ : Scope} {ds : List DefId} :
      ds ≠ [] → (∀ D ∈ ds, (P.def? D).isSome) → TyWF P Γ (.inst ds)

/-- A well-formed `measure(F, U, o)` in `Γ` (`CORE.md` 4.3): `F` a family of the program and
`U` a non-empty set of units of `F`; at `·` or `several`, `U` holds a literal unit; `one(π)`
with `Γ ⊢ π : inst(D̄)` for a set `D̄` of owners of `F` each of which declares every dynamic
unit of `U`. `D̄` is not empty (`PathTy.wf`), so `F` is dynamic (`MeasWF.one_dynamic`). -/
inductive MeasWF (P : Program C) : Scope → FamId → List UnitIdx → Origin → Prop where
  | ownerless {Γ : Scope} {F : FamId} {fam : Family C} {U : List UnitIdx} {o : Origin} :
      P.fam? F = some fam → fam.UnitSet U → (o = .dot ∨ o = .several) → fam.HasLiteral U →
      MeasWF P Γ F U o
  | one {Γ : Scope} {F : FamId} {fam : Family C} {U : List UnitIdx} {π : Path}
      {ds : List DefId} :
      P.fam? F = some fam → fam.UnitSet U → PathTy P Γ π (.inst ds) →
      (∀ D ∈ ds, fam.OwnerFor U D) → MeasWF P Γ F U (.one π)

end

/-- Every typing judgment gives a well-formed type (`CORE.md` 4.3, 6.3). -/
theorem HasTy.wf {P : Program C} {Γ : Scope} {e : Term C} {T : Ty} (h : HasTy P Γ e T) :
    TyWF P Γ T := by
  cases h <;> first
    | assumption
    | exact .boolean
    | exact .scalar
    | rename_i c; cases c <;> first | exact .boolean | exact .scalar

/-- A path is typed at a well-formed type (`CORE.md` 4.3, 6.3). -/
theorem PathTy.wf {P : Program C} {Γ : Scope} {π : Path} {T : Ty} (h : PathTy P Γ π T) :
    TyWF P Γ T := by
  cases h with
  | self _ _ hT => exact hT
  | read he => exact he.wf

/-- A family at the origin `one(π)` of a well-formed measure type is dynamic: the path is
typed at a non-empty set of definitions, each an owner of the family (`CORE.md` 4.3). -/
theorem MeasWF.one_dynamic {P : Program C} {Γ : Scope} {F : FamId} {fam : Family C}
    {U : List UnitIdx} {π : Path} (h : MeasWF P Γ F U (.one π)) (hF : P.fam? F = some fam) :
    fam.Dynamic := by
  cases h with
  | ownerless _ _ ho _ => rcases ho with ho | ho <;> cases ho
  | one hF' _ hπ hown =>
    rw [hF] at hF'
    cases hF'
    cases hπ.wf with
    | inst hne _ =>
      obtain ⟨D, hD⟩ := List.exists_mem_of_ne_nil _ hne
      obtain ⟨u, _, ds, hs, _⟩ := (hown D hD).1
      exact ⟨u, ds, hs⟩

/-- The declared type of an implicit has origin `·` at every static family and `several`
at every dynamic family, under lists and ranges too (`CORE.md` 4.3). -/
def ImplOrigin (P : Program C) (F : FamId) (o : Origin) : Prop :=
  ∃ fam, P.fam? F = some fam ∧ (fam.Static → o = .dot) ∧ (fam.Dynamic → o = .several)

def ImplTyOK (P : Program C) (T : Ty) : Prop := ∀ m ∈ T.measures, ImplOrigin P m.1 m.2.2

/-! ## The meet of measure types (`CORE.md` 4.2) -/

/-- The origin at which `o₁` and `o₂` meet (`CORE.md` 4.2): their origin when they are equal
(3.3), `several` otherwise. -/
def MeetOrigin (o₁ o₂ o : Origin) : Prop :=
  (o₁.Same o₂ ∧ o = o₁) ∨ (¬ o₁.Same o₂ ∧ o = .several)

/-- The shared units `U₁ ∩ U₂` of two unit sets (`CORE.md` 4.2). -/
def unitMeet (U₁ U₂ : List UnitIdx) : List UnitIdx := U₁.filter (fun u => decide (u ∈ U₂))

theorem Origin.Same.refl' : ∀ o : Origin, o.Same o
  | .dot => .dot
  | .one _ => .one rfl
  | .several => .several

theorem Origin.Same.symm' {o o' : Origin} : o.Same o' → o'.Same o
  | .dot => .dot
  | .one h => .one h.symm
  | .several => .several

theorem Origin.Same.trans' {o o' o'' : Origin} : o.Same o' → o'.Same o'' → o.Same o''
  | .dot, .dot => .dot
  | .one h, .one h' => .one (h.trans h')
  | .several, .several => .several

theorem Origin.Same.dot_eq {o : Origin} : Origin.Same .dot o → o = .dot
  | .dot => rfl

theorem Origin.Same.several_eq {o : Origin} : Origin.Same .several o → o = .several
  | .several => rfl

/-- What a measure type is subsumed by: a measure type of its family at a subset of its
units and a greater origin (`CORE.md` 4.2). -/
theorem TSub.measure_inv {F : FamId} {U : List UnitIdx} {o : Origin}
    {T : Ty} (h : TSub (.measure F U o) T) :
    ∃ U' o', T = .measure F U' o' ∧ (∀ u ∈ U', u ∈ U) ∧ OSub o o' := by
  cases h with
  | refl => exact ⟨U, o, rfl, fun _ hu => hu, .refl (Origin.Same.refl' o)⟩
  | measure hU hO => exact ⟨_, _, rfl, hU, hO⟩

theorem OSub.same_or_several {o o' : Origin} (h : OSub o o') : o.Same o' ∨ o' = .several := by
  cases h with
  | refl h => exact .inl h
  | several => exact .inr rfl

/-- A well-formed measure type names a family of the program, a non-empty set of its
units, and at `·` or `several` a literal unit of that set (`CORE.md` 4.3). -/
theorem MeasWF.facts {P : Program C} {Γ : Scope} {F : FamId} {U : List UnitIdx} {o : Origin}
    (h : MeasWF P Γ F U o) :
    ∃ fam, P.fam? F = some fam ∧ fam.UnitSet U ∧ LiteralAt P F U o := by
  cases h with
  | ownerless hF hU _ hL => exact ⟨_, hF, hU, fun _ => ⟨_, hF, hL⟩⟩
  | one hF hU _ _ => exact ⟨_, hF, hU, fun ho => by rcases ho with ho | ho <;> cases ho⟩

/-- The meet of two measure types of one family (`CORE.md` 4.2). For well-formed
`measure(F, U₁, o₁)` and `measure(F, U₂, o₂)`, with `o` their origin when `o₁ = o₂` and
`several` otherwise: they have a common type exactly when `U₁ ∩ U₂` is not empty and, when
`o` is `·` or `several`, holds a literal unit; and then `measure(F, U₁ ∩ U₂, o)` is a common
type, below every common type. A common type is a type well formed in `Γ` that both are
subsumed by (6.3). -/
theorem measure_meet {P : Program C} {Γ : Scope} {F : FamId} {U₁ U₂ : List UnitIdx}
    {o₁ o₂ o : Origin} (h₁ : TyWF P Γ (.measure F U₁ o₁)) (hm : MeetOrigin o₁ o₂ o) :
    ((∃ T, TSub (.measure F U₁ o₁) T ∧ TSub (.measure F U₂ o₂) T ∧ TyWF P Γ T) ↔
      (unitMeet U₁ U₂ ≠ [] ∧ LiteralAt P F (unitMeet U₁ U₂) o)) ∧
    ((unitMeet U₁ U₂ ≠ [] ∧ LiteralAt P F (unitMeet U₁ U₂) o) →
      TSub (.measure F U₁ o₁) (.measure F (unitMeet U₁ U₂) o) ∧
      TSub (.measure F U₂ o₂) (.measure F (unitMeet U₁ U₂) o) ∧
      TyWF P Γ (.measure F (unitMeet U₁ U₂) o) ∧
      ∀ T, TSub (.measure F U₁ o₁) T → TSub (.measure F U₂ o₂) T → TyWF P Γ T →
        TSub (.measure F (unitMeet U₁ U₂) o) T) := by
  have memMeet : ∀ u, u ∈ unitMeet U₁ U₂ ↔ u ∈ U₁ ∧ u ∈ U₂ := fun u => by
    simp [unitMeet]
  -- Every common type is a measure type of `F` at shared units, well formed, at an origin
  -- above `o`.
  have common : ∀ T, TSub (.measure F U₁ o₁) T → TSub (.measure F U₂ o₂) T →
      TyWF P Γ T → ∃ U' o', T = .measure F U' o' ∧ U' ≠ [] ∧
        (∀ u ∈ U', u ∈ unitMeet U₁ U₂) ∧ LiteralAt P F U' o' ∧ OSub o o' := by
    intro T t₁ t₂ hT
    obtain ⟨U', o', rfl, hU₁, hO₁⟩ := t₁.measure_inv
    obtain ⟨U'', o'', he, hU₂, hO₂⟩ := t₂.measure_inv
    cases he
    cases hT with
    | measure hW =>
      obtain ⟨fam, hF, hU, hL⟩ := hW.facts
      refine ⟨U', o', rfl, hU.1, fun u hu => (memMeet u).2 ⟨hU₁ u hu, hU₂ u hu⟩, hL, ?_⟩
      rcases hm with ⟨hs, rfl⟩ | ⟨hs, rfl⟩
      · exact hO₁
      · rcases hO₁.same_or_several with h₁' | h₁'
        · rcases hO₂.same_or_several with h₂' | h₂'
          · exact absurd (h₁'.trans' h₂'.symm') hs
          · subst h₂'; exact .several
        · subst h₁'; exact .several
  -- The meet is well formed and below both, when its units are not empty and hold a literal
  -- unit at `·` or `several`.
  have below : unitMeet U₁ U₂ ≠ [] → LiteralAt P F (unitMeet U₁ U₂) o →
      TSub (.measure F U₁ o₁) (.measure F (unitMeet U₁ U₂) o) ∧
      TSub (.measure F U₂ o₂) (.measure F (unitMeet U₁ U₂) o) ∧
      TyWF P Γ (.measure F (unitMeet U₁ U₂) o) := by
    intro hne hlit
    have os : OSub o₁ o ∧ OSub o₂ o := by
      rcases hm with ⟨hs, rfl⟩ | ⟨_, rfl⟩
      · exact ⟨.refl (Origin.Same.refl' _), .refl hs.symm'⟩
      · exact ⟨.several, .several⟩
    refine ⟨.measure (fun u hu => ((memMeet u).1 hu).1) os.1,
      .measure (fun u hu => ((memMeet u).1 hu).2) os.2, ?_⟩
    cases h₁ with
    | measure hW =>
      obtain ⟨fam, hF, hU, _⟩ := hW.facts
      have hset : fam.UnitSet (unitMeet U₁ U₂) :=
        ⟨hne, fun u hu => hU.2 u ((memMeet u).1 hu).1⟩
      rcases hm with ⟨hs, rfl⟩ | ⟨_, rfl⟩
      · cases hW with
        | ownerless hF' _ ho _ =>
          rw [hF] at hF'
          cases hF'
          obtain ⟨fam', hF'', hL⟩ := hlit ho
          rw [hF] at hF''
          cases hF''
          exact .measure (.ownerless hF hset ho hL)
        | one hF' _ hπ hown =>
          rw [hF] at hF'
          cases hF'
          exact .measure (.one hF hset hπ (fun D hDm =>
            ⟨(hown D hDm).1, fun u hu hd => (hown D hDm).2 u ((memMeet u).1 hu).1 hd⟩))
      · obtain ⟨fam', hF'', hL⟩ := hlit (.inr rfl)
        rw [hF] at hF''
        cases hF''
        exact .measure (.ownerless hF hset (.inr rfl) hL)
  refine ⟨⟨?_, ?_⟩, ?_⟩
  · rintro ⟨T, t₁, t₂, hT⟩
    obtain ⟨U', o', rfl, hne, hsub, hL, hO⟩ := common T t₁ t₂ hT
    refine ⟨?_, ?_⟩
    · obtain ⟨u, hu⟩ := List.exists_mem_of_ne_nil U' hne
      exact List.ne_nil_of_mem (hsub u hu)
    · intro ho
      have ho' : o' = .dot ∨ o' = .several := by
        rcases hO.same_or_several with hs | hs
        · rcases ho with rfl | rfl
          · exact .inl hs.dot_eq
          · exact .inr hs.several_eq
        · exact .inr hs
      obtain ⟨fam, hF, u, hu, hlu⟩ := hL ho'
      exact ⟨fam, hF, u, hsub u hu, hlu⟩
  · rintro ⟨hne, hlit⟩
    obtain ⟨t₁, t₂, hT⟩ := below hne hlit
    exact ⟨_, t₁, t₂, hT⟩
  · rintro ⟨hne, hlit⟩
    obtain ⟨t₁, t₂, hT⟩ := below hne hlit
    refine ⟨t₁, t₂, hT, fun T s₁ s₂ hT' => ?_⟩
    obtain ⟨U', o', rfl, _, hsub, _, hO⟩ := common T s₁ s₂ hT'
    exact .measure hsub hO

/-! ## Occurrences of terms -/

/-- `s` occurs in `t`: `t` itself or a subterm at any depth, through the arguments and
providers of applications too. -/
inductive Occurs : Term C → Term C → Prop where
  | refl {t : Term C} : Occurs t t
  | child {s c t : Term C} : c ∈ t.children → Occurs s c → Occurs s t

/-- An application `f[n](x̄ = ē; z̄ = κ̄) with ?ḡ := ē'` occurs in a term of context `c`
(a definition, or the root binding terms for `none`). -/
def AppIn (P : Program C) (c : Option DefId) (f : DefId) (n : Label)
    (args : List (Nat × Term C)) (lits : List (Label × LitArg)) (provs : List (Nat × Term C)) :
    Prop :=
  ∃ t ∈ P.ctxTerms c, Occurs (.apply f n args lits provs) t

/-! ## Scope and indices (`CORE.md` 5.1, 6.1) -/

/-- The labels of the parameters and results of a definition. -/
def Def.labels (d : Def C) : List Label := d.params.map (·.name) ++ d.results.map (·.name)

/-- The binders of the predicates of a definition. -/
def Def.predBinders (d : Def C) : List Label :=
  d.params.flatMap (fun p => p.refine.map (·.binder))

/-- Scopes and indices (`CORE.md` 6.1), with the uniqueness of the labels of one
definition (`CORE.md` 5.1). Name resolution is the typing judgment: a term with a name
that is not in scope has no type. -/
structure ScopeOK (P : Program C) : Prop where
  /-- The labels of the parameters and results of one definition are unique (5.1). -/
  labels : ∀ D d, P.def? D = some d → d.labels.Nodup
  /-- A definition's providers bind distinct implicits. -/
  providers : ∀ D d, P.def? D = some d → (d.providers.map (·.1)).Nodup
  /-- An application's providers bind distinct implicits. That it binds distinct parameters
  is a premise of its typing rule (`HasTy.apply`), which types every application of the
  program. -/
  application : ∀ c f n args lits provs, AppIn P c f n args lits provs → (provs.map (·.1)).Nodup
  /-- Within a definition, the binders of list operators are pairwise distinct, and each
  differs from the predicate binders. -/
  binders : ∀ D d, P.def? D = some d →
    ((P.defTerms D).flatMap Term.binders).Nodup ∧
    ∀ y ∈ (P.defTerms D).flatMap Term.binders, y ∉ d.predBinders
  /-- No application occurs in the body of a list operator. -/
  noApplyInBody : ∀ c t s L y b, t ∈ P.ctxTerms c → Occurs s t → s.listOp? = some (L, y, b) →
    ∀ f n args lits provs, ¬ Occurs (.apply f n args lits provs) b

/-! ## The ranking (`CORE.md` 6.2) -/

/-- Nodes of the dependency graph: a field (parameter or result) of a definition, an
implicit, and a dynamic unit of a family (`CORE.md` 6.2). -/
inductive Node where
  | field (D : DefId) (l : Label)
  | impl (g : ImplId)
  | unit (F : FamId) (u : UnitIdx)

/-- A row parameter of `D`: type `list(inst([D]))`, no default term, and no application of
the program binds it (`CORE.md` 5.5). -/
def RowParam (P : Program C) (D : DefId) (x : Label) : Prop :=
  ∃ d p, P.def? D = some d ∧ d.param? x = some p ∧ p.ty = .list (.inst [D]) ∧
    p.default = none ∧
    ∀ c n args lits provs, AppIn P c D n args lits provs →
      x ∉ args.map (·.1) ∧ x ∉ lits.map (·.1)

/-- A row list term of `D` (`CORE.md` 6.2, exception 1). -/
inductive RowList (P : Program C) (D : DefId) : Term C → Prop where
  | param {x : Label} : RowParam P D x → RowList P D (.param x)
  | filter {L c : Term C} {y : Label} : RowList P D L → RowList P D (.filter L y c)
  | sort {L e : Term C} {y : Label} {dir : Dir} : RowList P D L → RowList P D (.sort L y e dir)
  | top {L e : Term C} : RowList P D L → RowList P D (.top L e)

/-- A row element term of `D` (`CORE.md` 6.2, exception 1): an element binder bound by a
list operator whose list is a row list term, or `first`, `last`, `find` of one. -/
inductive RowElem (P : Program C) (D : DefId) : Term C → Prop where
  | binder {t s L b : Term C} {y : Label} : t ∈ P.defTerms D → Occurs s t →
      s.listOp? = some (L, y, b) → RowList P D L → RowElem P D (.binder y)
  | first {L : Term C} : RowList P D L → RowElem P D (.first L)
  | last {L : Term C} : RowList P D L → RowElem P D (.last L)
  | find {L c : Term C} {y : Label} : RowList P D L → RowElem P D (.find L y c)

/-- How a term reads a node: directly, as a field of a row element term (exception 1), or
as a field of `?g` (exception 2) (`CORE.md` 6.2). -/
inductive ReadKind where
  | direct
  | rowField
  | implField (g : ImplId)

/-- The subterms whose reads a term reads: all of them, except the arguments and providers
of an application, which demands nothing (`CORE.md` 6.2). -/
def Term.readChildren : Term C → List (Term C)
  | .apply .. => []
  | t => t.children

/-- `Reads P c e n k`: the term `e` of context `c` reads node `n`, in the way `k`
(`CORE.md` 6.2). -/
inductive Reads (P : Program C) : Option DefId → Term C → Node → ReadKind → Prop where
  /-- The node of a parameter it names. -/
  | param {D : DefId} {x : Label} : Reads P (some D) (.param x) (.field D x) .direct
  /-- The node of a result it names. -/
  | result {D : DefId} {r : Label} : Reads P (some D) (.result r) (.field D r) .direct
  /-- The node of `?g` for `?g`. -/
  | implicit {c : Option DefId} {g : ImplId} : Reads P c (.implicit g) (.impl g) .direct
  /-- For `e.l⟨D̄⟩`, the node of field `l` of every definition in `D̄`. -/
  | project {c : Option DefId} {e : Term C} {l : Label} {ds : List DefId} {D' : DefId} :
      D' ∈ ds → (∀ g, e ≠ .implicit g) → ¬ (c = some D' ∧ RowElem P D' e) →
      Reads P c (.project e l ds) (.field D' l) .direct
  /-- Exception 1: a projection of a row element term of `D` to a field of `D`. -/
  | projectRow {D : DefId} {e : Term C} {l : Label} {ds : List DefId} :
      D ∈ ds → RowElem P D e → Reads P (some D) (.project e l ds) (.field D l) .rowField
  /-- Exception 2: a projection of `?g`. -/
  | projectImpl {c : Option DefId} {g : ImplId} {l : Label} {ds : List DefId} {D' : DefId} :
      D' ∈ ds → Reads P c (.project (.implicit g) l ds) (.field D' l) (.implField g)
  /-- For `lit(n, F, u, ω)` with `u` dynamic, the node of `u`. -/
  | measLitUnit {c : Option DefId} {n : Rat} {F : FamId} {fam : Family C} {u : UnitIdx}
      {ω : Owner} :
      P.fam? F = some fam → fam.UnitDynamic u → Reads P c (.measLit n F u ω) (.unit F u) .direct
  /-- For `lit(…, ω)` with `ω = r.l̄`, the reads of the term `r.l̄`. -/
  | measLitOwner {c : Option DefId} {n : Rat} {F : FamId} {u : UnitIdx} {r : Root}
      {segs : List Seg} {m : Node} {k : ReadKind} :
      Reads P c (Path.spell r segs) m k → Reads P c (.measLit n F u (.path (.read r segs))) m k
  /-- For `e in u` with `u` dynamic, the node of `u`. -/
  | inUnit {c : Option DefId} {e : Term C} {u : UnitRef} {fam : Family C} :
      P.fam? u.fam = some fam → fam.UnitDynamic u.idx →
      Reads P c (.inUnit e u) (.unit u.fam u.idx) .direct
  /-- For `prim(…, fresh(G, ω))` with `ω = r.l̄`, the reads of the term `r.l̄`. -/
  | freshOwner {c : Option DefId} {op : Op} {es : List (Term C)} {G : FamId} {r : Root}
      {segs : List Seg} {m : Node} {k : ReadKind} :
      Reads P c (Path.spell r segs) m k →
      Reads P c (.prim op es (.fresh G (.path (.read r segs)))) m k
  /-- For `sum(…, own(F, ω))` with `ω = r.l̄`, the reads of the term `r.l̄`. -/
  | sumOwner {c : Option DefId} {e e' : Term C} {y : Label} {F : FamId} {r : Root}
      {segs : List Seg} {m : Node} {k : ReadKind} :
      Reads P c (Path.spell r segs) m k →
      Reads P c (.sum e y e' (.own F (.path (.read r segs)))) m k
  /-- Whatever its subterms read, except the arguments and providers of an application. -/
  | sub {c : Option DefId} {s t : Term C} {m : Node} {k : ReadKind} :
      s ∈ t.readChildren → Reads P c s m k → Reads P c t m k

/-- `t` is a provider term of `g` in context `c`: a provider `?g := t` of the definition
`c`, or a binding `?g := t` of an application in a term of `c` (`CORE.md` 5.4). -/
def ProviderTerm (P : Program C) (c : Option DefId) (g : ImplId) (t : Term C) : Prop :=
  (∃ D d, c = some D ∧ P.def? D = some d ∧ (g, t) ∈ d.providers) ∨
  (∃ f n args lits provs, AppIn P c f n args lits provs ∧ (g, t) ∈ provs)

/-- `t` occurs in context `c` at a position that is not a provider: it is a default term, a
predicate, a result body, a scale term or a root binding term, or a subterm other than a
provider of an application. One term may occur both here and as a provider
(`ProviderTerm`). -/
def PlainOcc (P : Program C) (c : Option DefId) (t : Term C) : Prop :=
  t ∈ P.plainTerms c ∨ ∃ s ∈ P.ctxTerms c, ∃ r, Occurs r s ∧ t ∈ r.plainChildren

/-- The root binding of `g` and every provider binding of `g` are applications of `f`
(`CORE.md` 6.2, exception 2). -/
def PassThrough (P : Program C) (g : ImplId) (f : DefId) : Prop :=
  (∃ ι n args lits provs, P.impl? g = some ι ∧ ι.root = .term (.apply f n args lits provs)) ∧
  ∀ c t, ProviderTerm P c g t → ∃ n args lits provs, t = .apply f n args lits provs

/-- The edges of the dependency graph (`CORE.md` 6.2). `Edge P a b L`: node `a` reads node
`b`, and `L` holds when an exception lets the edge go to a rank no higher than `a`'s. -/
inductive Edge (P : Program C) : Node → Node → Prop → Prop where
  /-- Of a parameter: its default term. -/
  | default {D : DefId} {d : Def C} {p : Param C} {e : Term C} {m : Node} {k : ReadKind} :
      P.def? D = some d → p ∈ d.params → p.default = some e → Reads P (some D) e m k →
      Edge P (.field D p.name) m (k = .rowField)
  /-- Of a parameter: its predicates. -/
  | pred {D : DefId} {d : Def C} {p : Param C} {q : Pred C} {m : Node} {k : ReadKind} :
      P.def? D = some d → p ∈ d.params → q ∈ p.refine → Reads P (some D) q.cond m k →
      Edge P (.field D p.name) m (k = .rowField)
  /-- Of a parameter: the path of its declared origin when its type contains
  `measure(F, U, one(π))`. -/
  | origin {D : DefId} {d : Def C} {p : Param C} {r : Root} {segs : List Seg} {m : Node}
      {k : ReadKind} :
      P.def? D = some d → p ∈ d.params → Origin.one (.read r segs) ∈ p.ty.origins →
      Reads P (some D) (Path.spell r segs) m k → Edge P (.field D p.name) m (k = .rowField)
  /-- Of a parameter: every dynamic unit of every unit set at an origin `one(π)` in its
  type. -/
  | unit {D : DefId} {d : Def C} {p : Param C} {F : FamId} {fam : Family C}
      {U : List UnitIdx} {π : Path} {u : UnitIdx} :
      P.def? D = some d → p ∈ d.params → (F, U, Origin.one π) ∈ p.ty.measures →
      P.fam? F = some fam → u ∈ U → fam.UnitDynamic u → Edge P (.field D p.name) (.unit F u) False
  /-- Of a result: its body. -/
  | result {D : DefId} {d : Def C} {r : Result C} {m : Node} {k : ReadKind} :
      P.def? D = some d → r ∈ d.results → Reads P (some D) r.body m k →
      Edge P (.field D r.name) m (k = .rowField)
  /-- Of an implicit: its root binding term. -/
  | rootBinding {g : ImplId} {ι : Implicit C} {e : Term C} {m : Node} {k : ReadKind} :
      P.impl? g = some ι → ι.root = .term e → Reads P none e m k →
      Edge P (.impl g) m (k = .rowField)
  /-- Of an implicit: every provider term that binds it, in a definition or in an
  application. -/
  | provider {c : Option DefId} {g : ImplId} {e : Term C} {m : Node} {k : ReadKind} :
      ProviderTerm P c g e → Reads P c e m k → Edge P (.impl g) m (k = .rowField)
  /-- Of a dynamic unit: its scale terms, one per declarer, each a term of its declarer. -/
  | scale {F : FamId} {fam : Family C} {u : UnitIdx} {D : DefId} {e : Term C} {m : Node}
      {k : ReadKind} :
      P.fam? F = some fam → fam.Declares D u e → Reads P (some D) e m k →
      Edge P (.unit F u) m (k = .rowField)
  /-- Of a parameter `x` of `f`: the reads of every argument `x = e` of an application of
  `f` that is not a provider. -/
  | argument {c : Option DefId} {f : DefId} {n : Label} {args : List (Nat × Term C)}
      {lits : List (Label × LitArg)} {provs : List (Nat × Term C)} {x : Label} {e : Term C}
      {m : Node} {k : ReadKind} :
      PlainOcc P c (.apply f n args lits provs) → (x, e) ∈ args → Reads P c e m k →
      Edge P (.field f x) m (k = .rowField)
  /-- Of a parameter `x` of `f`: the reads of every argument `x = e` of an application of
  `f` that is a provider `?g := f[n](…)`. Exception 2 applies when `g` is passed through. -/
  | providerArgument {c : Option DefId} {g : ImplId} {f : DefId} {n : Label}
      {args : List (Nat × Term C)} {lits : List (Label × LitArg)}
      {provs : List (Nat × Term C)} {x : Label} {e : Term C} {m : Node} {k : ReadKind} :
      ProviderTerm P c g (.apply f n args lits provs) → (x, e) ∈ args → Reads P c e m k →
      Edge P (.field f x) m (k = .rowField ∨ (k = .implField g ∧ PassThrough P g f))

/-- There is a rank per node such that every edge goes to a lower rank, or, under an
exception, to a rank no higher (`CORE.md` 6.2). -/
def Ranks (P : Program C) : Prop :=
  ∃ rank : Node → Nat, ∀ a b L, Edge P a b L → rank b < rank a ∨ (L ∧ rank b ≤ rank a)

/-- The heights of the definitions (`CORE.md` 6.2): every application in the terms of `D`
is of a definition of lower height, and so is the element definition `d` of every
parameter of `D` of type `list(inst([d]))`, except `d = D` for a row parameter. -/
def Heights (P : Program C) : Prop :=
  ∃ height : DefId → Nat,
    (∀ D f n args lits provs, AppIn P (some D) f n args lits provs → height f < height D) ∧
    (∀ D d p e, P.def? D = some d → p ∈ d.params → p.ty = .list (.inst [e]) →
      ¬ (e = D ∧ RowParam P D p.name) → height e < height D)

/-- The program is ranked (`CORE.md` 6.2). -/
def Ranked (P : Program C) : Prop := Ranks P ∧ Heights P

/-! ## Program well-formedness and acceptance (`CORE.md` 6.4, 6.5) -/

/-- A program is well typed (`CORE.md` 6.4). One field per item. -/
structure WellTyped (P : Program C) : Prop where
  /-- 1. Every declared type is well formed (4.3). -/
  declared : ∀ D d, P.def? D = some d →
    (∀ p ∈ d.params, TyWF P ⟨some D, []⟩ p.ty) ∧ (∀ r ∈ d.results, TyWF P ⟨some D, []⟩ r.ty)
  implicitWF : ∀ ι ∈ P.implicits, TyWF P .root ι.ty ∧ ImplTyOK P ι.ty
  /-- 2. The units of every family have distinct names; every literal scale is greater
  than zero; and every scale term is typed `scalar(number)` in the scope of its declarer.
  The declarers of a dynamic unit are a non-empty set of definitions (`CORE.md` 3.3, 5.1),
  written as a list without repetition. -/
  families : ∀ fam ∈ P.families, (fam.units.map (·.name)).Nodup ∧
    ∀ un ∈ fam.units, (∀ s, un.scale = .lit s → 0 < s) ∧
      ∀ ds, un.scale = .dyn ds → ds ≠ [] ∧ (ds.map (·.1)).Nodup ∧
        ∀ D e, (D, e) ∈ ds → (P.def? D).isSome ∧ HasTy P ⟨some D, []⟩ e (.scalar .number)
  /-- 3. Every default term has its parameter's declared type. -/
  defaults : ∀ D d, P.def? D = some d → ∀ p ∈ d.params, ∀ e, p.default = some e →
    HasTy P ⟨some D, []⟩ e p.ty
  /-- 3. Every predicate condition is typed `boolean` with `y` of the parameter's type. -/
  preds : ∀ D d, P.def? D = some d → ∀ p ∈ d.params, ∀ q ∈ p.refine,
    HasTy P ⟨some D, [(q.binder, p.ty)]⟩ q.cond .boolean
  /-- 3. Every result body has its result's declared type. -/
  results : ∀ D d, P.def? D = some d → ∀ r ∈ d.results, HasTy P ⟨some D, []⟩ r.body r.ty
  /-- 4. Every provider term of a definition has the declared type of its implicit, in the
  definition's scope, and no definition has a provider of `?now`. -/
  providers : ∀ D d, P.def? D = some d → ∀ q ∈ d.providers,
    q.1 ≠ P.now ∧ ∃ T, P.implTy? q.1 = some T ∧ HasTy P ⟨some D, []⟩ q.2 T
  /-- 4. No application binds `?now`. -/
  nowApplications : ∀ c f n args lits provs, AppIn P c f n args lits provs →
    ∀ q ∈ provs, q.1 ≠ P.now
  /-- 5. Every root binding term has the declared type of its implicit in `Γ_root` and
  contains no list operator. -/
  rootTerms : ∀ ι ∈ P.implicits, ∀ e, ι.root = .term e →
    HasTy P .root e ι.ty ∧ ∀ s, Occurs s e → ¬ s.IsListOp
  /-- 5. The program has `?now` and `?effective`, both of type `scalar(date)` with the root
  binding `instant`, and no other implicit has the root binding `instant`. -/
  now : P.impl? P.now = some ⟨.scalar .date, .instant⟩
  effective : P.impl? P.effective = some ⟨.scalar .date, .instant⟩
  nowEffective : P.now ≠ P.effective
  instant : ∀ g ι, P.impl? g = some ι → ι.root = .instant → g = P.now ∨ g = P.effective
  /-- 6. Every parameter `x` of an instance type of `f` has a default term, or every
  application of `f` binds `x` and no parameter of the program has type
  `list(inst([f]))`. -/
  instParams : ∀ f d, P.def? f = some d → ∀ p ∈ d.params, ∀ ds, p.ty = .inst ds →
    p.default.isSome ∨
      ((∀ c n args lits provs, AppIn P c f n args lits provs → p.name ∈ args.map (·.1)) ∧
        ∀ D' d', P.def? D' = some d' → ∀ p' ∈ d'.params, p'.ty ≠ .list (.inst [f]))
  /-- 7. Scopes and indices are as 6.1 requires. -/
  scope : ScopeOK P

/-- A program is accepted when it is well typed and ranked (`CORE.md` 6.5). -/
def Accepted (P : Program C) : Prop := WellTyped P ∧ Ranked P

/-! ## Instance sites and well-formed requests (`CORE.md` 7.2) -/

/-- A segment of a path pattern: a label or the wildcard `*` (`CORE.md` 7.2). -/
inductive PatSeg where
  | label (l : Label)
  | star

/-- A path matches a pattern of its length whose labels are its labels and whose
wildcards stand where it has positions (`CORE.md` 7.2). -/
def Matches : Key → List PatSeg → Prop
  | [], [] => True
  | .label l :: k, .label l' :: q => l = l' ∧ Matches k q
  | .pos _ :: k, .star :: q => Matches k q
  | _, _ => False

/-- The parameters of `d` outside `x̄` and `z̄`. -/
def Def.unbound (d : Def C) (args : List (Nat × Term C)) (lits : List (Label × LitArg)) :
    List Label :=
  d.paramNames.filter (fun x => !((args.map (·.1) ++ lits.map (·.1)).contains x))

/-- The instance sites `(q, f, X)` of a request with root `f₀` (`CORE.md` 7.2). -/
inductive Site (P : Program C) (f₀ : DefId) : List PatSeg → DefId → List Label → Prop where
  | root {d : Def C} : P.def? f₀ = some d → Site P f₀ [] f₀ d.paramNames
  | rootApp {f : DefId} {d : Def C} {n : Label} {args : List (Nat × Term C)}
      {lits : List (Label × LitArg)} {provs : List (Nat × Term C)} :
      AppIn P none f n args lits provs → P.def? f = some d →
      Site P f₀ [.label n] f (d.unbound args lits)
  | app {q : List PatSeg} {D : DefId} {X : List Label} {f : DefId} {d : Def C} {n : Label}
      {args : List (Nat × Term C)} {lits : List (Label × LitArg)} {provs : List (Nat × Term C)} :
      Site P f₀ q D X → AppIn P (some D) f n args lits provs → P.def? f = some d →
      Site P f₀ (q ++ [.label n]) f (d.unbound args lits)
  | rows {q : List PatSeg} {D : DefId} {X : List Label} {x : Label} {e : DefId} {d : Def C} :
      Site P f₀ q D X → x ∈ X → P.paramTy? D x = some (.list (.inst [e])) → P.def? e = some d →
      Site P f₀ (q ++ [.label x, .star]) e d.paramNames

/-- Key `k` is constrained by parameter `x` of `f` (`CORE.md` 7.2). -/
def Constrained (P : Program C) (f₀ : DefId) (k : Key) (f : DefId) (x : Label) : Prop :=
  ∃ q X, Site P f₀ q f X ∧ x ∈ X ∧ Matches k (q ++ [.label x])

/-- A request value of the shape of a type (`CORE.md` 7.2). A type that contains an
instance type, other than `list(inst([d]))`, has no shape. -/
inductive Shape (P : Program C) : Ty → ReqVal C → Prop where
  | boolean {b : Bool} : Shape P .boolean (.lit (.bool b))
  | scalar {c : Lit C} {k : Kind} : c.kind? = some k → Shape P (.scalar k) (.lit c)
  | measure {F : FamId} {fam : Family C} {U : List UnitIdx} {o : Origin} {n : Rat}
      {u : UnitIdx} :
      P.fam? F = some fam → u ∈ U → ((o = .dot ∨ o = .several) → fam.UnitLiteral u) →
      Shape P (.measure F U o) (.mag n u)
  | range {R : RTy} {a b : ReqVal C} :
      Shape P R.toTy a → Shape P R.toTy b → Shape P (.range R) (.range a b)
  | list {T : Ty} {vs : List (ReqVal C)} :
      T.hasInst = false → (∀ v ∈ vs, Shape P T v) → Shape P (.list T) (.list vs)
  | rows {d : DefId} {n : Nat} : Shape P (.list (.inst [d])) (.rows n)

/-- A well-formed request (`CORE.md` 7.2). -/
structure ReqOK (P : Program C) (pr : Prim C) (σ : Request C) : Prop where
  /-- The root is a definition, and every parameter of it of an instance type has a
  default term. -/
  root : ∃ d, P.def? σ.root = some d ∧ ∀ p ∈ d.params, ∀ ds, p.ty = .inst ds →
    p.default.isSome
  /-- The keys are distinct. -/
  distinct : (σ.values.map (·.1)).Nodup
  /-- The instant carries an offset. -/
  offset : (pr.dateOffset σ.instant).isSome
  /-- Every key carries a value of the shape of every parameter that constrains it. -/
  shapes : ∀ k v, (k, v) ∈ σ.values → ∀ f x T, Constrained P σ.root k f x →
    P.paramTy? f x = some T → Shape P T v

/-! ## Typing of values, thunks and frames (`CORE.md` 7.13) -/

/-- An evaluation relation: `ev Φ e out` is `P, σ, Φ ⊢ e ⇓ out` (`CORE.md` 7.1). -/
abbrev EvalRel (C : Carrier) := Frame C → Term C → Outcome C → Prop

/-- "`π` has outcome `out` in `Φ`": the path rule of `CORE.md` 7.9. `self` evaluates to
`val(inst(i))` with `i` the frame's instance; `r.l̄` is the term it spells. -/
def PathOut (ev : EvalRel C) (Φ : Frame C) : Path → Outcome C → Prop
  | .self, out => out = .val (.inst Φ.inst)
  | .read r segs, out => ev Φ (Path.spell r segs) out

/-- The owner of a measure value fits its family, its unit set and its origin
(`CORE.md` 7.13): `w` is none or an instance of an owner of `F` that declares every dynamic
unit of `U`, and for `o = ·`, `w` is none; for `o = one(π)`, `π` has outcome
`val(inst(w))` in `Φ`; for `several`, nothing more. That `w` is none for a static `F`
follows (`MeasOK.static_none`). That the owner is a well-typed instance is the premise
`InstOK` of `ValTy.meas`. -/
def MeasOK (P : Program C) (ev : EvalRel C) (Φ : Frame C) (F : FamId) (U : List UnitIdx)
    (w : Option (Inst C)) : Origin → Prop
  | o => ∃ fam, P.fam? F = some fam ∧ (∀ i, w = some i → fam.OwnerFor U i.def_) ∧
      match o with
      | .dot => w = none
      | .one π => ∃ i, w = some i ∧ PathOut ev Φ π (.val (.inst i))
      | .several => True

/-- The owner of a measure value of a static family is none (`CORE.md` 7.13): an owner
declares a dynamic unit. -/
theorem MeasOK.static_none {P : Program C} {ev : EvalRel C} {Φ : Frame C} {F : FamId}
    {U : List UnitIdx} {w : Option (Inst C)} {o : Origin} {fam : Family C}
    (h : MeasOK P ev Φ F U w o) (hF : P.fam? F = some fam) (hs : fam.Static) : w = none := by
  obtain ⟨fam', hF', hown, _⟩ := h
  rw [hF] at hF'
  cases hF'
  cases w with
  | none => rfl
  | some i =>
    obtain ⟨u, e, ds, hu, _⟩ := (hown i rfl).1
    exact absurd ⟨u, ds, hu⟩ hs

/-- Transport of an origin `o'` at `Φ'` to `o` at `Φ` (`CORE.md` 7.13): `o = several`; or
`o = o' = ·`; or `o = one(π)`, `o' = one(π')`, and for every `w`, if `π'` has outcome
`val(inst(w))` in `Φ'`, then `π` has outcome `val(inst(w))` in `Φ`. Where `π'` has no such
outcome, no value has origin `one(π')` at `Φ'`, so the thunk's outcome is a veto. -/
inductive OTransport (ev : EvalRel C) : Frame C → Origin → Frame C → Origin → Prop where
  | several {Φ' Φ : Frame C} {o' : Origin} : OTransport ev Φ' o' Φ .several
  | dot {Φ' Φ : Frame C} : OTransport ev Φ' .dot Φ .dot
  | one {Φ' Φ : Frame C} {π' π : Path} :
      (∀ w, PathOut ev Φ' π' (.val (.inst w)) → PathOut ev Φ π (.val (.inst w))) →
      OTransport ev Φ' (.one π') Φ (.one π)

/-- Transport `T' @ Φ' ⊑ T @ Φ` (`CORE.md` 7.13): the same structure, `inst(D̄')` against
`inst(D̄)` with `D̄' ⊆ D̄`, each unit set `U'` against `U` with `U ⊆ U'`, and each origin
transported. -/
inductive Transport (ev : EvalRel C) : Frame C → Ty → Frame C → Ty → Prop where
  | boolean {Φ' Φ : Frame C} : Transport ev Φ' .boolean Φ .boolean
  | scalar {Φ' Φ : Frame C} {k : Kind} : Transport ev Φ' (.scalar k) Φ (.scalar k)
  | measure {Φ' Φ : Frame C} {F : FamId} {U' U : List UnitIdx} {o' o : Origin} :
      (∀ u ∈ U, u ∈ U') → OTransport ev Φ' o' Φ o →
      Transport ev Φ' (.measure F U' o') Φ (.measure F U o)
  | rangeScalar {Φ' Φ : Frame C} {k : RKind} :
      Transport ev Φ' (.range (.scalar k)) Φ (.range (.scalar k))
  | rangeMeasure {Φ' Φ : Frame C} {F : FamId} {U' U : List UnitIdx} {o' o : Origin} :
      (∀ u ∈ U, u ∈ U') → OTransport ev Φ' o' Φ o →
      Transport ev Φ' (.range (.measure F U' o')) Φ (.range (.measure F U o))
  | list {Φ' Φ : Frame C} {T' T : Ty} :
      Transport ev Φ' T' Φ T → Transport ev Φ' (.list T') Φ (.list T)
  | inst {Φ' Φ : Frame C} {ds' ds : List DefId} :
      (∀ d ∈ ds', d ∈ ds) → Transport ev Φ' (.inst ds') Φ (.inst ds)

/-- Implicit bindings `E` bind every implicit parameter of the program (`CORE.md` 7.13). -/
def ImplComplete (P : Program C) (E : List (ImplId × IBind C)) : Prop :=
  ∀ g, g < P.implicits.length → (E.lookup g).isSome

mutual

/-- Value typing `Φ ⊨ v : T` (`CORE.md` 7.13). -/
inductive ValTy (P : Program C) (ev : EvalRel C) : Frame C → Value C → Ty → Prop where
  | bool {Φ : Frame C} {b : Bool} : ValTy P ev Φ (.bool b) .boolean
  | scalar {Φ : Frame C} {v : Value C} {k : Kind} : v.kind? = some k → ValTy P ev Φ v (.scalar k)
  | meas {Φ : Frame C} {q : Rat} {F : FamId} {U : List UnitIdx} {w : Option (Inst C)}
      {o : Origin} :
      MeasOK P ev Φ F U w o → (∀ i, w = some i → InstOK P ev i) →
      ValTy P ev Φ (.meas q F w) (.measure F U o)
  | range {Φ : Frame C} {lo hi : Value C} {R : RTy} :
      ValTy P ev Φ lo R.toTy → ValTy P ev Φ hi R.toTy → ValTy P ev Φ (.range lo hi) (.range R)
  | list {Φ : Frame C} {ℓs : List (Thunk C)} {T : Ty} :
      (∀ ℓ ∈ ℓs, ThunkTy P ev Φ ℓ T) → ValTy P ev Φ (.list ℓs) (.list T)
  | inst {Φ : Frame C} {i : Inst C} {ds : List DefId} :
      InstOK P ev i → i.def_ ∈ ds → ValTy P ev Φ (.inst i) (.inst ds)

/-- A thunk of type `T` at `Φ` (`CORE.md` 7.13): a ready value of type `T`; a veto term with
a frame well typed for some scope; or a term `e` with a frame `Φ'` well typed for `Γ'`,
`Γ' ⊢ e : T'`, and `T'` at `Φ'` transported to `T` at `Φ`. -/
inductive ThunkTy (P : Program C) (ev : EvalRel C) : Frame C → Thunk C → Ty → Prop where
  | ready {Φ : Frame C} {v : Value C} {T : Ty} :
      ValTy P ev Φ v T → ThunkTy P ev Φ (.ready v) T
  | veto {Φ Φ' : Frame C} {Γ' : Scope} {vk : VetoKind} {m : String} {T : Ty} :
      FrameOK P ev Φ' Γ' → ThunkTy P ev Φ (.term (.veto vk m) Φ') T
  | term {Φ Φ' : Frame C} {Γ' : Scope} {e : Term C} {T' T : Ty} :
      FrameOK P ev Φ' Γ' → HasTy P Γ' e T' → Transport ev Φ' T' Φ T →
      ThunkTy P ev Φ (.term e Φ') T

/-- A well-typed instance `inst(f, p, A, E)` (`CORE.md` 7.13): every argument thunk binding
a parameter `x` has type `T_x` at the instance frame, every literal argument is one the
Application rule admits for its parameter, every implicit binding in `E` is well typed, and
`E` binds every implicit. -/
inductive InstOK (P : Program C) (ev : EvalRel C) : Inst C → Prop where
  | mk {f : DefId} {d : Def C} {p : Key} {A : List (Label × Bound C)}
      {E : List (ImplId × IBind C)} :
      P.def? f = some d →
      (∀ x ℓ T, (x, Bound.thunk ℓ) ∈ A → d.paramTy? x = some T →
        ThunkTy P ev ((Inst.mk f p A E).frame d) ℓ T) →
      (∀ z κ, (z, Bound.lit κ) ∈ A → ∃ T, d.paramTy? z = some T ∧ LitArgOK T κ) →
      (∀ b ∈ E, IBindOK P ev b) → ImplComplete P E →
      InstOK P ev (.mk f p A E)

/-- A well-typed implicit binding (`CORE.md` 7.13): `root`, or a thunk of `g`'s declared
type at any frame. -/
inductive IBindOK (P : Program C) (ev : EvalRel C) : ImplId × IBind C → Prop where
  | root {g : ImplId} : IBindOK P ev (g, .root)
  | thunk {g : ImplId} {T : Ty} {Φ : Frame C} {ℓ : Thunk C} :
      P.implTy? g = some T → ThunkTy P ev Φ ℓ T → IBindOK P ev (g, .thunk ℓ)

/-- A frame well typed for a scope (`CORE.md` 7.13). For `Γ = (D, y₁ : T₁, …, yₘ : Tₘ)`:
`Φ ⊨ inst(i) : inst([D])`, every binding in `E` well typed, `E` binding every implicit, and
`B` binding each `yⱼ` to a thunk of type `Tⱼ` at `Φ`. For `Γ_root`: every binding in `E`
well typed, `E` binding every implicit, and `B` empty. -/
inductive FrameOK (P : Program C) (ev : EvalRel C) : Frame C → Scope → Prop where
  | defn {i : Inst C} {E : List (ImplId × IBind C)} {B : List (Label × Thunk C)} {D : DefId}
      {bs : List (Label × Ty)} :
      ValTy P ev (.mk i E B) (.inst i) (.inst [D]) →
      (∀ b ∈ E, IBindOK P ev b) → ImplComplete P E →
      (∀ yT ∈ bs, ((Frame.mk i E B).binder? yT.1).isSome) →
      (∀ yT ∈ bs, ∀ ℓ, (Frame.mk i E B).binder? yT.1 = some ℓ →
        ThunkTy P ev (.mk i E B) ℓ yT.2) →
      FrameOK P ev (.mk i E B) ⟨some D, bs⟩
  | root {i : Inst C} {E : List (ImplId × IBind C)} :
      (∀ b ∈ E, IBindOK P ev b) → ImplComplete P E → FrameOK P ev (.mk i E []) ⟨none, []⟩

end

/-- An outcome of type `T` at `Φ`: `val(v)` with `Φ ⊨ v : T`, or any veto (`CORE.md` 7.13). -/
def OutTy (P : Program C) (ev : EvalRel C) (Φ : Frame C) : Outcome C → Ty → Prop
  | .val v, T => ValTy P ev Φ v T
  | .veto _, _ => True

end LemmaCore
