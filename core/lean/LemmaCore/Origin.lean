import LemmaCore.Termination

/-!
# Origin soundness (`CORE.md` 12, theorem 6)

`Og P A d Δ t ot` is the static origin judgment of `CORE.md` 6.3 over the model's terms, in
definition `d` with element binders of origins `Δ`. An origin (`Orig`) is `·` (`dot`),
`one(π)` with `π` the frame's instance (`Pi.self`) or a term (`Pi.term`), or `several`. An
`OTy` is an origin for a measure term, the element origin of a list term, for a term of
an instance type the definitions its instance may be of (`OTy.inst`, the typing the
projection rule reads), or no claim (`top`, for a term without a measure value of its own).
`A : OAssign` declares the origin of every parameter and result.

The claims: `·` and `several` mean no owner, `one(π)` the instance `π` evaluates to. So a
value of origin `several` has no owner: values of several origins are combined only by a
`loose` result, which drops the owner in a literal unit (`CORE.md` 6.3, 7.10). Weakening
(`OWeak`) goes from any origin type to no claim and from `·` to `several`, never from
`one(π)` to `several`; a kept operand or a kept fold is never weakened to `several`
(`Og.weak`, `kept_not_several`), and a join weakens each operand (`oc`), not the operand's
own judgment.

The rules: literals (`one(t)` for an owner term, `·` without an owner, `one(self)`),
parameters and results at their declared origins (a result whose body is flat, a veto, at
every origin type: `resultFlat`), element binders at their list's element
origin, implicit parameters at their origin type (`impOT`: the definitions of an instance
type, no owner for a measure), projections lifting the field's origin into the caller
(`Lift`: `self` becomes the record term, a field path of the callee becomes the same path
under the record) for every definition the record's origin allows (`projectT`), or for every
definition with the field when the record has no instance origin (`project`, for example a
record read from an implicit parameter); joins for `choose`, `select`, `and`, `or`, list
literals and `append` (each operand at an origin type that weakens to the join's: equal
origins, or `·` and `several` at `several`); conversions keeping their operand's origin; `keep`
results keeping their operand's origin, which is not `several`; `loose` results `several`, in a unit
with a literal scale by their typing (`loose_literal_unit`, `loose_fold_literal_unit`);
products and powers into a family (`fresh`) at their owner's origin; measure folds that keep
an element's owner at their body's origin when it is local and not `several` (an empty sum at
the origin of its zero literal), and loose folds (a `sum`, `avg`, `min` or `max` over values
of several origins) at `several`, with a zero without an owner; a range of measures at the
join of its ends' origins, and its `lower` and `upper` end at the range's origin (a span, the
conversion of their difference, too, when it is not `several`: `og_span`); membership in a
range is a boolean. Every flowing subterm is judged, since its instances and lists flow into
the result. An application's arguments are part of the `apply` rule: a literal sized by the
instance it binds is for a parameter of origin `one(self)`; a flat argument (a veto) binds
every parameter; any other argument has the parameter's origin read through the binding (`BindL`, `BindP`: a callee origin that is a path
`x.f₁…fₙ` from a parameter `x` is the caller's path `a.f₁…fₙ` from the argument `a` bound to
`x`).

`OrigOK` states the program-level conditions: result bodies and parameter defaults have their
declared origins; a request value of a measure or range parameter is sized as its declared
origin says (`reqOrig`); providers and globals are judged at their implicit's origin type;
the rows of a rows parameter fit its declared origin; declared origins are local (`Path`:
parameters, results and projections of them, which read only the frame's instance); and they
claim an origin for every measure of the member's type (`Measured`), so a measure result is
never without a claim.

## The semantics of an origin term

`one(π)` claims that the owner is the instance `π` evaluates to in the same frame. Evaluation
is not monotone in fuel (`isVeto(x)` is `true` while `x` runs out of fuel and `false` with
more), so this claim holds only at fuels at or above the termination bound. The claims
(`OwnOK`) are therefore fuel free: `Fix fr π i`, `π` evaluates to `inst i` at every large
enough fuel, with the record of a projection path fixed on the way (`PathFix`), so that a
path can be transported into the caller of a projection and into the callee of an
application.

The invariant (`FrameO`, `InstO`, `LazyO`, `ValO`) carries these claims: every thunk of a
frame (binders, implicit bindings, instance arguments, list elements) is a judged term in an
invariant frame, or a ready value, whose claim implies the claim it is used at.

`step_o` shows that one `step` keeps the claims, for any evaluator that keeps them and whose
instance values are fixed (`EvO`, `EvFix`). For a ranked program (`Ranked`, theorem 2),
`step` at fuel `n + 1` above a demand's measure only reads ranked demands of smaller measure
(`step_good`), so it is the step of `eval n` restricted to those (`restrictEv`), whose values
are fixed by termination (`ranked_pathFix`). Induction on the measure (`big_o`) gives origin
soundness at every fuel above the termination bound (`origin_soundness`): a value of origin
`·` or `several` has no owner (`origin_dot`, `origin_several`), the owner of a value of
origin `one(π)` is exactly the instance `π` evaluates to there (`origin_term`), so
the operands of a `keep` of one origin share their owner (`keep_owner_term`,
`keep_owner_self`).
-/

namespace LemmaCore

variable {S K : Type}

/-! ## Origins -/

inductive Pi (S : Type) where
  | self
  | term (t : Term S)

inductive Orig (S : Type) where
  | dot
  | one (π : Pi S)
  | several

/-- The origin of a measure term, the element origin of a list term, the definitions an
instance term's value may be an instance of, or no claim (`top`: a term without a measure
value of its own, or one whose owner is not known statically). -/
inductive OTy (S : Type) where
  | leaf (o : Orig S)
  | list (t : OTy S)
  | inst (defs : List Nat)
  | top

structure OAssign (S : Type) where
  par : Nat → Nat → OTy S
  res : Nat → Nat → OTy S

inductive Path : Term S → Prop
  | param (d i : Nat) : Path (.param d i)
  | result (d i : Nat) : Path (.result d i)
  | project {r : Term S} (f : String) : Path r → Path (.project r f)

def Orig.Local : Orig S → Prop
  | .one (.term t) => Path t
  | _ => True

def OTy.Local : OTy S → Prop
  | .leaf o => o.Local
  | .list t => t.Local
  | .inst _ => True
  | .top => True

/-- Weakening: every origin type to no claim, and `·` to `several` (neither has an owner).
An origin `one(π)` is never weakened to `several`: a value of origin `several` has no
owner (`CORE.md` 3.3, 6.3), so values of different origins are joined by a `loose` result. -/
inductive OWeak : OTy S → OTy S → Prop
  | refl (t : OTy S) : OWeak t t
  | top (t : OTy S) : OWeak t .top
  | dotSeveral : OWeak (.leaf .dot) (.leaf .several)
  | list {a b : OTy S} : OWeak a b → OWeak (.list a) (.list b)

def ElemOf : OTy S → OTy S → Prop
  | .list t, e => e = t
  | .leaf _, e => e = .top
  | .inst _, e => e = .top
  | .top, e => e = .top

def memberOrig (A : OAssign S) : Term S → OTy S
  | .param d i => A.par d i
  | .result d i => A.res d i
  | _ => .top

/-- A list of values of origin type `t`: no claim stays no claim. -/
def listOT : OTy S → OTy S
  | .top => .top
  | t => .list t

/-- The origin type of an implicit parameter of type `ty`: the definitions of an instance
type, and no owner for a measure (`·` in a static family, `several` otherwise: a value
read from an implicit parameter is not sized by an instance of the scope, `CORE.md` 6.3),
under its list constructors; no claim otherwise. Its claim (`iclaim`) reads no frame, so a
binding judged at it in one frame is read at it in every other. -/
def implOT (P : Program S K) : Ty K → OTy S
  | .list t => listOT (implOT P t)
  | .inst ds => .inst ds
  | .measure F _ => match P.families[F]? with
    | some fam => if fam.static then .leaf .dot else .leaf .several
    | none => .top
  | .mrange F _ => match P.families[F]? with
    | some fam => if fam.static then .leaf .dot else .leaf .several
    | none => .top
  | _ => .top

/-- The origin type of implicit `g` of program `P`. -/
def impOT (P : Program S K) (g : Nat) : OTy S :=
  match P.implicits[g]? with
  | some (_, ty) => implOT P ty
  | none => .top

def reqOrig (pd : ParamDecl S K) (fam : Family S) : Orig S :=
  match pd.origin with
  | some t => .one (.term t)
  | none => if fam.static then .dot else .one .self

/-- The declared origin of a rows parameter of definition `rd`: a list of instances of `rd`. -/
def RowsOT (rd : Nat) : OTy S → Prop
  | .leaf _ => True
  | .list (.leaf _) => True
  | .list (.list _) => True
  | .list (.inst ds) => rd ∈ ds
  | .list .top => True
  | .inst _ => False
  | .top => True

inductive Flat : Term S → Prop
  | lit (l : Lit S) : Flat (.lit l)
  | veto (m : Option String) : Flat (.veto m)
  | op (o : Op) (ts : List (Term S)) : Flat (.op o ts)
  | isVeto (t : Term S) : Flat (.isVeto t)
  | inNum (e : Term S) (F u : Nat) : Flat (.conv e F u true)
  | mopPlain (o : Op) (ts : List (Term S)) (owner : Option (Term S)) : Flat (.mop o ts .plain owner)
  | litCallee (n : S) (F u : Nat) (owner : Option (Term S)) : Flat (.measLit n F u .callee owner)
  | freshCallee (o : Op) (ts : List (Term S)) (F u : Nat) (owner : Option (Term S)) :
      Flat (.mop o ts (.fresh F u .callee) owner)
  /-- Membership in a range is a boolean. -/
  | member (o : Op) (ts : List (Term S)) (owner : Option (Term S)) : Flat (.mop o ts .member owner)

/-- A term that keeps an operand's or an element's owner: a measure operation `keep k` or a
fold over measures `keep x`. -/
def IsKept : Term S → Prop
  | .mop _ _ (.keep _) _ => True
  | .mfold _ _ _ _ (.keep _) _ => True
  | _ => False

section Static

variable (P : Program S K) (A : OAssign S)

/-- A path `πc` of definition `d` (a field of `d`, then fields of it), read from the
caller of a projection whose record is `r`. -/
inductive LiftP (r : Term S) (d : Nat) : Term S → Term S → Prop
  | field {dd : Def S K} {f : String} {πc : Term S} : P.defs[d]? = some dd →
      fieldTerm dd f d = some πc → LiftP r d πc (.project r f)
  | proj {p p' : Term S} (f : String) : LiftP r d p p' → LiftP r d (.project p f) (.project p' f)

inductive Lift (r : Term S) (d : Nat) : OTy S → OTy S → Prop
  | dot : Lift r d (.leaf .dot) (.leaf .dot)
  | self : Lift r d (.leaf (.one .self)) (.leaf (.one (.term r)))
  | term {πc πr : Term S} : LiftP P r d πc πr →
      Lift r d (.leaf (.one (.term πc))) (.leaf (.one (.term πr)))
  | several : Lift r d (.leaf .several) (.leaf .several)
  | dotSeveral : Lift r d (.leaf .dot) (.leaf .several)
  | top (t : OTy S) : Lift r d t .top
  | list {a b : OTy S} : Lift r d a b → Lift r d (.list a) (.list b)
  | inst (ds : List Nat) : Lift r d (.inst ds) (.inst ds)

/-- A path `πc` of the callee `e`, read in the caller as `π`: the parameter `x` of `e` is
the argument bound to it, and a field of a path is the field of its reading. `x` is read as
its argument only when it has no predicates (a failed predicate vetoes the parameter but
not the argument) and is not a rows parameter (which reads the request, not its argument). -/
inductive BindP (args : List (Nat × Term S)) (e : Nat) : Term S → Term S → Prop
  | param {k : Nat} {π : Term S} {dd : Def S K} {pd : ParamDecl S K} :
      lookup args k = some π → ¬ IsCallee π → P.defs[e]? = some dd → dd.params[k]? = some pd →
      pd.preds = [] → (∀ rd, pd.kind ≠ .rows rd) → BindP args e π (.param e k)
  | proj {π πc : Term S} (f : String) : BindP args e π πc →
      BindP args e (.project π f) (.project πc f)

inductive BindL (args : List (Nat × Term S)) (d : Nat) : OTy S → OTy S → Prop
  | dot : BindL args d (.leaf .dot) (.leaf .dot)
  | term {π t : Term S} : BindP P args d π t →
      BindL args d (.leaf (.one (.term π))) (.leaf (.one (.term t)))
  | several : BindL args d (.leaf .several) (.leaf .several)
  | top (t : OTy S) : BindL args d t .top
  | list {a b : OTy S} : BindL args d a b → BindL args d (.list a) (.list b)
  | inst (ds : List Nat) : BindL args d (.inst ds) (.inst ds)

/-- Field `ft` of definition `d` is a result whose body is flat (a veto, for a measure): its
value has every origin (`Og.resultFlat`). -/
def FlatField (d : Nat) (ft : Term S) : Prop :=
  ∃ j dd r, ft = .result d j ∧ P.defs[d]? = some dd ∧ dd.results[j]? = some r ∧ Flat r.body

inductive Og : Nat → List (Nat × OTy S) → Term S → OTy S → Prop
  /-- Weakening, except of a kept operand or a kept fold to `several` (`CORE.md` 6.3: a
  kept result never yields a value of several origins); a join weakens its operands. -/
  | weak {d Δ t a b} : Og d Δ t a → OWeak a b → (IsKept t → b ≠ .leaf .several) → Og d Δ t b
  | flat {d Δ t ot} : Flat t → Og d Δ t ot
  | param {d Δ i} : Og d Δ (.param d i) (A.par d i)
  | result {d Δ i} : Og d Δ (.result d i) (A.res d i)
  /-- A result whose body is flat (a veto, for a measure): its value has every origin, so a
  read of it is judged at every origin type (`CORE.md` 6.3: a veto satisfies every claim). -/
  | resultFlat {d Δ i dd r ot} : P.defs[d]? = some dd → dd.results[i]? = some r → Flat r.body →
      Og d Δ (.result d i) ot
  | rows {d Δ i} : Og d Δ (.rows d i) (A.par d i)
  | bound {d Δ b ot} : lookup Δ.reverse b = some ot → Og d Δ (.bound b) ot
  /-- An implicit parameter: its origin type, the definitions of an instance type (`impOT`). -/
  | implicit {d Δ g} : Og d Δ (.implicit g) (impOT P g)
  /-- A projection of a record without an instance origin: the lifted origin for every
  definition with the field, unless the field is a result whose value has every origin. -/
  | project {d Δ r f otr ot} : Og d Δ r otr →
      (∀ d' dd ft, P.defs[d']? = some dd → fieldTerm dd f d' = some ft →
        FlatField P d' ft ∨ Lift P r d' (memberOrig A ft) ot) →
      Og d Δ (.project r f) ot
  /-- A projection of a record of instance origin `ds`: the lifted origin for every
  definition in `ds`, unless the field is a result whose value has every origin. -/
  | projectT {d Δ r f ds ot} : Og d Δ r (.inst ds) →
      (∀ d' ∈ ds, ∀ dd ft, P.defs[d']? = some dd → fieldTerm dd f d' = some ft →
        FlatField P d' ft ∨ Lift P r d' (memberOrig A ft) ot) →
      Og d Δ (.project r f) ot
  /-- `oa` names the origins of the arguments; a flat argument (a veto, for a measure)
  binds every parameter; a provided binding has its implicit's origin type. -/
  | apply {d Δ e name args provides ot} (oa : Nat → Term S → OTy S) :
      (∀ ds, ot = .inst ds → e ∈ ds) →
      (∀ j t, (j, t) ∈ args → IsCallee t → A.par e j = .leaf (.one .self)) →
      (∀ j t, (j, t) ∈ args → ¬ IsCallee t → Og d Δ t (oa j t)) →
      (∀ j t, (j, t) ∈ args → ¬ IsCallee t → Flat t ∨ BindL P args e (oa j t) (A.par e j)) →
      (op : Nat × Term S → OTy S) → (∀ p ∈ provides, Og d Δ p.2 (op p)) →
      (∀ p ∈ provides, OWeak (op p) (impOT P p.1)) →
      Og d Δ (.apply e name args provides) ot
  /-- A join (`select`, `choose`, a list literal, `append`, a range): each operand at an
  origin type `oc` that weakens to the join's. -/
  | select {d Δ key cands ot} (oc : Term S → OTy S) : (∀ c ∈ cands, Og d Δ c.2 (oc c.2)) →
      (∀ c ∈ cands, OWeak (oc c.2) ot) → Og d Δ (.select key cands) ot
  | and {d Δ ts ot} : (∀ t ∈ ts, Og d Δ t ot) → Og d Δ (.and ts) ot
  | or {d Δ ts ot} : (∀ t ∈ ts, Og d Δ t ot) → Og d Δ (.or ts) ot
  | choose {d Δ dflt bs ot} (oc : Term S → OTy S) : Og d Δ dflt (oc dflt) → OWeak (oc dflt) ot →
      (∀ p ∈ bs, Og d Δ p.2 (oc p.2)) → (∀ p ∈ bs, OWeak (oc p.2) ot) →
      Og d Δ (.choose dflt bs) ot
  | listLit {d Δ ts ot} (oc : Term S → OTy S) : (∀ t ∈ ts, Og d Δ t (oc t)) →
      (∀ t ∈ ts, OWeak (oc t) ot) → Og d Δ (.listLit ts) (.list ot)
  | emptyList {d Δ ot} : Og d Δ .emptyList ot
  | map {d Δ l b body lt ote ot} : Og d Δ l lt → ElemOf lt ote → ote.Local →
      Og d (Δ ++ [(b, ote)]) body ot → ot.Local → Og d Δ (.map l b body) (.list ot)
  | fold {d Δ k l b body zero lt ote ot} : Og d Δ l lt → ElemOf lt ote → ote.Local →
      Og d (Δ ++ [(b, ote)]) body ot → ot.Local → Og d Δ (.fold k l b body zero) ot
  | filter {d Δ l b body ot} : Og d Δ l ot → Og d Δ (.filter l b body) ot
  | sort {d Δ l b body desc ot} : Og d Δ l ot → Og d Δ (.sort l b body desc) ot
  | top {d Δ l c ot} : Og d Δ l ot → Og d Δ (.top l c) ot
  | find {d Δ l b body lt ote} : Og d Δ l lt → ElemOf lt ote → Og d Δ (.find l b body) ote
  | first {d Δ l lt ote} : Og d Δ l lt → ElemOf lt ote → Og d Δ (.first l) ote
  | last {d Δ l lt ote} : Og d Δ l lt → ElemOf lt ote → Og d Δ (.last l) ote
  | append {d Δ l r a b ot} : Og d Δ l a → Og d Δ r b → OWeak a ot → OWeak b ot →
      Og d Δ (.append l r) ot
  | litStatic {d Δ n F u o} : Og d Δ (.measLit n F u .static o) (.leaf .dot)
  | litSelf {d Δ n F u o} : Og d Δ (.measLit n F u .self o) (.leaf (.one .self))
  | litTerm {d Δ n F u t} : Og d Δ (.measLit n F u .term (some t)) (.leaf (.one (.term t)))
  | conv {d Δ e F u o} : Og d Δ e (.leaf o) → Og d Δ (.conv e F u false) (.leaf o)
  /-- A measure operation that keeps operand `k`'s owner: its origin, which is not `several`
  (values of several origins are combined by a `loose` result, `CORE.md` 6.3). -/
  | keep {d Δ op ts k owner tk o} : ts[k]? = some tk → Og d Δ tk (.leaf o) → o ≠ .several →
      Og d Δ (.mop op ts (.keep k) owner) (.leaf o)
  | loose {d Δ op ts u owner} : Og d Δ (.mop op ts (.loose u) owner) (.leaf .several)
  | freshStatic {d Δ op ts F u owner} :
      Og d Δ (.mop op ts (.fresh F u .static) owner) (.leaf .dot)
  | freshSelf {d Δ op ts F u owner} :
      Og d Δ (.mop op ts (.fresh F u .self) owner) (.leaf (.one .self))
  | freshTerm {d Δ op ts F u t} :
      Og d Δ (.mop op ts (.fresh F u .term) (some t)) (.leaf (.one (.term t)))
  /-- A range of two measures: the join of its ends' origins (equal origins, or `several`
  from `·` and `several`). -/
  | range {d Δ a b oa ob o} : Og d Δ a (.leaf oa) → Og d Δ b (.leaf ob) →
      OWeak (.leaf oa) (.leaf o) → OWeak (.leaf ob) (.leaf o) →
      Og d Δ (.mop .rangeOf [a, b] .range none) (.leaf o)
  /-- The lower or upper end of a range: the range's origin. A span is a conversion of the
  difference of the ends (`keep`), so it has the range's origin too. -/
  | rangeEnd {d Δ op r up o} : Og d Δ r (.leaf o) →
      Og d Δ (.mop op [r] (.bound up) none) (.leaf o)
  /-- A `sum`, `avg`, `min` or `max` that keeps an element's owner: the body's origin, which
  must be local (it reads neither the binder nor anything outside the instance) and is not
  `several` (values of several origins are summed or picked by a loose fold, `CORE.md` 6.3);
  an empty sum is its zero literal. -/
  | mfoldKeep {d Δ k l b body x zero lt ote o} : Og d Δ l lt → ElemOf lt ote → ote.Local →
      Og d (Δ ++ [(b, ote)]) body (.leaf o) → o.Local → o ≠ .several →
      (∀ z, zero = some z → Og d Δ z (.leaf o)) →
      Og d Δ (.mfold k l b body (.keep x) zero) (.leaf o)
  /-- A `sum`, `avg`, `min` or `max` over values of origin `several`: no owner, in a
  literal unit (`CORE.md` 7.10). -/
  | mfoldLoose {d Δ k l b body u zero} : (∀ z, zero = some z → Og d Δ z (.leaf .several)) →
      Og d Δ (.mfold k l b body (.loose u) zero) (.leaf .several)

end Static

/-- A kept operand or a kept fold is never judged at `several` (`CORE.md` 6.3: a kept
result never yields a value of several origins): its rules exclude `several`, and so does
weakening (`Og.weak`); a join weakens its operands, not the kept term. -/
theorem kept_not_several {P : Program S K} {A : OAssign S} {d : Nat} {Δ : List (Nat × OTy S)}
    {t : Term S} (hk : IsKept t) : ¬ Og P A d Δ t (.leaf .several) := by
  intro h
  revert hk
  generalize ho : (OTy.leaf Orig.several : OTy S) = ot at h
  induction h
  case weak _ _ hne _ =>
    intro hk
    exact hne hk ho.symm
  case flat hf =>
    intro hk
    cases hf <;> simp [IsKept] at hk
  case keep _ _ hne _ =>
    intro _
    cases ho
    exact hne rfl
  case mfoldKeep _ _ _ _ _ hne _ _ _ _ =>
    intro _
    cases ho
    exact hne rfl
  all_goals
    intro hk
    first
      | (simp [IsKept] at hk; done)
      | (cases ho; done)

/-- Whether a type has no measures, under its list constructors. -/
def NoMeasure : Ty K → Prop
  | .measure _ _ => False
  | .mrange _ _ => False
  | .list t => NoMeasure t
  | _ => True

/-- A declared origin of a member of type `ty` makes a claim on every measure of the type:
a measure or a range of measures has an origin (`·`, `one(π)` or `several`, never no
claim), and a list has its elements' origin type, or no claim when it holds no measures. -/
def Measured : Ty K → OTy S → Prop
  | .measure _ _, ot => ∃ o, ot = .leaf o
  | .mrange _ _, ot => ∃ o, ot = .leaf o
  | .list t, .list ot => Measured t ot
  | .list t, .top => NoMeasure t
  | .list t, _ => NoMeasure t
  | _, _ => True

/-- The program-level conditions of origin soundness: every result body has its declared
origin, every default its parameter's, a request value of a measure parameter is sized as
its declared origin says, providers and globals are judged at their implicit's origin type,
the rows of a rows parameter fit its declared origin, declared origins are local (they read
only the instance, so they mean the same in every frame of it), and they claim an origin
for every measure of the member's type (`Measured`: a measure result or parameter is never
without a claim, so a result of origin `several` has no owner). -/
structure OrigOK (P : Program S K) (C : Ctx S) (A : OAssign S) : Prop where
  res_local : ∀ d i, (A.res d i).Local
  par_local : ∀ d i, (A.par d i).Local
  res_measured : ∀ d (dd : Def S K) i r, P.defs[d]? = some dd → dd.results[i]? = some r →
    Measured r.ty (A.res d i)
  par_measured : ∀ d (dd : Def S K) i pd, P.defs[d]? = some dd → dd.params[i]? = some pd →
    Measured pd.ty (A.par d i)
  results : ∀ d (dd : Def S K) i r, P.defs[d]? = some dd → dd.results[i]? = some r →
    Og P A d [] r.body (A.res d i)
  defaults : ∀ d (dd : Def S K) i pd t, P.defs[d]? = some dd → dd.params[i]? = some pd →
    pd.default = some t → Og P A d [] t (A.par d i)
  request : ∀ d (dd : Def S K) i pd F s fam, P.defs[d]? = some dd → dd.params[i]? = some pd →
    (pd.ty = .measure F s ∨ pd.ty = .mrange F s) → P.families[F]? = some fam →
    OWeak (.leaf (reqOrig pd fam)) (A.par d i)
  rows : ∀ d (dd : Def S K) i (pd : ParamDecl S K) rd, P.defs[d]? = some dd →
    dd.params[i]? = some pd → pd.kind = .rows rd → RowsOT rd (A.par d i)
  providers : ∀ d (dd : Def S K) g t, P.defs[d]? = some dd → (g, t) ∈ dd.providers →
    ∃ ot, Og P A d [] t ot ∧ OWeak ot (impOT P g)
  globals : ∀ (g : Nat) t (ty : Ty K), P.implicits[g]? = some (RootBinding.global t, ty) →
    ∃ ot, Og P A C.root [] t ot ∧ OWeak ot (impOT P g)

/-! ## Claims -/

inductive Claim (S : Type) where
  | leaf (p : Option (Inst S) → Prop)
  | list (c : Claim S)
  | inst (ds : List Nat)

def Claim.Imp : Claim S → Claim S → Prop
  | .leaf p, .leaf q => ∀ w, p w → q w
  | .leaf _, .list _ => False
  | .leaf _, .inst _ => False
  | .list _, .leaf q => ∀ w, q w
  | .list a, .list b => Claim.Imp a b
  | .list _, .inst _ => False
  | .inst _, .leaf q => ∀ w, q w
  | .inst _, .list _ => False
  | .inst ds, .inst ds' => ∀ x ∈ ds, x ∈ ds'

def topC : Claim S := .leaf (fun _ => True)

/-- The claim of an implicit's origin type, which reads no frame: an instance of one of the
definitions, or no owner, under list constructors. -/
def iclaim : OTy S → Claim S
  | .leaf .dot => .leaf (fun w => w = none)
  | .leaf .several => .leaf (fun w => w = none)
  | .leaf (.one _) => topC
  | .list t => .list (iclaim t)
  | .inst ds => .inst ds
  | .top => topC

theorem Claim.imp_refl : ∀ c : Claim S, c.Imp c
  | .leaf _ => fun _ h => h
  | .list c => Claim.imp_refl c
  | .inst _ => fun _ h => h

theorem Claim.imp_top : ∀ c : Claim S, c.Imp topC
  | .leaf _ => fun _ _ => trivial
  | .list _ => fun _ => trivial
  | .inst _ => fun _ => trivial

theorem Claim.imp_trans (a b c : Claim S) (h₁ : a.Imp b) (h₂ : b.Imp c) : a.Imp c := by
  induction a generalizing b c with
  | leaf p =>
    cases b with
    | leaf q =>
      cases c with
      | leaf r => exact fun w h => h₂ w (h₁ w h)
      | list _ => exact h₂.elim
      | inst _ => exact h₂.elim
    | list _ => exact h₁.elim
    | inst _ => exact h₁.elim
  | list a ih =>
    cases b with
    | leaf q =>
      cases c with
      | leaf r => exact fun w => h₂ w (h₁ w)
      | list _ => exact h₂.elim
      | inst _ => exact h₂.elim
    | list b =>
      cases c with
      | leaf r => exact h₂
      | list c => exact ih b c h₁ h₂
      | inst _ => exact h₂.elim
    | inst _ => exact h₁.elim
  | inst ds =>
    cases b with
    | leaf q =>
      cases c with
      | leaf r => exact fun w => h₂ w (h₁ w)
      | list _ => exact h₂.elim
      | inst _ => exact h₂.elim
    | list _ => exact h₁.elim
    | inst ds' =>
      cases c with
      | leaf r => exact h₂
      | list _ => exact h₂.elim
      | inst _ => exact fun x hx => h₂ x (h₁ x hx)

/-! ## Fixed values of origin terms -/

section Fix

variable (P : Program S K) (pr : Prim S K) (C : Ctx S) (σ : Request S)

/-- `t` evaluates to instance `i` in frame `fr` at every large enough fuel. -/
def Fix (fr : Frame S) (t : Term S) (i : Inst S) : Prop :=
  ∃ m₀, ∀ m, m₀ ≤ m → (eval P pr C σ m fr t).outcome = .val (.inst i)

/-- `Fix`, with the record of a projection fixed too, recursively: a term that is not a
projection is fixed, and a projection `r.f` is fixed at `i` when `r` is fixed at `i₀`
(as a path) and the field `f` of `i₀` is fixed at `i` in `i₀`'s frame. -/
inductive PathFix : Frame S → Term S → Inst S → Prop
  | fix {fr : Frame S} {t : Term S} {i : Inst S} : (∀ r f, t ≠ .project r f) →
      Fix P pr C σ fr t i → PathFix fr t i
  | proj {fr : Frame S} {r : Term S} {f : String} {i₀ : Inst S} {dd : Def S K} {ft : Term S}
      {i : Inst S} : PathFix fr r i₀ → P.defs[i₀.def_]? = some dd →
      fieldTerm dd f i₀.def_ = some ft → Fix P pr C σ (instFrame i₀ dd) ft i →
      PathFix fr (.project r f) i

/-- The claim of origin `o` on an owner `w`, in frame `fr`. -/
def OwnOK (fr : Frame S) : Orig S → Option (Inst S) → Prop
  | .dot, w => w = none
  | .one .self, w => w = some fr.inst
  | .one (.term t), w => ∃ i, w = some i ∧ PathFix P pr C σ fr t i
  | .several, w => w = none

def oclaim (fr : Frame S) : OTy S → Claim S
  | .leaf o => .leaf (OwnOK P pr C σ fr o)
  | .list t => .list (oclaim fr t)
  | .inst ds => .inst ds
  | .top => topC

end Fix

section FixLemmas

variable {P : Program S K} {pr : Prim S K} {C : Ctx S} {σ : Request S}

theorem Fix.unique {fr : Frame S} {t : Term S} {i i' : Inst S} (h : Fix P pr C σ fr t i)
    (h' : Fix P pr C σ fr t i') : i = i' := by
  obtain ⟨m₁, h₁⟩ := h
  obtain ⟨m₂, h₂⟩ := h'
  have := (h₁ (max m₁ m₂) (by omega)).symm.trans (h₂ (max m₁ m₂) (by omega))
  injection this with this
  injection this

theorem Fix.project {fr : Frame S} {r : Term S} {f : String} {i₀ : Inst S} {dd : Def S K}
    {ft : Term S} {i : Inst S} (hr : Fix P pr C σ fr r i₀) (hdd : P.defs[i₀.def_]? = some dd)
    (hft : fieldTerm dd f i₀.def_ = some ft) (hf : Fix P pr C σ (instFrame i₀ dd) ft i) :
    Fix P pr C σ fr (.project r f) i := by
  obtain ⟨m₁, h₁⟩ := hr
  obtain ⟨m₂, h₂⟩ := hf
  refine ⟨max m₁ m₂ + 1, fun m hm => ?_⟩
  obtain ⟨m', rfl⟩ : ∃ m', m = m' + 1 := ⟨m - 1, by omega⟩
  simp only [eval, step]
  show (restOf (eval P pr C σ m' fr r) _).outcome = _
  unfold restOf
  rw [h₁ m' (by omega)]
  simp only [hdd, hft]
  exact h₂ m' (by omega)

theorem PathFix.toFix {fr : Frame S} {t : Term S} {i : Inst S} (h : PathFix P pr C σ fr t i) :
    Fix P pr C σ fr t i := by
  induction h with
  | fix _ hf => exact hf
  | proj _ hdd hft hf ih => exact Fix.project ih hdd hft hf

theorem PathFix.unique {fr : Frame S} {t : Term S} {i i' : Inst S} (h : PathFix P pr C σ fr t i)
    (h' : PathFix P pr C σ fr t i') : i = i' :=
  Fix.unique h.toFix h'.toFix

theorem member_inst {fr fr' : Frame S} (h : fr.inst = fr'.inst) (d : Nat)
    (k : Def S K → Frame S → Analysis S) : member P fr d k = member P fr' d k := by
  unfold member
  rw [h]

/-- A path reads only the frame's instance. -/
theorem eval_path {t : Term S} (ht : Path t) :
    ∀ (m : Nat) {fr fr' : Frame S}, fr.inst = fr'.inst →
      eval P pr C σ m fr t = eval P pr C σ m fr' t := by
  induction ht with
  | param d i =>
    intro m fr fr' h
    cases m with
    | zero => rfl
    | succ m =>
      simp only [eval, step]
      exact member_inst h _ _
  | result d i =>
    intro m fr fr' h
    cases m with
    | zero => rfl
    | succ m =>
      simp only [eval, step]
      exact member_inst h _ _
  | project f _ ih =>
    intro m fr fr' h
    cases m with
    | zero => rfl
    | succ m =>
      simp only [eval, step]
      rw [ih m h]

theorem PathFix.path {fr : Frame S} {t : Term S} {i : Inst S} (h : PathFix P pr C σ fr t i)
    (ht : Path t) {fr' : Frame S} (hi : fr.inst = fr'.inst) : PathFix P pr C σ fr' t i := by
  induction h generalizing fr' with
  | fix hnp hf =>
    obtain ⟨m₀, hm⟩ := hf
    exact PathFix.fix hnp ⟨m₀, fun m h => by rw [← eval_path ht m hi]; exact hm m h⟩
  | proj _ hdd hft hf ih =>
    cases ht with
    | project f hp => exact PathFix.proj (ih hp hi) hdd hft hf

/-- A plain parameter reads its argument: fixed when the argument is. -/
theorem Fix.arg {fr fr' : Frame S} {e k : Nat} {dd : Def S K} {pd : ParamDecl S K} {t' : Term S}
    {i : Inst S} (hd : fr.inst.def_ = e) (hdd : P.defs[e]? = some dd)
    (hpd : dd.params[k]? = some pd) (hpr : pd.preds = []) (hk : ∀ rd, pd.kind ≠ .rows rd)
    (hl : lookup fr.inst.args k = some (.eval fr' t')) (hnc : ¬ IsCallee t')
    (h : Fix P pr C σ fr' t' i) : Fix P pr C σ fr (.param e k) i := by
  obtain ⟨m₁, h₁⟩ := h
  refine ⟨m₁ + 1, fun m hm => ?_⟩
  obtain ⟨m', rfl⟩ : ∃ m', m = m' + 1 := ⟨m - 1, by omega⟩
  simp only [eval, step]
  unfold member
  rw [ite_eq_left hd.symm, hdd]
  simp only [hpd]
  have hl' : lookup (instFrame fr.inst dd).inst.args k = some (.eval fr' t') := hl
  have hargA : ∀ ev : Frame S → Term S → Analysis S,
      argA P pr C ev (instFrame fr.inst dd) (.eval fr' t') = ev fr' t' := by
    intro ev
    unfold argA
    split
    · rename_i f n' F u o heq
      cases heq
      exact (hnc (IsCallee.lit _ _ _ _)).elim
    · rename_i f n₁ F₁ u₁ o₁ n₂ F₂ u₂ o₂ heq
      cases heq
      exact (hnc (IsCallee.range _ _ _ _ _ _ _ _)).elim
    · rfl
  cases hkind : pd.kind with
  | rows rd => exact (hk rd hkind).elim
  | scalar =>
    simp only [paramA, hkind, hl', refineA, hpr, List.isEmpty_nil, ↓reduceIte, addDflt]
    rw [hargA]
    exact h₁ m' (by omega)
  | list =>
    simp only [paramA, hkind, hl', refineA, hpr, List.isEmpty_nil, ↓reduceIte, addDflt]
    rw [hargA]
    exact h₁ m' (by omega)

end FixLemmas

/-! ## The invariant -/

section Inv

variable (P : Program S K) (pr : Prim S K) (C : Ctx S) (σ : Request S) (A : OAssign S)

mutual
  inductive ValO : Claim S → Value S → Prop
    | bool {c : Claim S} (b : Bool) : ValO c (.bool b)
    | scalar {c : Claim S} (s : S) : ValO c (.scalar s)
    | inst {c : Claim S} {i : Inst S} : InstO i → (∀ ds, c = .inst ds → i.def_ ∈ ds) →
        ValO c (.inst i)
    | meas {p : Option (Inst S) → Prop} {q : S} {F u : Nat} {w : Option (Inst S)} :
        p w → ValO (.leaf p) (.meas q F u w)
    /-- A range of two measures of a claim: both ends' owners satisfy it. -/
    | mrange {p : Option (Inst S) → Prop} {qlo qhi : S} {Flo ulo Fhi uhi : Nat}
        {wlo whi : Option (Inst S)} : p wlo → p whi →
        ValO (.leaf p) (.mrange (.meas qlo Flo ulo wlo) (.meas qhi Fhi uhi whi))
    | list {c : Claim S} {es : List (Lazy S)} : (∀ e ∈ es, LazyO c e) → ValO (.list c) (.list es)
    | listLeaf {p : Option (Inst S) → Prop} {es : List (Lazy S)} : (∀ e ∈ es, LazyO topC e) →
        ValO (.leaf p) (.list es)
    | listInst {ds : List Nat} {es : List (Lazy S)} : (∀ e ∈ es, LazyO topC e) →
        ValO (.inst ds) (.list es)

  inductive LazyO : Claim S → Lazy S → Prop
    | ready {c c' : Claim S} {v : Value S} : ValO c v → c.Imp c' → LazyO c' (.ready (.val v))
    | veto {c : Claim S} (r : Reason) : LazyO c (.ready (.veto r))
    | eval {c : Claim S} {fr : Frame S} {Δ : List (Nat × OTy S)} {t : Term S} {ot : OTy S} :
        FrameO fr Δ → Og P A fr.inst.def_ Δ t ot → (oclaim P pr C σ fr ot).Imp c →
        LazyO c (.eval fr t)
    | global {c : Claim S} {t : Term S} {ot : OTy S} : Og P A C.root [] t ot →
        (oclaim P pr C σ (rootProvider P pr C) ot).Imp c → LazyO c (.global t)

  inductive InstO : Inst S → Prop
    | mk {d : Nat} {path : Key} {args outer : List (Nat × Lazy S)} :
        (∀ dd j e, P.defs[d]? = some dd → (j, e) ∈ args → ¬ IsCalleeArg e →
          LazyO (oclaim P pr C σ (instFrame (.mk d path args outer) dd) (A.par d j)) e) →
        (∀ j e, (j, e) ∈ args → IsCalleeArg e → A.par d j = .leaf (.one .self)) →
        (∀ p ∈ outer, LazyO (iclaim (impOT P p.1)) p.2) →
        InstO (.mk d path args outer)

  inductive FrameO : Frame S → List (Nat × OTy S) → Prop
    | mk {i : Inst S} {env bs : List (Nat × Lazy S)} {path : Key} {Δ : List (Nat × OTy S)} :
        InstO i → (∀ p ∈ env, LazyO (iclaim (impOT P p.1)) p.2) →
        (∀ b ot, lookup Δ.reverse b = some ot → ot.Local) →
        (∀ b ot e, lookup Δ.reverse b = some ot → lookup bs.reverse b = some e →
          LazyO (oclaim P pr C σ (.mk i env bs path) ot) e) →
        FrameO (.mk i env bs path) Δ
end

end Inv

/-! ## Transport of claims -/

section Transport

variable {P : Program S K} {pr : Prim S K} {C : Ctx S} {σ : Request S} {A : OAssign S}

theorem LazyO.imp {c c' : Claim S} {e : Lazy S} (h : LazyO P pr C σ A c e) (hi : c.Imp c') :
    LazyO P pr C σ A c' e := by
  cases h with
  | ready hv h₁ => exact LazyO.ready hv (Claim.imp_trans _ _ _ h₁ hi)
  | veto r => exact LazyO.veto r
  | eval hf ht h₁ => exact LazyO.eval hf ht (Claim.imp_trans _ _ _ h₁ hi)
  | global ht h₁ => exact LazyO.global ht (Claim.imp_trans _ _ _ h₁ hi)

theorem ValO.imp {c c' : Claim S} {v : Value S} (h : ValO P pr C σ A c v) (hi : c.Imp c') :
    ValO P pr C σ A c' v := by
  cases h with
  | bool b => exact ValO.bool b
  | scalar s => exact ValO.scalar s
  | inst h' hds =>
    refine ValO.inst h' ?_
    intro ds' hc'
    subst hc'
    cases c with
    | inst ds => exact hi _ (hds ds rfl)
    | leaf _ => exact hi.elim
    | list _ => exact hi.elim
  | meas hp =>
    cases c' with
    | leaf q => exact ValO.meas (hi _ hp)
    | list _ => exact hi.elim
    | inst _ => exact hi.elim
  | mrange hlo hhi =>
    cases c' with
    | leaf q => exact ValO.mrange (hi _ hlo) (hi _ hhi)
    | list _ => exact hi.elim
    | inst _ => exact hi.elim
  | list hes =>
    cases c' with
    | leaf q => exact ValO.listLeaf (fun e he => (hes e he).imp (Claim.imp_top _))
    | list c₁ => exact ValO.list (fun e he => (hes e he).imp hi)
    | inst _ => exact hi.elim
  | listLeaf hes =>
    cases c' with
    | leaf q => exact ValO.listLeaf hes
    | list _ => exact hi.elim
    | inst _ => exact hi.elim
  | listInst hes =>
    cases c' with
    | leaf q => exact ValO.listLeaf hes
    | list _ => exact hi.elim
    | inst _ => exact ValO.listInst hes

/-- A list whose elements satisfy every claim satisfies every claim. -/
theorem ValO.any_list {es : List (Lazy S)} (h : ∀ e ∈ es, ∀ c, LazyO P pr C σ A c e) :
    ∀ c, ValO P pr C σ A c (.list es)
  | .leaf _ => ValO.listLeaf (fun e he => h e he _)
  | .list _ => ValO.list (fun e he => h e he _)
  | .inst _ => ValO.listInst (fun e he => h e he _)

theorem ValO.sub {c : Claim S} {es es' : List (Lazy S)} (h : ValO P pr C σ A c (.list es))
    (hs : ∀ e ∈ es', e ∈ es) : ValO P pr C σ A c (.list es') := by
  cases h with
  | list hes => exact ValO.list (fun e he => hes e (hs e he))
  | listLeaf hes => exact ValO.listLeaf (fun e he => hes e (hs e he))
  | listInst hes => exact ValO.listInst (fun e he => hes e (hs e he))

theorem ValO.append {c : Claim S} {a b : List (Lazy S)} (ha : ValO P pr C σ A c (.list a))
    (hb : ValO P pr C σ A c (.list b)) : ValO P pr C σ A c (.list (a ++ b)) := by
  have mem : ∀ {Pr : Lazy S → Prop}, (∀ e ∈ a, Pr e) → (∀ e ∈ b, Pr e) → ∀ e ∈ a ++ b, Pr e :=
    fun ha' hb' e he => (List.mem_append.1 he).elim (ha' e) (hb' e)
  cases ha with
  | list ha' =>
    cases hb with
    | list hb' => exact ValO.list (mem ha' hb')
  | listLeaf ha' =>
    cases hb with
    | listLeaf hb' => exact ValO.listLeaf (mem ha' hb')
  | listInst ha' =>
    cases hb with
    | listInst hb' => exact ValO.listInst (mem ha' hb')

theorem ValO.flat {c : Claim S} {v : Value S} (h : (∃ b, v = .bool b) ∨ (∃ s, v = .scalar s)) :
    ValO P pr C σ A c v := by
  rcases h with ⟨b, rfl⟩ | ⟨s, rfl⟩
  · exact ValO.bool b
  · exact ValO.scalar s

theorem ValO.inst_of {c : Claim S} {i : Inst S} (h : ValO P pr C σ A c (.inst i)) :
    InstO P pr C σ A i := by
  cases h with
  | inst h' _ => exact h'

theorem ValO.inst_def {ds : List Nat} {i : Inst S} (h : ValO P pr C σ A (.inst ds) (.inst i)) :
    i.def_ ∈ ds := by
  cases h with
  | inst _ hds => exact hds ds rfl

theorem ValO.meas_inv {p : Option (Inst S) → Prop} {q : S} {F u : Nat} {w : Option (Inst S)}
    (h : ValO P pr C σ A (.leaf p) (.meas q F u w)) : p w := by
  cases h with
  | meas hp => exact hp

theorem oclaim_inst {fr : Frame S} {ot : OTy S} {ds : List Nat}
    (h : oclaim P pr C σ fr ot = .inst ds) : ot = .inst ds := by
  cases ot with
  | leaf _ => simp [oclaim] at h
  | list _ => simp [oclaim] at h
  | inst _ => simp only [oclaim, Claim.inst.injEq] at h; rw [h]
  | top => simp [oclaim, topC] at h

/-- The elements of a list value, under the claim of the list's element origin. -/
theorem ValO.elems {lt ote : OTy S} {fr : Frame S} {es : List (Lazy S)}
    (h : ValO P pr C σ A (oclaim P pr C σ fr lt) (.list es)) (he : ElemOf lt ote) :
    ∀ e ∈ es, LazyO P pr C σ A (oclaim P pr C σ fr ote) e := by
  cases lt with
  | leaf o =>
    simp only [ElemOf] at he
    subst he
    simp only [oclaim] at h
    cases h with
    | listLeaf hes => exact hes
  | list t =>
    simp only [ElemOf] at he
    subst he
    simp only [oclaim] at h
    cases h with
    | list hes => exact hes
  | inst ds =>
    simp only [ElemOf] at he
    subst he
    simp only [oclaim] at h
    cases h with
    | listInst hes => exact hes
  | top =>
    simp only [ElemOf] at he
    subst he
    simp only [oclaim, topC] at h
    cases h with
    | listLeaf hes => exact hes

theorem imp_topO (fr fr' : Frame S) (a : OTy S) :
    (oclaim P pr C σ fr a).Imp (oclaim P pr C σ fr' .top) :=
  Claim.imp_top _

/-- A claim implies the frame-free claim of its origin type. -/
theorem oclaim_iclaim (fr : Frame S) : ∀ a : OTy S, (oclaim P pr C σ fr a).Imp (iclaim a)
  | .leaf .dot => fun _ h => h
  | .leaf .several => fun _ h => h
  | .leaf (.one _) => fun _ _ => trivial
  | .list t => oclaim_iclaim fr t
  | .inst _ => fun _ h => h
  | .top => fun _ _ => trivial

theorem iclaim_listOT (fr : Frame S) {a : OTy S} (h : (iclaim a).Imp (oclaim P pr C σ fr a)) :
    (iclaim (listOT a)).Imp (oclaim P pr C σ fr (listOT a)) := by
  cases a with
  | leaf o => exact h
  | list u => exact h
  | inst ds => exact h
  | top => exact h

theorem iclaim_family (fr : Frame S) (fam : Family S) :
    (iclaim (if fam.static then (.leaf .dot : OTy S) else .leaf .several)).Imp
      (oclaim P pr C σ fr (if fam.static then .leaf .dot else .leaf .several)) := by
  split
  · exact fun _ h => h
  · exact fun _ h => h

theorem iclaim_implOT (fr : Frame S) : ∀ ty : Ty K,
    (iclaim (implOT P ty : OTy S)).Imp (oclaim P pr C σ fr (implOT P ty))
  | .list t => iclaim_listOT fr (iclaim_implOT fr t)
  | .inst _ => fun _ h => h
  | .bool => fun _ _ => trivial
  | .scalar _ => fun _ _ => trivial
  | .measure F _ => by
    simp only [implOT]
    split
    · exact iclaim_family fr _
    · exact fun _ _ => trivial
  | .mrange F _ => by
    simp only [implOT]
    split
    · exact iclaim_family fr _
    · exact fun _ _ => trivial

/-- The frame-free claim of an implicit's origin type implies its claim in every frame. -/
theorem iclaim_impOT (g : Nat) (fr : Frame S) :
    (iclaim (impOT P g)).Imp (oclaim P pr C σ fr (impOT P g)) := by
  unfold impOT
  split
  · exact iclaim_implOT fr _
  · exact fun _ _ => trivial

theorem OWeak.imp {a b : OTy S} (h : OWeak a b) (fr : Frame S) :
    (oclaim P pr C σ fr a).Imp (oclaim P pr C σ fr b) := by
  induction h with
  | refl t => exact Claim.imp_refl _
  | top t => exact imp_topO fr fr t
  | dotSeveral => exact fun _ h => h
  | list _ ih => exact ih

/-- A local origin means the same in every frame of one instance. -/
theorem local_imp {ot : OTy S} (hl : ot.Local) {fr fr' : Frame S} (hi : fr.inst = fr'.inst) :
    (oclaim P pr C σ fr ot).Imp (oclaim P pr C σ fr' ot) := by
  induction ot with
  | leaf o =>
    cases o with
    | dot => exact fun w h => h
    | one π =>
      cases π with
      | self =>
        intro w h
        simp only [OwnOK] at h ⊢
        rw [h, hi]
      | term t =>
        rintro w ⟨i, rfl, hd⟩
        exact ⟨i, rfl, hd.path hl hi⟩
    | several => exact fun _ h => h
  | list t ih => exact ih hl
  | inst ds => exact Claim.imp_refl _
  | top => exact Claim.imp_refl _

end Transport

section Outcomes

variable {P : Program S K} {pr : Prim S K} {C : Ctx S} {σ : Request S}

/-- A value or scalar or boolean: what a primitive returns under `PrimFlat`. -/
def IsFlat (v : Value S) : Prop := (∃ b, v = .bool b) ∨ (∃ s, v = .scalar s)

theorem bugA_val {v : Value S} (h : (bugA : Analysis S).outcome = .val v) : False := by
  simp [bugA, mk] at h

theorem dep_val {sel : Analysis S} {g : Value S → Analysis S} {v : Value S}
    (h : (dependent sel (restOf sel g)).outcome = .val v) :
    ∃ v₀, sel.outcome = .val v₀ ∧ (g v₀).outcome = .val v := by
  change (restOf sel g).outcome = .val v at h
  unfold restOf at h
  split at h
  · rename_i v₀ hv₀
    exact ⟨v₀, hv₀, h⟩
  · rename_i r hr
    rw [hr] at h
    cases h

theorem strict_val {as : List (Analysis S)} {f : List (Value S) → Outcome S} {v : Value S}
    (h : (strict as f).outcome = .val v) :
    ∃ vs, as.map Analysis.outcome = vs.map Outcome.val ∧ f vs = .val v := by
  change combine (as.map Analysis.outcome) f = .val v at h
  unfold combine at h
  split at h
  · cases h
  · split at h
    · rename_i vs hvs
      exact ⟨vs, allVals_eq hvs, h⟩
    · cases h

/-- A value read from a strict operand list is the value of one operand. -/
theorem mem_vals {α : Type} {xs : List α} {F : α → Outcome S} {vs : List (Value S)}
    (h : xs.map F = vs.map Outcome.val) {v : Value S} (hv : v ∈ vs) : ∃ x ∈ xs, F x = .val v := by
  have : Outcome.val v ∈ xs.map F := by rw [h]; exact List.mem_map_of_mem hv
  exact List.mem_map.1 this

theorem sizedA_val {ev : Frame S → Term S → Analysis S} {n : S} {F u : Nat}
    {w : Option (Inst S)} {v : Value S} (h : (sizedA P pr ev n F u w).outcome = .val v) :
    ∃ q, v = .meas q F u w := by
  obtain ⟨vs, _, hf⟩ := strict_val h
  unfold sizeOutcome at hf
  repeat' split at hf
  all_goals first
    | exact ⟨_, (Outcome.val.inj hf).symm⟩
    | cases hf

theorem ownerA_val {ev : Frame S → Term S → Analysis S} {fr : Frame S} {own : OwnKind}
    {owner : Option (Term S)} {k : Option (Inst S) → Analysis S} {v : Value S}
    (h : (ownerA ev fr own owner k).outcome = .val v) :
    ∃ w, (k w).outcome = .val v ∧ (own = .static → w = none) ∧ (own = .self → w = some fr.inst) ∧
      (∀ t, own = .term → owner = some t → ∃ i, w = some i ∧ (ev fr t).outcome = .val (.inst i)) := by
  cases own with
  | static => exact ⟨none, h, fun _ => rfl, fun h => (by cases h), fun _ h => (by cases h)⟩
  | self => exact ⟨some fr.inst, h, fun h => (by cases h), fun _ => rfl, fun _ h => (by cases h)⟩
  | term =>
    cases owner with
    | none => exact (bugA_val h).elim
    | some t =>
      simp only [ownerA] at h
      obtain ⟨v₀, hv₀, hk⟩ := dep_val h
      cases v₀ with
      | inst i =>
        exact ⟨some i, hk, fun h => (by cases h), fun h => (by cases h),
          fun t' _ ht' => (by cases ht'; exact ⟨i, rfl, hv₀⟩)⟩
      | _ => exact (bugA_val hk).elim
  | callee => exact (bugA_val h).elim

theorem convA_val {ev : Frame S → Term S → Analysis S} {v₀ : Value S} {F u : Nat} {toNum : Bool}
    {v : Value S} (h : (convA P pr ev v₀ F u toNum).outcome = .val v) :
    ∃ q F' u' w, v₀ = .meas q F' u' w ∧ (toNum = false → v = .meas q F u w) ∧
      (toNum = true → ∃ x, v = .scalar x) := by
  unfold convA at h
  split at h
  · rename_i q F' u' w
    split at h
    · obtain ⟨vs, _, hf⟩ := strict_val h
      refine ⟨q, F', u', w, rfl, ?_, ?_⟩
      · intro ht
        subst ht
        unfold convOutcome at hf
        repeat' split at hf
        all_goals first
          | exact (Outcome.val.inj hf).symm
          | (cases hf; done)
          | simp_all
      · intro ht
        subst ht
        unfold convOutcome at hf
        repeat' split at hf
        all_goals first
          | exact ⟨_, (Outcome.val.inj hf).symm⟩
          | (cases hf; done)
          | simp_all
    · exact (bugA_val h).elim
  · exact (bugA_val h).elim

theorem wrapM_val {F u : Nat} {w : Option (Inst S)} {r : PrimOut S} {v : Value S}
    (h : wrapM F u w r = .val v) : ∃ q, v = .meas q F u w := by
  unfold wrapM at h
  repeat' split at h
  all_goals first
    | exact ⟨_, (Outcome.val.inj h).symm⟩
    | cases h

theorem primOutcome_val {po : PrimOut S} {v : Value S} (h : primOutcome po = .val v) :
    po = .ok v := by
  cases po <;> simp_all [primOutcome]

theorem primOutcome_flat (hflat : PrimFlat pr) {o : Op} {vs : List (Value S)} {v : Value S}
    (h : primOutcome (pr.apply o vs) = .val v) : IsFlat v :=
  hflat o vs v (primOutcome_val h)

theorem bindP_ok {po : PrimOut S} {f : Value S → PrimOut S} {x : Value S}
    (h : bindP po f = .ok x) : ∃ y, po = .ok y ∧ f y = .ok x := by
  cases po with
  | ok y => exact ⟨y, rfl, h⟩
  | computation => cases h
  | bug => cases h

theorem foldl_accStep (hflat : PrimFlat pr) {k : FoldKind} {L : List (Value S)} :
    ∀ (xs : List (Value S)) (acc : PrimOut S), (∀ x ∈ xs, x ∈ L) →
      (∀ a, acc = .ok a → IsFlat a ∨ a ∈ L) →
      ∀ a, xs.foldl (fun acc x => bindP acc (accStep pr k · x)) acc = .ok a → IsFlat a ∨ a ∈ L := by
  intro xs
  induction xs with
  | nil => intro acc _ hacc a h; exact hacc a h
  | cons x xs ih =>
    intro acc hxs hacc a h
    simp only [List.foldl_cons] at h
    refine ih _ (fun y hy => hxs y (List.mem_cons_of_mem _ hy)) ?_ a h
    intro b hb
    obtain ⟨y, hy, hs⟩ := bindP_ok hb
    have hyL := hacc y hy
    have hxL := hxs x List.mem_cons_self
    unfold accStep at hs
    split at hs
    · exact Or.inl (hflat _ _ _ hs)
    · exact Or.inl (hflat _ _ _ hs)
    · exact Or.inl (hflat _ _ _ hs)
    · split at hs
      · cases hs; exact Or.inr hxL
      · cases hs; exact hyL
      · cases hs
    · split at hs
      · cases hs; exact Or.inr hxL
      · cases hs; exact hyL
      · cases hs
    · cases hs

theorem accumulate_val (hflat : PrimFlat pr) {k : FoldKind} {zero : Option S}
    {vs : List (Value S)} {v : Value S} (h : accumulate pr k zero vs = .val v) :
    IsFlat v ∨ v ∈ vs := by
  cases vs with
  | nil =>
    simp only [accumulate] at h
    split at h
    · cases h; exact Or.inl (Or.inr ⟨_, rfl⟩)
    · cases h
    · cases h
  | cons x xs =>
    have hf := foldl_accStep (k := k) (L := x :: xs) hflat xs (.ok x)
      (fun y hy => List.mem_cons_of_mem _ hy) (fun a ha => by cases ha; exact Or.inr List.mem_cons_self)
    simp only [accumulate] at h
    split at h
    · obtain ⟨y, _, hy⟩ := bindP_ok (primOutcome_val h)
      exact Or.inl (hflat _ _ _ hy)
    · exact hf v (primOutcome_val h)

theorem mfoldOutcome_val {k : FoldKind} {res : MRes} {vs : List (Value S)} {v : Value S}
    (h : mfoldOutcome pr k res vs = .val v) :
    ((∃ x, res = .keep x) ∧ (((k = .min ∨ k = .max) ∧ v ∈ vs) ∨
      ∃ q F u w y, vs.head? = some (.meas q F u w) ∧ v = .meas y F u w)) ∨
    ∃ u' q F, res = .loose u' ∧ v = .meas q F u' none := by
  cases vs with
  | nil => simp [mfoldOutcome] at h
  | cons x xs =>
    have pick : ∀ k', (k' = .min ∨ k' = .max) →
        (match mpick pr k' x xs, res with
          | some (.meas q F u w), .keep _ => Outcome.val (.meas q F u w)
          | some (.meas q F _ _), .loose u' => .val (.meas q F u' none)
          | some _, _ => .veto .bug
          | none, _ => .veto .computation) = .val v →
        ((∃ x, res = .keep x) ∧ (((k' = .min ∨ k' = .max) ∧ v ∈ x :: xs) ∨
          ∃ q F u w y, (x :: xs).head? = some (.meas q F u w) ∧ v = .meas y F u w)) ∨
        ∃ u' q F, res = .loose u' ∧ v = .meas q F u' none := by
      intro k' hk' h'
      cases hm : mpick pr k' x xs with
      | none => rw [hm] at h'; cases h'
      | some y =>
        rw [hm] at h'
        have hy := mpick_mem xs x y hm
        have hmem : y ∈ x :: xs := by
          rcases hy with rfl | hy'
          · exact List.mem_cons_self
          · exact List.mem_cons_of_mem _ hy'
        cases y <;> cases res <;> simp only at h' <;> try cases h'
        · exact Or.inl ⟨⟨_, rfl⟩, Or.inl ⟨hk', hmem⟩⟩
        · exact Or.inr ⟨_, _, _, rfl, rfl⟩
    cases k
    case min => exact pick .min (Or.inl rfl) h
    case max => exact pick .max (Or.inr rfl) h
    all_goals simp only [mfoldOutcome] at h
    case sum | avg =>
      split at h
      · rename_i q F u w
        split at h
        · cases h
          exact Or.inl ⟨⟨_, rfl⟩, Or.inr ⟨q, F, u, w, _, by simp, rfl⟩⟩
        · cases h
          exact Or.inr ⟨_, _, F, rfl, rfl⟩
        · cases h
        · cases h
      · cases h
    all_goals cases h

theorem junction_val {a : Bool} {as : List (Analysis S)} {v : Value S}
    (h : (junction a as).outcome = .val v) :
    (∃ b, v = .bool b) ∨ ∃ x ∈ as, x.outcome = .val v := by
  change junctionOutcome a (as.map Analysis.outcome) = .val v at h
  rcases junctionOutcome_cases a (as.map Analysis.outcome) with ⟨b, hb⟩ | hm
  · rw [hb] at h
    cases h
    exact Or.inl ⟨b, rfl⟩
  · rw [h] at hm
    exact Or.inr (List.mem_map.1 hm)

theorem chooseA_val {c b d : Analysis S} {v : Value S} (h : (chooseA c b d).outcome = .val v) :
    b.outcome = .val v ∨ d.outcome = .val v := by
  rw [chooseA_outcome] at h
  unfold chooseOutcome at h
  split at h
  · exact Or.inl h
  · exact Or.inr h
  · cases h
  · cases h

theorem choose_val {ev : Frame S → Term S → Analysis S} {fr : Frame S} {v : Value S} :
    ∀ (bs : List (Term S × Term S)) (acc : Analysis S),
      (bs.foldl (fun acc (c, b) => chooseA (ev fr c) (ev fr b) acc) acc).outcome = .val v →
      acc.outcome = .val v ∨ ∃ p ∈ bs, (ev fr p.2).outcome = .val v := by
  intro bs
  induction bs with
  | nil => intro acc h; exact Or.inl h
  | cons p bs ih =>
    intro acc h
    simp only [List.foldl_cons] at h
    rcases ih _ h with h' | ⟨q, hq, h'⟩
    · rcases chooseA_val h' with h'' | h''
      · exact Or.inr ⟨p, List.mem_cons_self, h''⟩
      · exact Or.inl h''
    · exact Or.inr ⟨q, List.mem_cons_of_mem _ hq, h'⟩

theorem findA_val {v : Value S} : ∀ (ps : List (Analysis S × Analysis S)),
    (findA ps).outcome = .val v → ∃ p ∈ ps, p.2.outcome = .val v := by
  intro ps
  induction ps with
  | nil => intro h; simp [findA, noMatch, mk] at h
  | cons p ps ih =>
    intro h
    simp only [findA] at h
    rcases chooseA_val h with h' | h'
    · exact ⟨p, List.mem_cons_self, h'⟩
    · obtain ⟨q, hq, h''⟩ := ih h'
      exact ⟨q, List.mem_cons_of_mem _ hq, h''⟩

theorem selectA_val {ev : Frame S → Term S → Analysis S} {fr : Frame S} {instant : S}
    {v : Value S} : ∀ (cands : List (Option S × Term S)) (chosen : Option (Term S)),
      (selectA pr C ev fr instant cands chosen).outcome = .val v →
      (∃ c ∈ cands, (ev fr c.2).outcome = .val v) ∨ ∃ t, chosen = some t ∧ (ev fr t).outcome = .val v := by
  intro cands
  induction cands with
  | nil =>
    intro chosen h
    cases chosen with
    | some t => exact Or.inr ⟨t, rfl, h⟩
    | none => simp [selectA, noMatch, mk] at h
  | cons c cands ih =>
    intro chosen h
    obtain ⟨start, t⟩ := c
    have lift : ∀ ch, ((∃ c ∈ cands, (ev fr c.2).outcome = .val v) ∨
        ∃ t', ch = some t' ∧ (ev fr t').outcome = .val v) →
        (ch = chosen ∨ ch = some t) →
        (∃ c ∈ (start, t) :: cands, (ev fr c.2).outcome = .val v) ∨
          ∃ t', chosen = some t' ∧ (ev fr t').outcome = .val v := by
      intro ch hr hch
      rcases hr with ⟨c', hc', h'⟩ | ⟨t', hct, h'⟩
      · exact Or.inl ⟨c', List.mem_cons_of_mem _ hc', h'⟩
      · rcases hch with hch | hch
        · exact Or.inr ⟨t', hch ▸ hct, h'⟩
        · have htt : t = t' := Option.some.inj (hch.symm.trans hct)
          exact Or.inl ⟨(start, t), List.mem_cons_self, by rw [htt]; exact h'⟩
    cases start with
    | none => exact lift _ (ih (some t) h) (Or.inr rfl)
    | some st =>
      simp only [selectA] at h
      split at h
      · exact lift _ (ih chosen h) (Or.inl rfl)
      · exact lift _ (ih (some t) h) (Or.inr rfl)
      · simp [mk] at h

theorem listOp_val {ev : Frame S → Term S → Analysis S} {fr : Frame S} {l : Term S} {b : Nat}
    {k : List (Lazy S) → List (Frame S) → Analysis S} {v : Value S}
    (h : (listOp P ev fr l b k).outcome = .val v) :
    ∃ es name, (ev fr l).outcome = .val (.list es) ∧ P.binders[b]? = some name ∧
      (k es (elementFrames fr name b es)).outcome = .val v := by
  unfold listOp at h
  obtain ⟨v₀, hv₀, hk⟩ := dep_val h
  cases v₀ with
  | list es =>
    simp only at hk
    split at hk
    · rename_i name hn
      exact ⟨es, name, hv₀, hn, hk⟩
    · exact (bugA_val hk).elim
  | _ => exact (bugA_val hk).elim

theorem refineA_val {a : Analysis S} {bounds : List (Analysis S)} {key : Option Key}
    {preds : List (Pred S)} {v : Value S} (h : (refineA pr a bounds key preds).outcome = .val v) :
    a.outcome = .val v := by
  unfold refineA at h
  split at h
  · exact h
  · split at h
    · rename_i v₀ hv₀
      obtain ⟨vs, hvs, hf⟩ := strict_val h
      simp only [List.map_cons] at hvs
      cases vs with
      | nil => simp at hvs
      | cons x xs =>
        simp only [List.map_cons, List.cons.injEq] at hvs
        simp only [refineOutcome] at hf
        split at hf
        · cases hf
          exact hvs.1
        · cases hf
        · cases hf
        · cases hf
    · exact h

theorem filterOutcome_val {es : List (Lazy S)} {keep : List (Value S)} {v : Value S}
    (h : filterOutcome es keep = .val v) : ∃ es', v = .list es' ∧ ∀ e ∈ es', e ∈ es := by
  unfold filterOutcome at h
  cases h
  refine ⟨_, rfl, fun e he => ?_⟩
  obtain ⟨⟨e₀, k₀⟩, hp, hpe⟩ := List.mem_filterMap.1 he
  simp only at hpe
  split at hpe
  · cases hpe
    exact (List.of_mem_zip hp).1
  · cases hpe

theorem sortOutcome_val {desc : Bool} {es : List (Lazy S)} {keys : List (Value S)} {v : Value S}
    (h : sortOutcome pr desc es keys = .val v) : ∃ es', v = .list es' ∧ ∀ e ∈ es', e ∈ es := by
  cases hc : ((es.zip keys).all fun a => (es.zip keys).all fun b => (pr.compare a.2 b.2).isSome)
  · simp [sortOutcome, hc] at h
  · simp only [sortOutcome, hc, ↓reduceIte] at h
    cases h
    refine ⟨_, rfl, fun e he => ?_⟩
    obtain ⟨p, hp, rfl⟩ := List.mem_map.1 he
    exact (List.of_mem_zip ((List.mem_mergeSort).1 hp)).1

theorem topOutcome_val {vs : List (Value S)} {v : Value S} (h : topOutcome pr vs = .val v) :
    ∃ es c es', vs = [.list es, .scalar c] ∧ v = .list es' ∧ ∀ e ∈ es', e ∈ es := by
  unfold topOutcome at h
  split at h
  · split at h
    · cases h
      exact ⟨_, _, _, rfl, rfl, fun e he => List.mem_of_mem_take he⟩
    · cases h
  · cases h

theorem appendOutcome_val {vs : List (Value S)} {v : Value S} (h : appendOutcome vs = .val v) :
    ∃ a b, vs = [.list a, .list b] ∧ v = .list (a ++ b) := by
  unfold appendOutcome at h
  split at h
  · cases h
    exact ⟨_, _, rfl, rfl⟩
  · cases h

/-- A range is of two measure operands, in one order or the other. -/
theorem range_val {o : Op} {w : Option (Inst S)} {vs : List (Value S)} {v : Value S}
    (h : mopOutcome pr o .range w vs = .val v) :
    ∃ qa Fa ua wa qb Fb ub wb, vs = [.meas qa Fa ua wa, .meas qb Fb ub wb] ∧
      (v = .mrange (.meas qa Fa ua wa) (.meas qb Fb ub wb) ∨
        v = .mrange (.meas qb Fb ub wb) (.meas qa Fa ua wa)) := by
  unfold mopOutcome at h
  dsimp only at h
  split at h
  · split at h
    · cases h
      exact ⟨_, _, _, _, _, _, _, _, rfl, Or.inr rfl⟩
    · cases h
      exact ⟨_, _, _, _, _, _, _, _, rfl, Or.inl rfl⟩
    · cases h
  · cases h

theorem rangeA_val {lo hi : Analysis S} {v : Value S} (h : (rangeA pr lo hi).outcome = .val v) :
    ∃ qa Fa ua wa qb Fb ub wb, lo.outcome = .val (.meas qa Fa ua wa) ∧
      hi.outcome = .val (.meas qb Fb ub wb) ∧
      (v = .mrange (.meas qa Fa ua wa) (.meas qb Fb ub wb) ∨
        v = .mrange (.meas qb Fb ub wb) (.meas qa Fa ua wa)) := by
  obtain ⟨vs, hvs, hf⟩ := strict_val h
  obtain ⟨qa, Fa, ua, wa, qb, Fb, ub, wb, rfl, hv⟩ := range_val hf
  simp only [List.map_cons, List.map_nil, List.cons.injEq, and_true] at hvs
  exact ⟨qa, Fa, ua, wa, qb, Fb, ub, wb, hvs.1, hvs.2, hv⟩

end Outcomes

/-! ## Evaluators that keep the claims -/

section Frames

variable {P : Program S K} {pr : Prim S K} {C : Ctx S} {σ : Request S} {A : OAssign S}

/-- The evaluator `ev` keeps the claims of origins. -/
def EvO (P : Program S K) (pr : Prim S K) (C : Ctx S) (σ : Request S) (A : OAssign S)
    (ev : Frame S → Term S → Analysis S) : Prop :=
  ∀ fr Δ t ot v, FrameO P pr C σ A fr Δ → Og P A fr.inst.def_ Δ t ot →
    (ev fr t).outcome = .val v → ValO P pr C σ A (oclaim P pr C σ fr ot) v

/-- Every instance value of `ev` is the fixed value of its term. -/
def EvFix (P : Program S K) (pr : Prim S K) (C : Ctx S) (σ : Request S)
    (ev : Frame S → Term S → Analysis S) : Prop :=
  ∀ fr t i, (ev fr t).outcome = .val (.inst i) → PathFix P pr C σ fr t i

theorem InstO.outer' {i : Inst S} (h : InstO P pr C σ A i) :
    ∀ p ∈ i.outer, LazyO P pr C σ A (iclaim (impOT P p.1)) p.2 := by
  cases h with
  | mk _ _ ho => exact ho

theorem FrameO.inst' {fr : Frame S} {Δ : List (Nat × OTy S)} (h : FrameO P pr C σ A fr Δ) :
    InstO P pr C σ A fr.inst := by
  cases h with
  | mk hi _ _ _ => exact hi

theorem FrameO.env' {fr : Frame S} {Δ : List (Nat × OTy S)} (h : FrameO P pr C σ A fr Δ) :
    ∀ p ∈ fr.env, LazyO P pr C σ A (iclaim (impOT P p.1)) p.2 := by
  cases h with
  | mk _ he _ _ => exact he

theorem FrameO.bind' {fr : Frame S} {Δ : List (Nat × OTy S)} (h : FrameO P pr C σ A fr Δ) :
    ∀ b ot e, lookup Δ.reverse b = some ot → lookup fr.binders.reverse b = some e →
      LazyO P pr C σ A (oclaim P pr C σ fr ot) e := by
  cases h with
  | mk _ _ _ hb => exact hb

theorem instFrame_o (hA : OrigOK P C A) {i : Inst S} {dd : Def S K} (hi : InstO P pr C σ A i)
    (hdd : P.defs[i.def_]? = some dd) : FrameO P pr C σ A (instFrame i dd) [] := by
  have ho := hi.outer'
  have hpf : FrameO P pr C σ A (Frame.mk i i.outer [] i.path) [] :=
    FrameO.mk hi ho (fun b ot h => by simp [lookup] at h) (fun b ot e h => by simp [lookup] at h)
  unfold instFrame
  refine FrameO.mk hi ?_ (fun b ot h => by simp [lookup] at h) (fun b ot e h => by simp [lookup] at h)
  intro p hp
  rcases List.mem_append.1 hp with hp | hp
  · obtain ⟨⟨g, t⟩, hm, rfl⟩ := List.mem_map.1 hp
    obtain ⟨ot, hog, hw⟩ := hA.providers _ _ g t hdd hm
    exact LazyO.eval hpf hog (Claim.imp_trans _ _ _ (hw.imp _) (oclaim_iclaim _ _))
  · exact ho p hp

theorem rootProvider_o (hA : OrigOK P C A) : FrameO P pr C σ A (rootProvider P pr C) [] := by
  have hroot : ∀ p ∈ rootEnv P pr C, LazyO P pr C σ A (iclaim (impOT P p.1)) p.2 := by
    intro p hp
    unfold rootEnv at hp
    obtain ⟨⟨⟨rb, ty⟩, j⟩, hm, rfl⟩ := List.mem_map.1 hp
    have hget : P.implicits[j]? = some (rb, ty) := by
      obtain ⟨h1, h2, h3⟩ := List.mem_zipIdx hm
      simp only [Nat.zero_add] at h2 h3
      rw [h3]
      exact List.getElem?_eq_getElem h2
    cases rb with
    | now => exact LazyO.ready (ValO.scalar _) (Claim.imp_refl _)
    | effective => exact LazyO.ready (ValO.scalar _) (Claim.imp_refl _)
    | global t =>
      obtain ⟨ot, hog, hw⟩ := hA.globals j t ty hget
      exact LazyO.global hog (Claim.imp_trans _ _ _ (hw.imp _) (oclaim_iclaim _ _))
  have hi : InstO P pr C σ A (rootInst P pr C) :=
    InstO.mk (fun _ _ _ _ h => by simp at h) (fun _ _ h => by simp at h) hroot
  exact FrameO.mk hi hroot (fun b ot h => by simp [lookup] at h) (fun b ot e h => by simp [lookup] at h)

theorem elementFrames_o {fr : Frame S} {Δ : List (Nat × OTy S)} (hfr : FrameO P pr C σ A fr Δ)
    {b : Nat} {ote : OTy S} (hl : ote.Local) {es : List (Lazy S)}
    (hes : ∀ e ∈ es, LazyO P pr C σ A (oclaim P pr C σ fr ote) e) (name : String) :
    ∀ f ∈ elementFrames fr name b es, FrameO P pr C σ A f (Δ ++ [(b, ote)]) ∧ f.inst = fr.inst := by
  intro f hf
  unfold elementFrames at hf
  obtain ⟨⟨e, k⟩, hm, rfl⟩ := List.mem_map.1 hf
  have hmem : e ∈ es := by
    obtain ⟨_, h2, h3⟩ := List.mem_zipIdx hm
    rw [h3]
    apply List.getElem_mem
  have he := hes e hmem
  cases hfr with
  | @mk i env bs path _ hi henv hloc hbind =>
    refine ⟨FrameO.mk hi henv ?_ ?_, rfl⟩
    · intro b' ot h
      simp only [List.reverse_append, List.reverse_cons, List.reverse_nil, List.nil_append,
        List.cons_append] at h
      rw [lookup_cons] at h
      by_cases hb : b = b'
      · simp only [hb, ite_true, Option.some.injEq] at h
        subst h
        exact hl
      · simp only [hb, ite_false] at h
        exact hloc b' ot h
    · intro b' ot e' h h'
      simp only [List.reverse_append, List.reverse_cons, List.reverse_nil, List.nil_append,
        List.cons_append] at h h'
      rw [lookup_cons] at h h'
      by_cases hb : b = b'
      · simp only [hb, ite_true, Option.some.injEq] at h h'
        subst h h'
        exact he.imp (local_imp hl rfl)
      · simp only [hb, ite_false] at h h'
        exact (hbind b' ot e' h h').imp (local_imp (hloc b' ot h) rfl)

theorem force_o (hA : OrigOK P C A) {ev : Frame S → Term S → Analysis S} (hev : EvO P pr C σ A ev)
    {c : Claim S} {e : Lazy S} (he : LazyO P pr C σ A c e) {v : Value S}
    (h : (force P pr C ev e).outcome = .val v) : ValO P pr C σ A c v := by
  cases he with
  | ready hv hi =>
    simp only [force, mk, Outcome.isVal, ite_true] at h
    cases h
    exact hv.imp hi
  | veto r => simp [force, mk] at h
  | eval hf ht hi => exact (hev _ _ _ _ _ hf ht h).imp hi
  | global ht hi => exact (hev _ _ _ _ _ (rootProvider_o hA) ht h).imp hi

end Frames

/-! ## Members, projections and bindings -/

section Members

variable {P : Program S K} {pr : Prim S K} {C : Ctx S} {σ : Request S} {A : OAssign S}

theorem member_val {fr : Frame S} {d : Nat} {k : Def S K → Frame S → Analysis S} {v : Value S}
    (h : (member P fr d k).outcome = .val v) (hd : fr.inst.def_ = d) :
    ∃ dd, P.defs[d]? = some dd ∧ (k dd (instFrame fr.inst dd)).outcome = .val v := by
  unfold member at h
  rw [ite_eq_left hd.symm] at h
  cases hdd : P.defs[d]? with
  | none => rw [hdd] at h; exact (bugA_val h).elim
  | some dd => rw [hdd] at h; exact ⟨dd, rfl, h⟩

theorem fieldTerm_cases {dd : Def S K} {f : String} {d : Nat} {ft : Term S}
    (h : fieldTerm dd f d = some ft) : (∃ j, ft = .param d j) ∨ (∃ j, ft = .result d j) := by
  unfold fieldTerm at h
  split at h
  · cases h; exact Or.inl ⟨_, rfl⟩
  · split at h
    · cases h; exact Or.inr ⟨_, rfl⟩
    · cases h

theorem fieldTerm_not_project {dd : Def S K} {f : String} {d : Nat} {ft : Term S}
    (h : fieldTerm dd f d = some ft) : ∀ r f', ft ≠ .project r f' := by
  intro r f' he
  subst he
  rcases fieldTerm_cases h with ⟨j, hj⟩ | ⟨j, hj⟩ <;> cases hj

theorem og_member {d : Nat} {dd : Def S K} {f : String} {ft : Term S}
    (h : fieldTerm dd f d = some ft) : Og P A d [] ft (memberOrig A ft) := by
  rcases fieldTerm_cases h with ⟨j, rfl⟩ | ⟨j, rfl⟩
  · exact Og.param
  · exact Og.result

theorem liftP_fix {r : Term S} {d' : Nat} {πc πr : Term S} (hl : LiftP P r d' πc πr)
    {fr : Frame S} {i : Inst S} {dd : Def S K} (hr : PathFix P pr C σ fr r i) (hi : i.def_ = d')
    (hdd : P.defs[d']? = some dd) :
    ∀ j, PathFix P pr C σ (instFrame i dd) πc j → PathFix P pr C σ fr πr j := by
  induction hl with
  | field hdd' hft =>
    intro j hj
    rw [hdd] at hdd'
    cases hdd'
    exact PathFix.proj hr (hi ▸ hdd) (hi ▸ hft) hj.toFix
  | proj f _ ih =>
    intro j hj
    cases hj with
    | fix hnp _ => exact (hnp _ _ rfl).elim
    | proj hp hdd₀ hft₀ hfx => exact PathFix.proj (ih _ hp) hdd₀ hft₀ hfx

/-- A field's origin, lifted into the caller of the projection. -/
theorem lift_imp {r : Term S} {d' : Nat} {a b : OTy S} (hl : Lift P r d' a b) {fr : Frame S}
    {i : Inst S} {dd : Def S K} (hr : PathFix P pr C σ fr r i) (hi : i.def_ = d')
    (hdd : P.defs[d']? = some dd) :
    (oclaim P pr C σ (instFrame i dd) a).Imp (oclaim P pr C σ fr b) := by
  induction hl with
  | dot => exact fun w h => h
  | self =>
    intro w h
    simp only [OwnOK] at h
    exact ⟨i, h, hr⟩
  | term hlp =>
    rintro w ⟨j, rfl, hj⟩
    exact ⟨j, rfl, liftP_fix hlp hr hi hdd j hj⟩
  | several => exact fun _ h => h
  | dotSeveral => exact fun _ h => h
  | top t => exact Claim.imp_top _
  | list _ ih => exact ih
  | inst ds => exact Claim.imp_refl _

theorem lookup_mapEval (fr : Frame S) : ∀ (args : List (Nat × Term S)) (k : Nat) (π : Term S),
    lookup args k = some π →
      lookup (args.map (fun (i, t) => (i, Lazy.eval fr t))) k = some (.eval fr π) := by
  intro args
  induction args with
  | nil => intro k π h; simp [lookup] at h
  | cons p args ih =>
    intro k π h
    obtain ⟨j, t⟩ := p
    rw [lookup_cons] at h
    simp only [List.map_cons]
    rw [lookup_cons]
    by_cases hj : j = k
    · simp only [hj, ite_true, Option.some.injEq] at h ⊢
      rw [h]
    · simp only [hj, ite_false] at h ⊢
      exact ih k π h

/-- A callee path, fixed in the callee when the caller's reading of it is fixed. -/
theorem bindP_fix {args : List (Nat × Term S)} {e : Nat} {π πc : Term S}
    (hb : BindP P args e π πc) {fr : Frame S} {path : Key} {outer : List (Nat × Lazy S)}
    {dd : Def S K} : ∀ i, PathFix P pr C σ fr π i → PathFix P pr C σ
      (instFrame (.mk e path (args.map (fun (i, t) => (i, Lazy.eval fr t))) outer) dd) πc i := by
  induction hb with
  | param hk hnc hdd hpd hpr hkind =>
    intro i hi
    exact PathFix.fix (fun _ _ h => by cases h)
      (Fix.arg rfl hdd hpd hpr hkind (lookup_mapEval fr _ _ _ hk) hnc hi.toFix)
  | proj f _ ih =>
    intro i hi
    cases hi with
    | fix hnp _ => exact (hnp _ _ rfl).elim
    | proj hp hdd₀ hft₀ hfx => exact PathFix.proj (ih _ hp) hdd₀ hft₀ hfx

/-- An argument's origin, read through the binding of the instance it is an argument of. -/
theorem bindL_imp {args : List (Nat × Term S)} {e : Nat} {a b : OTy S} (hb : BindL P args e a b)
    {fr : Frame S} {path : Key} {outer : List (Nat × Lazy S)} {dd : Def S K} :
    (oclaim P pr C σ fr a).Imp (oclaim P pr C σ
      (instFrame (.mk e path (args.map (fun (i, t) => (i, Lazy.eval fr t))) outer) dd) b) := by
  induction hb with
  | dot => exact fun w h => h
  | term hp =>
    rintro w ⟨j, rfl, hj⟩
    exact ⟨j, rfl, bindP_fix hp j hj⟩
  | several => exact fun _ h => h
  | top t => exact Claim.imp_top _
  | list _ ih => exact ih
  | inst ds => exact Claim.imp_refl _

end Members

/-! ## Parameters -/

section Params

variable {P : Program S K} {pr : Prim S K} {C : Ctx S} {σ : Request S} {A : OAssign S}

/-- The owner a request value is sized by: the instance of the parameter's origin, or the
parameter's own instance or none. -/
theorem reqOwnerA_val {ev : Frame S → Term S → Analysis S} {fr : Frame S} {pd : ParamDecl S K}
    {fam : Family S} {k : Option (Inst S) → Analysis S} {v : Value S}
    (h : (reqOwnerA ev fr pd fam k).outcome = .val v) :
    ∃ w, (k w).outcome = .val v ∧
      (∀ t, pd.origin = some t → ∃ i, w = some i ∧ (ev fr t).outcome = .val (.inst i)) ∧
      (pd.origin = none → w = if fam.static then none else some fr.inst) := by
  unfold reqOwnerA at h
  split at h
  · rename_i t ht
    obtain ⟨v₀, hv₀, hk⟩ := dep_val h
    cases v₀ with
    | inst i =>
      refine ⟨some i, hk, ?_, ?_⟩
      · intro t' ht'
        rw [ht] at ht'
        cases ht'
        exact ⟨i, rfl, hv₀⟩
      · intro hn
        rw [ht] at hn
        cases hn
    | _ => exact (bugA_val hk).elim
  · rename_i ht
    refine ⟨_, h, ?_, fun _ => rfl⟩
    intro t' ht'
    rw [ht] at ht'
    cases ht'

theorem reqMeasA_val {ev : Frame S → Term S → Analysis S} {fr : Frame S} {pd : ParamDecl S K}
    {n : S} {u : Nat} {key : Key} {v : Value S} (h : (reqMeasA P pr ev fr pd n u key).outcome = .val v) :
    ∃ F s fam q w, pd.ty = .measure F s ∧ P.families[F]? = some fam ∧ v = .meas q F u w ∧
      (∀ t, pd.origin = some t → ∃ i, w = some i ∧ (ev fr t).outcome = .val (.inst i)) ∧
      (pd.origin = none → w = if fam.static then none else some fr.inst) := by
  unfold reqMeasA at h
  split at h
  · rename_i F s hty
    split at h
    · rename_i fam hfam
      split at h
      · obtain ⟨w, hk, hsome, hnone⟩ := reqOwnerA_val h
        obtain ⟨q, rfl⟩ := sizedA_val hk
        exact ⟨F, s, fam, q, w, hty, hfam, rfl, hsome, hnone⟩
      · simp [badRequestA, mk] at h
    · exact (bugA_val h).elim
  · simp [badRequestA, mk] at h

theorem reqMRangeA_val {ev : Frame S → Term S → Analysis S} {fr : Frame S} {pd : ParamDecl S K}
    {nlo nhi : S} {ulo uhi : Nat} {key : Key} {v : Value S}
    (h : (reqMRangeA P pr ev fr pd nlo ulo nhi uhi key).outcome = .val v) :
    ∃ F s fam qa ua qb ub w, pd.ty = .mrange F s ∧ P.families[F]? = some fam ∧
      v = .mrange (.meas qa F ua w) (.meas qb F ub w) ∧
      (∀ t, pd.origin = some t → ∃ i, w = some i ∧ (ev fr t).outcome = .val (.inst i)) ∧
      (pd.origin = none → w = if fam.static then none else some fr.inst) := by
  unfold reqMRangeA at h
  split at h
  · rename_i F s hty
    split at h
    · rename_i fam hfam
      split at h
      · obtain ⟨w, hk, hsome, hnone⟩ := reqOwnerA_val h
        obtain ⟨qa, Fa, ua, wa, qb, Fb, ub, wb, ha, hb, hv⟩ := rangeA_val hk
        obtain ⟨_, ha'⟩ := sizedA_val ha
        obtain ⟨_, hb'⟩ := sizedA_val hb
        cases ha'
        cases hb'
        rcases hv with rfl | rfl
        · exact ⟨F, s, fam, _, _, _, _, w, hty, hfam, rfl, hsome, hnone⟩
        · exact ⟨F, s, fam, _, _, _, _, w, hty, hfam, rfl, hsome, hnone⟩
      · simp [badRequestA, mk] at h
    · exact (bugA_val h).elim
  · simp [badRequestA, mk] at h

theorem argA_eq {ev : Frame S → Term S → Analysis S} {fr : Frame S} {e : Lazy S}
    (h : ¬ IsCalleeArg e) : argA P pr C ev fr e = force P pr C ev e := by
  unfold argA
  split
  · exact (h ⟨_, _, rfl, IsCallee.lit _ _ _ _⟩).elim
  · exact (h ⟨_, _, rfl, IsCallee.range _ _ _ _ _ _ _ _⟩).elim
  · rfl

theorem placeValue_flat {v : Value S} {ty : Ty K} (h : fitsTy pr v ty = true) :
    IsFlat (placeValue pr C v) := by
  cases v <;> cases ty <;> simp_all [fitsTy, placeValue, IsFlat]

/-- The rows of a rows parameter of `rd`, under a claim its declared origin allows. -/
theorem rowsList_o {rd : Nat} {key : Key} {env : List (Nat × Lazy S)}
    (henv : ∀ p ∈ env, LazyO P pr C σ A (iclaim (impOT P p.1)) p.2) (cnt : Nat) {c : Claim S}
    (hc : ∀ ds, c ≠ .inst ds) (hl : ∀ ds, c = .list (.inst ds) → rd ∈ ds) :
    ValO P pr C σ A c (.list ((List.range cnt).map (fun r =>
      Lazy.ready (.val (.inst (.mk rd (key ++ [toString (r + 1)]) [] env)))))) := by
  have hrow : ∀ r c', (∀ ds, c' = .inst ds → rd ∈ ds) →
      LazyO P pr C σ A c' (Lazy.ready (.val (.inst (.mk rd (key ++ [toString (r + 1)]) [] env)))) :=
    fun r c' h' => LazyO.ready (ValO.inst (InstO.mk (fun _ _ _ _ h => by simp at h)
      (fun _ _ h => by simp at h) henv) (fun ds h => h' ds h)) (Claim.imp_refl c')
  cases c with
  | leaf p =>
    refine ValO.listLeaf ?_
    intro e he
    obtain ⟨r, _, rfl⟩ := List.mem_map.1 he
    exact hrow r _ (fun ds h => by cases h)
  | list c' =>
    refine ValO.list ?_
    intro e he
    obtain ⟨r, _, rfl⟩ := List.mem_map.1 he
    exact hrow r _ (fun ds h => by subst h; exact hl ds rfl)
  | inst ds => exact (hc ds rfl).elim

theorem rowsOT_claim {rd : Nat} {ot : OTy S} (h : RowsOT rd ot) (fr : Frame S) :
    (∀ ds, oclaim P pr C σ fr ot ≠ .inst ds) ∧
      (∀ ds, oclaim P pr C σ fr ot = .list (.inst ds) → rd ∈ ds) := by
  cases ot with
  | leaf o => exact ⟨fun ds h => by simp [oclaim] at h, fun ds h => by simp [oclaim] at h⟩
  | inst ds => exact h.elim
  | top => exact ⟨fun ds h => by simp [oclaim, topC] at h, fun ds h => by simp [oclaim, topC] at h⟩
  | list t =>
    refine ⟨fun ds h => by simp [oclaim] at h, ?_⟩
    intro ds h
    cases t with
    | leaf o => simp [oclaim] at h
    | list _ => simp [oclaim] at h
    | top => simp [oclaim, topC] at h
    | inst ds' =>
      simp only [oclaim, Claim.list.injEq, Claim.inst.injEq] at h
      subst h
      exact h

theorem rowsA_o (hA : OrigOK P C A) {ev : Frame S → Term S → Analysis S} (hev : EvO P pr C σ A ev)
    {i : Inst S} {dd : Def S K} {k : Nat} {pd : ParamDecl S K} {rd : Nat} (hi : InstO P pr C σ A i)
    (hdd : P.defs[i.def_]? = some dd) (hpd : dd.params[k]? = some pd) (hk : pd.kind = .rows rd)
    {v : Value S} (h : (rowsA σ ev (instFrame i dd) pd rd).outcome = .val v) :
    ValO P pr C σ A (oclaim P pr C σ (instFrame i dd) (A.par i.def_ k)) v := by
  have hifr := instFrame_o (pr := pr) (σ := σ) hA hi hdd
  obtain ⟨hc, hl⟩ := rowsOT_claim (P := P) (pr := pr) (C := C) (σ := σ)
    (hA.rows _ dd k pd rd hdd hpd hk) (instFrame i dd)
  simp only [rowsA] at h
  cases hs : σ ((instFrame i dd).inst.path ++ [pd.name]) with
  | none =>
    simp only [hs] at h
    cases hdef : pd.default with
    | some t =>
      simp only [hdef] at h
      exact hev _ _ _ _ _ hifr (hA.defaults _ dd k pd t hdd hpd hdef) h
    | none =>
      simp only [hdef, mk] at h
      cases h
      exact ValO.any_list (fun e he => by simp at he) _
  | some rv =>
    cases rv with
    | rows cnt =>
      simp only [hs, settled, mk] at h
      cases h
      exact rowsList_o hifr.env' _ hc hl
    | value _ => simp [hs, badRequestA, mk] at h
    | measure _ _ => simp [hs, badRequestA, mk] at h
    | mrange _ _ _ _ => simp [hs, badRequestA, mk] at h

/-- The owner of a request value satisfies the claim of the origin it is sized by. -/
theorem reqOrig_own (hfix : EvFix P pr C σ ev) {fr : Frame S} {pd : ParamDecl S K}
    {fam : Family S} {w : Option (Inst S)}
    (hsome : ∀ t, pd.origin = some t → ∃ i, w = some i ∧ (ev fr t).outcome = .val (.inst i))
    (hnone : pd.origin = none → w = if fam.static then none else some fr.inst) :
    OwnOK P pr C σ fr (reqOrig pd fam) w := by
  unfold reqOrig
  cases ho : pd.origin with
  | some t =>
    obtain ⟨j, rfl, hj⟩ := hsome t ho
    exact ⟨j, rfl, hfix _ _ _ hj⟩
  | none =>
    have hw := hnone ho
    cases hst : fam.static with
    | true => simp only [hst, ↓reduceIte] at hw ⊢; exact hw
    | false => simp only [hst, Bool.false_eq_true, ↓reduceIte] at hw ⊢; exact hw

theorem paramA_o (hA : OrigOK P C A) {ev : Frame S → Term S → Analysis S} (hev : EvO P pr C σ A ev)
    (hfix : EvFix P pr C σ ev) {i : Inst S}
    {dd : Def S K} {k : Nat} {pd : ParamDecl S K} (hi : InstO P pr C σ A i)
    (hdd : P.defs[i.def_]? = some dd) (hpd : dd.params[k]? = some pd) {v : Value S}
    (h : (paramA P pr C σ ev (instFrame i dd) pd k).outcome = .val v) :
    ValO P pr C σ A (oclaim P pr C σ (instFrame i dd) (A.par i.def_ k)) v := by
  have hifr := instFrame_o (pr := pr) (σ := σ) hA hi hdd
  cases hk : pd.kind with
  | rows rd =>
    simp only [paramA, hk] at h
    exact rowsA_o hA hev hi hdd hpd hk h
  | scalar => ?_
  | list => ?_
  all_goals
    simp only [paramA, hk] at h
    cases ha : lookup (instFrame i dd).inst.args k with
    | some arg =>
      simp only [ha] at h
      have h' := refineA_val h
      have hmem : (k, arg) ∈ i.args := lookup_mem ha
      by_cases hc : IsCalleeArg arg
      · obtain ⟨f, t, rfl, hct⟩ := hc
        cases hi with
        | @mk d' path args outer _ hcal _ =>
          have ho' := hcal k _ hmem ⟨f, t, rfl, hct⟩
          simp only [Inst.def_] at ho' ⊢
          rw [ho']
          have hown : OwnOK P pr C σ (instFrame (.mk d' path args outer) dd) (.one .self)
              (some (instFrame (.mk d' path args outer) dd).inst) := rfl
          cases hct with
          | lit n' F u o =>
            simp only [argA] at h'
            obtain ⟨q, rfl⟩ := sizedA_val h'
            exact ValO.meas hown
          | range n₁ F₁ u₁ o₁ n₂ F₂ u₂ o₂ =>
            simp only [argA] at h'
            obtain ⟨qa, Fa, ua, wa, qb, Fb, ub, wb, ha, hb, hv⟩ := rangeA_val h'
            obtain ⟨_, ha'⟩ := sizedA_val ha
            obtain ⟨_, hb'⟩ := sizedA_val hb
            cases ha'
            cases hb'
            rcases hv with rfl | rfl <;> exact ValO.mrange hown hown
      · rw [argA_eq hc] at h'
        cases hi with
        | mk hargs _ _ => exact force_o hA hev (hargs dd k arg hdd hmem hc) h'
    | none =>
      simp only [ha] at h
      cases hs : σ ((instFrame i dd).inst.path ++ [pd.name]) with
      | none =>
        simp only [hs] at h
        cases hdef : pd.default with
        | some t =>
          simp only [hdef] at h
          exact hev _ _ _ _ _ hifr (hA.defaults _ dd k pd t hdd hpd hdef) (refineA_val h)
        | none =>
          simp only [hdef, mk] at h
          first
            | (cases h; done)
            | (cases h; exact ValO.any_list (fun e he => by simp at he) _)
      | some rv =>
        cases rv with
        | rows _ => simp [hs, badRequestA, mk] at h
        | value v₀ =>
          simp only [hs] at h
          by_cases hf : fitsTy pr v₀ pd.ty = true
          · simp only [hf, ↓reduceIte] at h
            have := refineA_val h
            simp only [settled, mk] at this
            cases this
            exact ValO.flat (placeValue_flat hf)
          · simp [hf, badRequestA, mk] at h
        | measure nm u =>
          simp only [hs] at h
          obtain ⟨F, s, fam, q, w, hty, hfam, rfl, hsome, hnone⟩ := reqMeasA_val (refineA_val h)
          refine ValO.imp ?_ ((hA.request _ dd k pd F s fam hdd hpd (Or.inl hty) hfam).imp _)
          exact ValO.meas (reqOrig_own hfix hsome hnone)
        | mrange nlo ulo nhi uhi =>
          simp only [hs] at h
          obtain ⟨F, s, fam, qa, ua, qb, ub, w, hty, hfam, rfl, hsome, hnone⟩ :=
            reqMRangeA_val (refineA_val h)
          refine ValO.imp ?_ ((hA.request _ dd k pd F s fam hdd hpd (Or.inr hty) hfam).imp _)
          exact ValO.mrange (reqOrig_own hfix hsome hnone) (reqOrig_own hfix hsome hnone)

end Params

/-! ## Ordered ranges and spans

A range is stored with its lower end at or below its upper end (`CORE.md` 3.1). The typing
does not carry the order (`HasTy.mrange`); it is a property of the two places that build a
range of measures, construction and request reading (`range_ordered`,
`reqMRangeA_ordered`), for primitives whose `compare` is a total preorder. -/

section Ordered

variable {P : Program S K} {pr : Prim S K}

theorem range_ordered (hord : pr.Ordered) {o : Op} {w : Option (Inst S)} {vs : List (Value S)}
    {lo hi : Value S} (h : mopOutcome pr o .range w vs = .val (.mrange lo hi)) :
    pr.compare (base lo) (base hi) ≠ some .gt := by
  unfold mopOutcome at h
  dsimp only at h
  split at h
  · rename_i qa Fa ua wa qb Fb ub wb
    split at h
    · rename_i hgt
      cases h
      simp only [base]
      rw [hord.swap, hgt]
      simp [Ordering.swap]
    · rename_i c hngt hc
      cases h
      simp only [base]
      rw [hc]
      intro he
      exact hngt (Option.some.inj he)
    · cases h
  · cases h

theorem rangeA_ordered (hord : pr.Ordered) {a b : Analysis S} {lo hi : Value S}
    (h : (rangeA pr a b).outcome = .val (.mrange lo hi)) :
    pr.compare (base lo) (base hi) ≠ some .gt := by
  obtain ⟨vs, _, hf⟩ := strict_val h
  exact range_ordered hord hf

/-- A request range is read in order, its ends swapped when given the other way round. -/
theorem reqMRangeA_ordered (hord : pr.Ordered) {ev : Frame S → Term S → Analysis S}
    {fr : Frame S} {pd : ParamDecl S K} {nlo nhi : S} {ulo uhi : Nat} {key : Key} {lo hi : Value S}
    (h : (reqMRangeA P pr ev fr pd nlo ulo nhi uhi key).outcome = .val (.mrange lo hi)) :
    pr.compare (base lo) (base hi) ≠ some .gt := by
  unfold reqMRangeA at h
  split at h
  · split at h
    · split at h
      · obtain ⟨w, hk, _, _⟩ := reqOwnerA_val h
        exact rangeA_ordered hord hk
      · simp [badRequestA, mk] at h
    · exact (bugA_val h).elim
  · simp [badRequestA, mk] at h

/-- A span `r as u` of a range of measures (`CORE.md` 7.11), the conversion of the
difference of its ends that keeps the upper end's owner, has the range's origin when it
is not `several`. -/
theorem og_span {A : OAssign S} {d : Nat} {Δ : List (Nat × OTy S)} {r : Term S} {o : Orig S}
    {F u : Nat} (hr : Og P A d Δ r (.leaf o)) (ho : o ≠ .several) :
    Og P A d Δ (.conv (.mop .sub [.mop .upper [r] (.bound true) none,
      .mop .lower [r] (.bound false) none] (.keep 0) none) F u false) (.leaf o) :=
  Og.conv (Og.keep rfl (Og.rangeEnd hr) ho)

end Ordered

/-! ## One step keeps the claims -/

section Step

variable {P : Program S K} {pr : Prim S K} {C : Ctx S} {σ : Request S} {A : OAssign S}

/-- A literal is never an instance, at any fuel above zero. -/
theorem pathFix_lit {fr : Frame S} {i : Inst S} (h : PathFix P pr C σ fr (.lit (.bool true)) i) :
    False := by
  cases h with
  | fix _ hf =>
    obtain ⟨m₀, hm⟩ := hf
    have h1 := hm (m₀ + 1) (Nat.le_succ m₀)
    simp [eval, step, settled, mk] at h1

/-- The strongest claim of an origin type's shape, which no value but a flat one satisfies:
an owner that a literal evaluates to, and an instance of no definition. A proof device: a
flat term is judged at it (`Og.flat`) and its claim implies every claim of the shape, in
every frame (`falseOT_imp`). -/
def falseOT : OTy S → OTy S
  | .list t => .list (falseOT t)
  | .inst _ => .inst []
  | _ => .leaf (.one (.term (.lit (.bool true))))

theorem falseOT_imp (fr fr' : Frame S) :
    ∀ ot : OTy S, (oclaim P pr C σ fr (falseOT ot)).Imp (oclaim P pr C σ fr' ot)
  | .leaf _ => fun _ h => by
      obtain ⟨_, _, hp⟩ := h
      exact (pathFix_lit hp).elim
  | .top => fun _ _ => trivial
  | .inst _ => fun _ h => by simp at h
  | .list t => falseOT_imp fr fr' t

theorem flat_val (hflat : PrimFlat pr) {ev : Frame S → Term S → Analysis S} {fr : Frame S}
    {t : Term S} (ht : Flat t) {v : Value S} (h : (step P pr C σ ev fr t).outcome = .val v) :
    IsFlat v := by
  cases ht with
  | lit l =>
    cases l with
    | bool b =>
      simp only [step, settled, mk] at h
      cases h
      exact Or.inl ⟨b, rfl⟩
    | scalar s =>
      simp only [step, settled, mk] at h
      cases h
      exact Or.inr ⟨_, rfl⟩
  | veto m => simp [step, mk] at h
  | op o ts =>
    simp only [step] at h
    obtain ⟨vs, _, hf⟩ := strict_val h
    exact primOutcome_flat hflat hf
  | isVeto t =>
    simp only [step, isVetoA, mk] at h
    cases h
    exact Or.inl ⟨_, rfl⟩
  | inNum e F u =>
    simp only [step] at h
    obtain ⟨v₀, _, hc⟩ := dep_val h
    obtain ⟨_, _, _, _, _, _, h2⟩ := convA_val hc
    obtain ⟨x, rfl⟩ := h2 rfl
    exact Or.inr ⟨x, rfl⟩
  | mopPlain o ts owner =>
    simp only [step] at h
    obtain ⟨vs, _, hf⟩ := strict_val h
    simp only [mopOutcome] at hf
    exact primOutcome_flat hflat hf
  | litCallee n F u owner =>
    simp only [step, ownerA] at h
    exact (bugA_val h).elim
  | freshCallee o ts F u owner =>
    simp only [step, ownerA] at h
    exact (bugA_val h).elim
  | member o ts owner =>
    simp only [step] at h
    obtain ⟨vs, _, hf⟩ := strict_val h
    unfold mopOutcome at hf
    dsimp only at hf
    split at hf
    · split at hf
      · cases hf
        exact Or.inl ⟨_, rfl⟩
      · cases hf
    · cases hf

/-- One step keeps the claims, for an evaluator that keeps them and whose instance values are
fixed. -/
theorem step_o (hA : OrigOK P C A) (hflat : PrimFlat pr) {ev : Frame S → Term S → Analysis S}
    (hev : EvO P pr C σ A ev) (hfix : EvFix P pr C σ ev) :
    ∀ d Δ t ot, Og P A d Δ t ot → ∀ fr, fr.inst.def_ = d → FrameO P pr C σ A fr Δ → ∀ v,
      (step P pr C σ ev fr t).outcome = .val v →
        ValO P pr C σ A (oclaim P pr C σ fr ot) v := by
  intro d Δ t ot ht
  induction ht with
  | weak _ hw _ ih =>
    intro fr hd hfr v h
    exact (ih fr hd hfr v h).imp (hw.imp fr)
  | flat hf =>
    intro fr _ _ v h
    exact ValO.flat (flat_val hflat hf h)
  | @param Δ i =>
    intro fr hd hfr v h
    subst hd
    simp only [step] at h
    obtain ⟨dd, hdd, h⟩ := member_val h rfl
    cases hpd : dd.params[i]? with
    | none => simp only [hpd] at h; exact (bugA_val h).elim
    | some pd =>
      simp only [hpd] at h
      exact (paramA_o hA hev hfix hfr.inst' hdd hpd h).imp (local_imp (hA.par_local _ i) rfl)
  | @result Δ i =>
    intro fr hd hfr v h
    subst hd
    simp only [step] at h
    obtain ⟨dd, hdd, h⟩ := member_val h rfl
    cases hr : dd.results[i]? with
    | none => simp only [hr] at h; exact (bugA_val h).elim
    | some r =>
      simp only [hr] at h
      have hifr := instFrame_o (pr := pr) (σ := σ) hA hfr.inst' hdd
      exact (hev _ _ _ _ _ hifr (hA.results _ dd i r hdd hr) h).imp
        (local_imp (hA.res_local _ i) rfl)
  | @resultFlat Δ i dd r ot hdd hr hf =>
    intro fr hd hfr v h
    subst hd
    simp only [step] at h
    obtain ⟨dd', hdd', h⟩ := member_val h rfl
    rw [hdd] at hdd'
    cases hdd'
    simp only [hr] at h
    have hifr := instFrame_o (pr := pr) (σ := σ) hA hfr.inst' hdd
    exact (hev _ _ _ _ _ hifr (Og.flat (ot := falseOT ot) hf) h).imp (falseOT_imp _ _ _)
  | @rows Δ i =>
    intro fr hd hfr v h
    subst hd
    simp only [step] at h
    obtain ⟨dd, hdd, h⟩ := member_val h rfl
    cases hpd : dd.params[i]? with
    | none => simp only [hpd] at h; exact (bugA_val h).elim
    | some pd =>
      simp only [hpd] at h
      cases hk : pd.kind with
      | rows rd =>
        simp only [hk] at h
        exact (rowsA_o hA hev hfr.inst' hdd hpd hk h).imp (local_imp (hA.par_local _ i) rfl)
      | scalar => simp only [hk] at h; exact (bugA_val h).elim
      | list => simp only [hk] at h; exact (bugA_val h).elim
  | @bound Δ b ot hb =>
    intro fr _ hfr v h
    simp only [step] at h
    cases he : lookup fr.binders.reverse b with
    | none => simp only [he] at h; exact (bugA_val h).elim
    | some e =>
      simp only [he] at h
      exact force_o hA hev (hfr.bind' _ _ _ hb he) h
  | @implicit Δ g =>
    intro fr _ hfr v h
    simp only [step] at h
    cases he : lookup fr.env g with
    | none => simp only [he] at h; exact (bugA_val h).elim
    | some e =>
      simp only [he] at h
      exact (force_o hA hev (hfr.env' _ (lookup_mem he)) h).imp (iclaim_impOT _ _)
  | @project Δ r f otr ot hr hlift _ =>
    intro fr hd hfr v h
    subst hd
    simp only [step] at h
    obtain ⟨v₀, hv₀, hk⟩ := dep_val h
    cases v₀ with
    | inst i =>
      simp only at hk
      cases hdd : P.defs[i.def_]? with
      | none => rw [hdd] at hk; exact (bugA_val hk).elim
      | some dd =>
        rw [hdd] at hk
        simp only at hk
        cases hft : fieldTerm dd f i.def_ with
        | none => rw [hft] at hk; exact (bugA_val hk).elim
        | some ft =>
          rw [hft] at hk
          have hi := (hev _ _ _ _ _ hfr hr hv₀).inst_of
          have hifr := instFrame_o (pr := pr) (σ := σ) hA hi hdd
          rcases hlift _ dd ft hdd hft with hff | hl
          · obtain ⟨j, dd', r', rfl, hdd', hr', hf'⟩ := hff
            exact (hev _ _ _ _ _ hifr (Og.resultFlat (ot := falseOT ot) hdd' hr' hf') hk).imp
              (falseOT_imp _ _ _)
          · have hv := hev _ _ _ _ _ hifr (og_member hft) hk
            exact hv.imp (lift_imp hl (hfix _ _ _ hv₀) rfl hdd)
    | _ => exact (bugA_val hk).elim
  | @projectT Δ r f ds ot hr hlift _ =>
    intro fr hd hfr v h
    subst hd
    simp only [step] at h
    obtain ⟨v₀, hv₀, hk⟩ := dep_val h
    cases v₀ with
    | inst i =>
      simp only at hk
      cases hdd : P.defs[i.def_]? with
      | none => rw [hdd] at hk; exact (bugA_val hk).elim
      | some dd =>
        rw [hdd] at hk
        simp only at hk
        cases hft : fieldTerm dd f i.def_ with
        | none => rw [hft] at hk; exact (bugA_val hk).elim
        | some ft =>
          rw [hft] at hk
          have hrv := hev _ _ _ _ _ hfr hr hv₀
          have hi := hrv.inst_of
          have hm : i.def_ ∈ ds := ValO.inst_def (by simpa only [oclaim] using hrv)
          have hifr := instFrame_o (pr := pr) (σ := σ) hA hi hdd
          rcases hlift _ hm dd ft hdd hft with hff | hl
          · obtain ⟨j, dd', r', rfl, hdd', hr', hf'⟩ := hff
            exact (hev _ _ _ _ _ hifr (Og.resultFlat (ot := falseOT ot) hdd' hr' hf') hk).imp
              (falseOT_imp _ _ _)
          · have hv := hev _ _ _ _ _ hifr (og_member hft) hk
            exact hv.imp (lift_imp hl (hfix _ _ _ hv₀) rfl hdd)
    | _ => exact (bugA_val hk).elim
  | @apply Δ e name args provides ot oa hds hcal hargs hbind op hprov hpw _ _ =>
    intro fr hd hfr v h
    subst hd
    simp only [step, settled, mk] at h
    cases h
    refine ValO.inst (InstO.mk ?_ ?_ ?_) (fun ds' hc => hds ds' (oclaim_inst hc))
    · intro dd j e' _ hm hnc
      obtain ⟨⟨j', t⟩, hm', heq⟩ := List.mem_map.1 hm
      simp only [Prod.mk.injEq] at heq
      obtain ⟨rfl, rfl⟩ := heq
      have hnc' : ¬ IsCallee t := fun h' => hnc ⟨fr, t, rfl, h'⟩
      rcases hbind _ t hm' hnc' with hf | hb
      · exact LazyO.eval hfr (Og.flat (ot := falseOT _) hf) (falseOT_imp _ _ _)
      · exact LazyO.eval hfr (hargs _ t hm' hnc') (bindL_imp hb)
    · intro j e' hm hc
      obtain ⟨⟨j', t⟩, hm', heq⟩ := List.mem_map.1 hm
      simp only [Prod.mk.injEq] at heq
      obtain ⟨rfl, rfl⟩ := heq
      obtain ⟨f, t', he, hct⟩ := hc
      cases he
      exact hcal _ _ hm' hct
    · intro p hp
      rcases List.mem_append.1 hp with hp | hp
      · obtain ⟨⟨g, t⟩, hm, rfl⟩ := List.mem_map.1 hp
        exact LazyO.eval hfr (hprov (g, t) hm)
          (Claim.imp_trans _ _ _ ((hpw (g, t) hm).imp fr) (oclaim_iclaim _ _))
      · exact hfr.env' p hp
  | select oc hc hw _ =>
    intro fr hd hfr v h
    subst hd
    simp only [step] at h
    obtain ⟨v₀, _, hk⟩ := dep_val h
    cases v₀ with
    | scalar instant =>
      simp only at hk
      rcases selectA_val _ none hk with ⟨c, hcm, h'⟩ | ⟨t, ht, _⟩
      · exact (hev _ _ _ _ _ hfr (hc c hcm) h').imp ((hw c hcm).imp fr)
      · cases ht
    | _ => exact (bugA_val hk).elim
  | and hts _ =>
    intro fr hd hfr v h
    subst hd
    simp only [step] at h
    rcases junction_val h with ⟨b, rfl⟩ | ⟨x, hx, h'⟩
    · exact ValO.bool b
    · obtain ⟨t, ht, rfl⟩ := List.mem_map.1 hx
      exact hev _ _ _ _ _ hfr (hts t ht) h'
  | or hts _ =>
    intro fr hd hfr v h
    subst hd
    simp only [step] at h
    rcases junction_val h with ⟨b, rfl⟩ | ⟨x, hx, h'⟩
    · exact ValO.bool b
    · obtain ⟨t, ht, rfl⟩ := List.mem_map.1 hx
      exact hev _ _ _ _ _ hfr (hts t ht) h'
  | choose oc hdf hdw hbs hbw _ _ =>
    intro fr hd hfr v h
    subst hd
    simp only [step] at h
    rcases choose_val _ _ h with h' | ⟨p, hp, h'⟩
    · exact (hev _ _ _ _ _ hfr hdf h').imp (hdw.imp fr)
    · exact (hev _ _ _ _ _ hfr (hbs p hp) h').imp ((hbw p hp).imp fr)
  | listLit oc hts hw _ =>
    intro fr hd hfr v h
    subst hd
    simp only [step, settled, mk] at h
    cases h
    refine ValO.list ?_
    intro e he
    obtain ⟨t, ht, rfl⟩ := List.mem_map.1 he
    exact LazyO.eval hfr (hts t ht) ((hw t ht).imp fr)
  | emptyList =>
    intro fr _ _ v h
    simp only [step, settled, mk] at h
    cases h
    exact ValO.any_list (fun e he => by simp at he) _
  | @map Δ l b body lt ote ot hl hel hlo hbody hlocal _ _ =>
    intro fr hd hfr v h
    subst hd
    simp only [step] at h
    obtain ⟨es, name, hles, _, hk⟩ := listOp_val h
    simp only [settled, mk] at hk
    cases hk
    have hes := (hev _ _ _ _ _ hfr hl hles).elems hel
    have hfs := elementFrames_o (b := b) hfr hlo hes name
    refine ValO.list ?_
    intro e he
    obtain ⟨f, hf, rfl⟩ := List.mem_map.1 he
    obtain ⟨hfo, hfi⟩ := hfs f hf
    exact LazyO.eval hfo (by rw [hfi]; exact hbody) (local_imp hlocal hfi)
  | @fold Δ k l b body zero lt ote ot hl hel hlo hbody hlocal _ _ =>
    intro fr hd hfr v h
    subst hd
    simp only [step] at h
    obtain ⟨es, name, hles, _, hk⟩ := listOp_val h
    have hes := (hev _ _ _ _ _ hfr hl hles).elems hel
    have hfs := elementFrames_o (b := b) hfr hlo hes name
    have hbv : ∀ f ∈ elementFrames fr name b es, ∀ x,
        (ev f body).outcome = .val x → ValO P pr C σ A (oclaim P pr C σ fr ot) x := by
      intro f hf x h'
      obtain ⟨hfo, hfi⟩ := hfs f hf
      exact (hev _ _ _ _ _ hfo (by rw [hfi]; exact hbody) h').imp (local_imp hlocal hfi)
    have hj : ∀ a, (junction a ((elementFrames fr name b es).map (ev · body))).outcome =
        .val v → ValO P pr C σ A (oclaim P pr C σ fr ot) v := by
      intro a h'
      rcases junction_val h' with ⟨bb, rfl⟩ | ⟨x, hx, h''⟩
      · exact ValO.bool bb
      · obtain ⟨f, hf, rfl⟩ := List.mem_map.1 hx
        exact hbv f hf _ h''
    have hs : (strict ((elementFrames fr name b es).map (ev · body))
        (accumulate pr k zero)).outcome = .val v → ValO P pr C σ A (oclaim P pr C σ fr ot) v := by
      intro h'
      obtain ⟨vs, hvs, hf⟩ := strict_val h'
      rcases accumulate_val hflat hf with hfl | hm
      · exact ValO.flat hfl
      · obtain ⟨x, hx, h''⟩ := mem_vals hvs hm
        obtain ⟨f, hf, rfl⟩ := List.mem_map.1 hx
        exact hbv f hf _ h''
    cases k with
    | count =>
      simp only [settled, mk] at hk
      cases hk
      exact ValO.scalar _
    | any => exact hj true hk
    | all => exact hj false hk
    | sum => exact hs hk
    | avg => exact hs hk
    | product => exact hs hk
    | min => exact hs hk
    | max => exact hs hk
  | filter hl _ =>
    intro fr hd hfr v h
    subst hd
    simp only [step] at h
    obtain ⟨es, name, hles, _, hk⟩ := listOp_val h
    obtain ⟨vs, _, hf⟩ := strict_val hk
    obtain ⟨es', rfl, hsub⟩ := filterOutcome_val hf
    exact (hev _ _ _ _ _ hfr hl hles).sub hsub
  | sort hl _ =>
    intro fr hd hfr v h
    subst hd
    simp only [step] at h
    obtain ⟨es, name, hles, _, hk⟩ := listOp_val h
    obtain ⟨vs, _, hf⟩ := strict_val hk
    obtain ⟨es', rfl, hsub⟩ := sortOutcome_val hf
    exact (hev _ _ _ _ _ hfr hl hles).sub hsub
  | top hl _ =>
    intro fr hd hfr v h
    subst hd
    simp only [step] at h
    obtain ⟨vs, hvs, hf⟩ := strict_val h
    obtain ⟨es, c, es', rfl, rfl, hsub⟩ := topOutcome_val hf
    simp only [List.map_cons, List.map_nil, List.cons.injEq] at hvs
    exact (hev _ _ _ _ _ hfr hl hvs.1).sub hsub
  | find hl hel _ =>
    intro fr hd hfr v h
    subst hd
    simp only [step] at h
    obtain ⟨es, name, hles, _, hk⟩ := listOp_val h
    have hes := (hev _ _ _ _ _ hfr hl hles).elems hel
    obtain ⟨p, hp, h'⟩ := findA_val _ hk
    obtain ⟨q, hq, rfl⟩ := List.mem_map.1 hp
    exact force_o hA hev (hes _ (List.of_mem_zip hq).1) h'
  | first hl hel _ =>
    intro fr hd hfr v h
    subst hd
    simp only [step] at h
    obtain ⟨v₀, hv₀, hk⟩ := dep_val h
    cases v₀ with
    | list es =>
      have hes := (hev _ _ _ _ _ hfr hl hv₀).elems hel
      cases es with
      | nil => simp [mk] at hk
      | cons e _ => exact force_o hA hev (hes e List.mem_cons_self) hk
    | _ => exact (bugA_val hk).elim
  | last hl hel _ =>
    intro fr hd hfr v h
    subst hd
    simp only [step] at h
    obtain ⟨v₀, hv₀, hk⟩ := dep_val h
    cases v₀ with
    | list es =>
      have hes := (hev _ _ _ _ _ hfr hl hv₀).elems hel
      simp only at hk
      cases hl' : es.getLast? with
      | none => simp [hl', mk] at hk
      | some e =>
        simp only [hl'] at hk
        exact force_o hA hev (hes e (List.mem_of_getLast? hl')) hk
    | _ => exact (bugA_val hk).elim
  | append hl hr hwl hwr _ _ =>
    intro fr hd hfr v h
    subst hd
    simp only [step] at h
    obtain ⟨vs, hvs, hf⟩ := strict_val h
    obtain ⟨a, b, rfl, rfl⟩ := appendOutcome_val hf
    simp only [List.map_cons, List.map_nil, List.cons.injEq] at hvs
    exact ((hev _ _ _ _ _ hfr hl hvs.1).imp (hwl.imp fr)).append
      ((hev _ _ _ _ _ hfr hr hvs.2.1).imp (hwr.imp fr))
  | litStatic =>
    intro fr _ _ v h
    simp only [step] at h
    obtain ⟨w, hk, hs, _, _⟩ := ownerA_val h
    obtain ⟨q, rfl⟩ := sizedA_val hk
    exact ValO.meas (hs rfl)
  | litSelf =>
    intro fr _ _ v h
    simp only [step] at h
    obtain ⟨w, hk, _, hs, _⟩ := ownerA_val h
    obtain ⟨q, rfl⟩ := sizedA_val hk
    exact ValO.meas (hs rfl)
  | @litTerm Δ n' F u t =>
    intro fr _ _ v h
    simp only [step] at h
    obtain ⟨w, hk, _, _, hs⟩ := ownerA_val h
    obtain ⟨i, rfl, hi⟩ := hs t rfl rfl
    obtain ⟨q, rfl⟩ := sizedA_val hk
    exact ValO.meas ⟨i, rfl, hfix _ _ _ hi⟩
  | conv he _ =>
    intro fr hd hfr v h
    subst hd
    simp only [step] at h
    obtain ⟨v₀, hv₀, hc⟩ := dep_val h
    obtain ⟨q, F', u', w, rfl, hmeas, _⟩ := convA_val hc
    obtain rfl := hmeas rfl
    exact ValO.meas (ValO.meas_inv (hev _ _ _ _ _ hfr he hv₀))
  | @keep Δ op ts k owner tk o htk htko _ =>
    intro fr hd hfr v h
    subst hd
    simp only [step] at h
    obtain ⟨vs, hvs, hf⟩ := strict_val h
    simp only [mopOutcome] at hf
    cases hk : vs[k]? with
    | none => simp [hk] at hf
    | some x =>
      cases x with
      | meas q' F u wk =>
        simp only [hk] at hf
        obtain ⟨q, rfl⟩ := wrapM_val hf
        have h1 := congrArg (·[k]?) hvs
        simp only [List.map_map, List.getElem?_map, htk, hk, Option.map_some] at h1
        exact ValO.meas (ValO.meas_inv (hev _ _ _ _ _ hfr htko (Option.some.inj h1)))
      | _ => simp [hk] at hf
  | loose =>
    intro fr _ _ v h
    simp only [step] at h
    obtain ⟨vs, _, hf⟩ := strict_val h
    simp only [mopOutcome] at hf
    cases hm : measFam vs with
    | none => simp [hm] at hf
    | some F =>
      simp only [hm] at hf
      obtain ⟨q, rfl⟩ := wrapM_val hf
      exact ValO.meas rfl
  | freshStatic =>
    intro fr _ _ v h
    simp only [step] at h
    obtain ⟨w, hk, hs, _, _⟩ := ownerA_val h
    obtain ⟨vs, _, hf⟩ := strict_val hk
    simp only [mopOutcome] at hf
    obtain ⟨q, rfl⟩ := wrapM_val hf
    exact ValO.meas (hs rfl)
  | freshSelf =>
    intro fr _ _ v h
    simp only [step] at h
    obtain ⟨w, hk, _, hs, _⟩ := ownerA_val h
    obtain ⟨vs, _, hf⟩ := strict_val hk
    simp only [mopOutcome] at hf
    obtain ⟨q, rfl⟩ := wrapM_val hf
    exact ValO.meas (hs rfl)
  | @freshTerm Δ op ts F u t =>
    intro fr _ _ v h
    simp only [step] at h
    obtain ⟨w, hk, _, _, hs⟩ := ownerA_val h
    obtain ⟨i, rfl, hi⟩ := hs t rfl rfl
    obtain ⟨vs, _, hf⟩ := strict_val hk
    simp only [mopOutcome] at hf
    obtain ⟨q, rfl⟩ := wrapM_val hf
    exact ValO.meas ⟨i, rfl, hfix _ _ _ hi⟩
  | @mfoldKeep Δ k l b body x zero lt ote o hl hel hlo hbody hlocal _ hzero _ _ _ =>
    intro fr hd hfr v h
    subst hd
    simp only [step] at h
    obtain ⟨es, name, hles, _, hk⟩ := listOp_val h
    have hes := (hev _ _ _ _ _ hfr hl hles).elems hel
    have hfs := elementFrames_o (b := b) hfr hlo hes name
    have hbv : ∀ f ∈ elementFrames fr name b es, ∀ y,
        (ev f body).outcome = .val y →
          ValO P pr C σ A (oclaim P pr C σ fr (.leaf o)) y := by
      intro f hf y h'
      obtain ⟨hfo, hfi⟩ := hfs f hf
      exact (hev _ _ _ _ _ hfo (by rw [hfi]; exact hbody) h').imp
        (local_imp (ot := .leaf o) hlocal hfi)
    split at hk
    · exact hev _ _ _ _ _ hfr (hzero _ rfl) hk
    · exact (bugA_val hk).elim
    · simp [mk] at hk
    · obtain ⟨vs, hvs, hf⟩ := strict_val hk
      rcases mfoldOutcome_val hf with ⟨_, ⟨_, hm⟩ | ⟨q, F, u, w, y, hhead, rfl⟩⟩ | ⟨u', q, F, hres, _⟩
      · obtain ⟨y, hy, h''⟩ := mem_vals hvs hm
        obtain ⟨f, hf, rfl⟩ := List.mem_map.1 hy
        exact hbv f hf _ h''
      · obtain ⟨y', hy, h''⟩ := mem_vals hvs (List.mem_of_mem_head? hhead)
        obtain ⟨f, hf, rfl⟩ := List.mem_map.1 hy
        exact ValO.meas (ValO.meas_inv (hbv f hf _ h''))
      · cases hres
  | @mfoldLoose Δ k l b body u zero hzero _ =>
    intro fr hd hfr v h
    subst hd
    simp only [step] at h
    obtain ⟨es, name, _, _, hk⟩ := listOp_val h
    split at hk
    · exact hev _ _ _ _ _ hfr (hzero _ rfl) hk
    · exact (bugA_val hk).elim
    · simp [mk] at hk
    · obtain ⟨vs, _, hf⟩ := strict_val hk
      rcases mfoldOutcome_val hf with ⟨⟨x, hx⟩, _⟩ | ⟨u', q, F, _, rfl⟩
      · cases hx
      · exact ValO.meas rfl
  | @range Δ a b oa ob o ha hb hwa hwb _ _ =>
    intro fr hd hfr v h
    subst hd
    simp only [step, List.map_cons, List.map_nil] at h
    obtain ⟨qa, Fa, ua, wa, qb, Fb, ub, wb, h₁, h₂, hv⟩ := rangeA_val (pr := pr) h
    have ho₁ := ValO.meas_inv ((hev _ _ _ _ _ hfr ha h₁).imp (hwa.imp fr))
    have ho₂ := ValO.meas_inv ((hev _ _ _ _ _ hfr hb h₂).imp (hwb.imp fr))
    rcases hv with rfl | rfl
    · exact ValO.mrange ho₁ ho₂
    · exact ValO.mrange ho₂ ho₁
  | @rangeEnd Δ op r up o hr _ =>
    intro fr hd hfr v h
    subst hd
    simp only [step, List.map_cons, List.map_nil] at h
    obtain ⟨vs, hvs, hf⟩ := strict_val h
    unfold mopOutcome at hf
    dsimp only at hf
    split at hf
    · rename_i lo hi
      cases hf
      simp only [List.map_cons, List.map_nil, List.cons.injEq, and_true] at hvs
      have hro := hev _ _ _ _ _ hfr hr hvs
      simp only [oclaim] at hro ⊢
      cases hro with
      | mrange hlo hhi =>
        cases up
        · exact ValO.meas hlo
        · exact ValO.meas hhi
    · cases hf

end Step

/-! ## Fuels above the termination bound -/

section Big

variable {P : Program S K} {Q : Cfg} {pr : Prim S K} {C : Ctx S} {σ : Request S}
  {A : OAssign S}

/-- A ranked demand of a term in a ranked frame, of measure below `k`. -/
def DemT (P : Program S K) (Q : Cfg) (k : Nat) (fr : Frame S) (t : Term S) : Prop :=
  ∃ (Γ : RCtx K) (α lam : Nat) (pt : Option Nat) (ρ ℓ : Nat) (ty : Ty K),
    FrameR P Q fr Γ α lam ∧ Bnd P Q α pt Γ ρ t ty ∧ DemOK Q Γ lam pt ℓ t ∧
    Q.meas ρ ℓ (Q.hgt fr.inst.path) t.size < k

/-- A ranked read of a field of a ranked instance in its own frame, of measure below `k`. -/
def DemR (P : Program S K) (Q : Cfg) (k : Nat) (fr : Frame S) (t : Term S) : Prop :=
  ∃ (i : Inst S) (ℓ η lam : Nat) (dd : Def S K) (f : String) (ρ : Nat) (ty : Ty K),
    fr = instFrame i dd ∧ InstR P Q i ℓ η lam ∧ P.defs[i.def_]? = some dd ∧
    fieldTerm dd f i.def_ = some t ∧ Bnd P Q 0 none [] (ρ + 1) t ty ∧
    Q.meas ρ ℓ η (Q.W - 1) < k

/-- `eval n` on the ranked demands of measure below `k`, and `bug` elsewhere: what a step
of a demand of measure `k` reads (`step_good`). -/
noncomputable def restrictEv (P : Program S K) (Q : Cfg) (pr : Prim S K) (C : Ctx S)
    (σ : Request S) (k n : Nat) (fr : Frame S) (t : Term S) : Analysis S :=
  open Classical in
  if DemT P Q k fr t ∨ DemR P Q k fr t then eval P pr C σ n fr t else bugA

theorem restrictEv_eq {k n : Nat} {fr : Frame S} {t : Term S}
    (h : DemT P Q k fr t ∨ DemR P Q k fr t) :
    restrictEv P Q pr C σ k n fr t = eval P pr C σ n fr t := by
  unfold restrictEv
  exact ite_eq_left_of_eq_true _ _ (eq_true h)

theorem restrictEv_val {k n : Nat} {fr : Frame S} {t : Term S} {v : Value S}
    (h : (restrictEv P Q pr C σ k n fr t).outcome = .val v) :
    (DemT P Q k fr t ∨ DemR P Q k fr t) ∧ (eval P pr C σ n fr t).outcome = .val v := by
  by_cases hd : DemT P Q k fr t ∨ DemR P Q k fr t
  · rw [restrictEv_eq hd] at h
    exact ⟨hd, h⟩
  · unfold restrictEv at h
    rw [ite_eq_right_of_eq_false _ _ (eq_false hd)] at h
    exact (bugA_val h).elim

/-- Fuel `n` and the restricted evaluator agree below `k`. -/
theorem goodEv_restrict (hR : Ranked P Q) (hflat : PrimFlat pr)
    (hσ : ∀ k m, σ k = some (.rows m) → k.length ≤ Q.L) {k n : Nat} (hkn : k ≤ n) :
    GoodEv P Q pr C σ k n (restrictEv P Q pr C σ k n) := by
  refine ⟨?_, ?_, hkn⟩
  · intro fr Γ α lam pt ρ ℓ t ty hfr ht hd hlt
    rw [restrictEv_eq (Or.inl ⟨Γ, α, lam, pt, ρ, ℓ, ty, hfr, ht, hd, hlt⟩)]
    exact (eval_good P Q pr C hR hflat σ hσ _).1 fr Γ α lam pt ρ ℓ t ty hfr ht hd rfl n n
      (by omega) (by omega)
  · intro i ℓ η lam dd f ft ρ ty hi hd hf hb hlt
    rw [restrictEv_eq (Or.inr ⟨i, ℓ, η, lam, dd, f, ρ, ty, rfl, hi, hd, hf, hb, hlt⟩)]
    exact (eval_good P Q pr C hR hflat σ hσ _).2 i ℓ η lam dd f ft ρ ty hi hd hf hb rfl n n
      (by omega) (by omega)

/-- A value above a demand's measure is the demand's fixed value. -/
theorem fix_of_good {fr : Frame S} {t : Term S} {i : Inst S} {c n : Nat} {ty : Ty K}
    (hg : ∀ n m, c < n → c < m → Agree P Q c ty (eval P pr C σ n fr t) (eval P pr C σ m fr t))
    (hn : c < n) (h : (eval P pr C σ n fr t).outcome = .val (.inst i)) : Fix P pr C σ fr t i :=
  ⟨n, fun m hm => by rw [← (hg n m hn (by omega)).1]; exact h⟩

/-- An instance value of a ranked term above its measure is fixed, as a path: the record of
a projection is a ranked term of smaller measure, and its field a ranked read. -/
theorem ranked_pathFix (hR : Ranked P Q) (hflat : PrimFlat pr)
    (hσ : ∀ k m, σ k = some (.rows m) → k.length ≤ Q.L) :
    ∀ s (fr : Frame S) (Γ : RCtx K) (α lam : Nat) (pt : Option Nat) (ρ ℓ : Nat) (t : Term S)
      (ty : Ty K), t.size = s → FrameR P Q fr Γ α lam → Bnd P Q α pt Γ ρ t ty →
      DemOK Q Γ lam pt ℓ t → ∀ n, Q.meas ρ ℓ (Q.hgt fr.inst.path) t.size < n → ∀ i,
        (eval P pr C σ n fr t).outcome = .val (.inst i) → PathFix P pr C σ fr t i := by
  intro s
  induction s using Nat.strongRecOn with
  | ind s ih =>
  intro fr Γ α lam pt ρ ℓ t ty hs hfr ht hd n hn i h
  have hgood := (eval_good P Q pr C hR hflat σ hσ _).1 fr Γ α lam pt ρ ℓ t ty hfr ht hd rfl
  by_cases hp : ∃ r f, t = .project r f
  · obtain ⟨r, f, rfl⟩ := hp
    obtain ⟨hdW, hdl, hdp⟩ := hd
    have hsz : r.size < (Term.project r f).size := by simp only [Term.size]; omega
    have hmr := meas_size Q (ρ := ρ) (ℓ := ℓ) (η := Q.hgt fr.inst.path) hsz
    obtain ⟨n', rfl⟩ : ∃ n', n = n' + 1 := ⟨n - 1, by omega⟩
    have h' := h
    simp only [eval, step] at h'
    obtain ⟨v₀, hv₀, hk⟩ := dep_val h'
    cases v₀ with
    | inst i₀ =>
      simp only at hk
      cases hdd : P.defs[i₀.def_]? with
      | none => rw [hdd] at hk; exact (bugA_val hk).elim
      | some dd =>
        rw [hdd] at hk
        simp only at hk
        cases hft : fieldTerm dd f i₀.def_ with
        | none => rw [hft] at hk; exact (bugA_val hk).elim
        | some ft =>
          rw [hft] at hk
          cases ht with
          | @project _ _ _ _ _ _ ds _ hr hfield =>
            have hrg := (eval_good P Q pr C hR hflat σ hσ _).1 fr Γ α lam pt ρ ℓ r _ hfr hr
              ⟨by omega, hdl, hdp⟩ rfl
            have ho := (hrg n' n' (by omega) (by omega)).2
            rw [hv₀] at ho
            obtain ⟨⟨ℓ', η', lam', hi'⟩, hm⟩ := ValR.inst_elim ho
            have hb := hfield _ hm dd ft hdd hft
            obtain ⟨ρ', rfl⟩ : ∃ ρ', ρ = ρ' + 1 := ⟨ρ - 1, by have := read_pos hft hb; omega⟩
            have hlt := meas_rank Q (ρ' := ρ') (ρ := ρ' + 1) (ℓ := ℓ) (η := Q.hgt fr.inst.path)
              (s := (Term.project r f).size) (s' := Q.W - 1) (Nat.lt_succ_self ρ') hi'.lev hi'.eta
              (by omega)
            have hfg := (eval_good P Q pr C hR hflat σ hσ _).2 i₀ ℓ' η' lam' dd f ft ρ' _ hi' hdd
              hft hb rfl
            exact PathFix.proj (ih r.size (by omega) fr Γ α lam pt (ρ' + 1) ℓ r _ rfl hfr hr
              ⟨by omega, hdl, hdp⟩ n' (by omega) i₀ hv₀) hdd hft (fix_of_good hfg (by omega) hk)
          | @projectRow _ _ _ _ b _ ρb ds _ hb hlt hfield =>
            have hbt : Bnd P Q α pt Γ ρ (.bound b : Term S) (.inst ds) := Bnd.bound hb hlt
            have hrg := (eval_good P Q pr C hR hflat σ hσ _).1 fr Γ α lam pt ρ ℓ (.bound b) _ hfr
              hbt ⟨by simp only [Term.size] at hdW ⊢; omega, hdl, hdp⟩ rfl
            have hrec : PathFix P pr C σ fr (.bound b) i₀ :=
              PathFix.fix (fun _ _ h => by cases h) (fix_of_good hrg (by omega) hv₀)
            obtain ⟨n'', rfl⟩ : ∃ n'', n' = n'' + 1 := ⟨n' - 1, by omega⟩
            have hv₁ : (step P pr C σ (eval P pr C σ n'') fr (.bound b)).outcome =
                .val (.inst i₀) := hv₀
            simp only [step] at hv₁
            split at hv₁
            · rename_i e he
              have hrr := hfr.rows b ρb _ e hb he
              generalize hT : (Ty.inst ds : Ty K) = T at hrr
              cases hrr with
              | @mk _ rw ds' lr hm hrw hhl =>
              cases hT
              have hi₀ : rw = i₀ := by
                simp only [force, mk, Outcome.isVal, ite_true, Outcome.val.injEq,
                  Value.inst.injEq] at hv₁
                exact hv₁
              subst hi₀
              have hb' := hfield _ hm dd ft hdd hft
              have h1 := meas_hgt Q (ρ := ρ) (ℓ := ℓ)
                (s := (Term.project (.bound b : Term S) f).size) (s' := Q.W - 1) hhl (by omega)
              have h2 := meas_mono Q (Nat.le_refl ρ) (Nat.zero_le ℓ) (Nat.le_refl (Q.hgt rw.path))
                (Nat.le_refl (Q.W - 1))
              have hfg := (eval_good P Q pr C hR hflat σ hσ _).2 rw 0 (Q.hgt rw.path) lr dd f ft ρ _
                hrw hdd hft hb' rfl
              exact PathFix.proj hrec hdd hft (fix_of_good hfg (by omega) hk)
            · exact (bugA_val hv₁).elim
          | @pass _ _ _ g R _ _ hp hlt hfield =>
            have hpt := hdp g rfl
            have himpl : implTy P g = some (.inst [R]) := by
              obtain ⟨_, hn⟩ := passOf_root hp
              simp [implTy, hn]
            have hbt : Bnd P Q α (some g) Γ ρ (.implicit g : Term S) (.inst [R]) :=
              Bnd.implicit himpl hlt
            have hrg := (eval_good P Q pr C hR hflat σ hσ _).1 fr Γ α lam (some g) ρ ℓ
              (.implicit g) _ hfr hbt ⟨by simp only [Term.size] at hdW ⊢; omega, hdl, hdp⟩ rfl
            have hrec : PathFix P pr C σ fr (.implicit g) i₀ :=
              PathFix.fix (fun _ _ h => by cases h) (fix_of_good hrg (by omega) hv₀)
            have h2 : 2 ≤ Q.meas ρ ℓ (Q.hgt fr.inst.path)
                (Term.project (.implicit g : Term S) f).size := by
              show 2 ≤ Q.meas ρ ℓ (Q.hgt fr.inst.path) 2
              unfold Cfg.meas; omega
            obtain ⟨n'', rfl⟩ : ∃ n'', n' = n'' + 2 := ⟨n' - 2, by omega⟩
            have hv₁ : (step P pr C σ (eval P pr C σ (n'' + 1)) fr (.implicit g)).outcome =
                .val (.inst i₀) := hv₀
            simp only [step] at hv₁
            split at hv₁
            · rename_i e he
              obtain ⟨Z, ℓZ, lZ, hZe, hZ, hZd, hℓZ⟩ := ptb_force hR hfr hp he hpt n''
              rw [hZe] at hv₁
              have hi₀ : Z = i₀ := by
                simp only [settled, mk, Outcome.isVal, ite_true, Outcome.val.injEq,
                  Value.inst.injEq] at hv₁
                exact hv₁
              subst hi₀
              have hdd' := hdd
              have hft' := hft
              rw [hZd] at hdd' hft'
              have hb' := hfield dd ft hdd' hft'
              have h1 := meas_lev Q (ρ := ρ) (η := Q.hgt fr.inst.path)
                (s := (Term.project (.implicit g : Term S) f).size) (η' := Q.L + 1) (s' := Q.W - 1)
                hℓZ (by omega) (by omega)
              have hfg := (eval_good P Q pr C hR hflat σ hσ _).2 Z ℓZ (Q.L + 1) lZ dd f ft ρ _ hZ
                hdd hft hb' rfl
              exact PathFix.proj hrec hdd hft (fix_of_good hfg (by omega) hk)
            · exact (bugA_val hv₁).elim
    | _ => exact (bugA_val hk).elim
  · exact PathFix.fix (fun r f he => hp ⟨r, f, he⟩) (fix_of_good hgood hn h)

/-- The restricted evaluator's instance values are fixed. -/
theorem evFix_restrict (hR : Ranked P Q) (hflat : PrimFlat pr)
    (hσ : ∀ k m, σ k = some (.rows m) → k.length ≤ Q.L) {k n : Nat} (hkn : k ≤ n) :
    EvFix P pr C σ (restrictEv P Q pr C σ k n) := by
  intro fr t i h
  obtain ⟨hd, h⟩ := restrictEv_val h
  rcases hd with ⟨Γ, α, lam, pt, ρ, ℓ, ty, hfr, ht, hdm, hlt⟩ |
    ⟨i₀, ℓ, η, lam, dd, f, ρ, ty, rfl, hi, hdd, hft, hb, hlt⟩
  · exact ranked_pathFix hR hflat hσ _ fr Γ α lam pt ρ ℓ t ty rfl hfr ht hdm n (by omega) i h
  · exact PathFix.fix (fieldTerm_not_project hft) (fix_of_good
      ((eval_good P Q pr C hR hflat σ hσ _).2 i₀ ℓ η lam dd f t ρ ty hi hdd hft hb rfl)
      (by omega) h)

/-- Origin soundness above the termination bound, by induction on the measure: a ranked
term, or a ranked read, in a frame that keeps the claims, evaluated at a fuel above its
measure, has a value that satisfies the claim of its origin. -/
theorem big_o (hR : Ranked P Q) (hflat : PrimFlat pr)
    (hσ : ∀ k m, σ k = some (.rows m) → k.length ≤ Q.L) (hA : OrigOK P C A) : ∀ k,
    (∀ (fr : Frame S) (Γ : RCtx K) (α lam : Nat) (pt : Option Nat) (ρ ℓ : Nat) (t : Term S)
      (ty : Ty K), FrameR P Q fr Γ α lam → Bnd P Q α pt Γ ρ t ty → DemOK Q Γ lam pt ℓ t →
      Q.meas ρ ℓ (Q.hgt fr.inst.path) t.size = k → ∀ n, k < n → ∀ Δ ot v,
      FrameO P pr C σ A fr Δ → Og P A fr.inst.def_ Δ t ot →
      (eval P pr C σ n fr t).outcome = .val v → ValO P pr C σ A (oclaim P pr C σ fr ot) v) ∧
    (∀ (i : Inst S) (ℓ η lam : Nat) (dd : Def S K) (f : String) (ft : Term S) (ρ : Nat)
      (ty : Ty K), InstR P Q i ℓ η lam → P.defs[i.def_]? = some dd →
      fieldTerm dd f i.def_ = some ft → Bnd P Q 0 none [] (ρ + 1) ft ty →
      Q.meas ρ ℓ η (Q.W - 1) = k → ∀ n, k < n → ∀ Δ ot v,
      FrameO P pr C σ A (instFrame i dd) Δ → Og P A i.def_ Δ ft ot →
      (eval P pr C σ n (instFrame i dd) ft).outcome = .val v →
        ValO P pr C σ A (oclaim P pr C σ (instFrame i dd) ot) v) := by
  intro k
  induction k using Nat.strongRecOn with
  | ind k ih =>
    have hev : ∀ n, k ≤ n → EvO P pr C σ A (restrictEv P Q pr C σ k n) := by
      intro n hn fr Δ t ot v hfo ho h
      obtain ⟨hd, h⟩ := restrictEv_val h
      rcases hd with ⟨Γ, α, lam, pt, ρ, ℓ, ty, hfr, ht, hdm, hlt⟩ |
        ⟨i₀, ℓ, η, lam, dd, f, ρ, ty, rfl, hi, hdd, hft, hb, hlt⟩
      · exact (ih _ hlt).1 fr Γ α lam pt ρ ℓ t ty hfr ht hdm rfl n (by omega) Δ ot v hfo ho h
      · exact (ih _ hlt).2 i₀ ℓ η lam dd f t ρ ty hi hdd hft hb rfl n (by omega) Δ ot v hfo ho h
    refine ⟨?_, ?_⟩
    · intro fr Γ α lam pt ρ ℓ t ty hfr ht hd hk n hn Δ ot v hfo ho h
      subst hk
      obtain ⟨n, rfl⟩ : ∃ n', n = n' + 1 := ⟨n - 1, by omega⟩
      have heq := (step_good (C := C) hR hflat hσ hfr ht hd
        (goodEv_restrict (k := Q.meas ρ ℓ (Q.hgt fr.inst.path) t.size) (n := n) hR hflat hσ
          (by omega))).1
      change (step P pr C σ (eval P pr C σ n) fr t).outcome = .val v at h
      rw [heq] at h
      exact step_o hA hflat (hev n (by omega))
        (evFix_restrict (k := Q.meas ρ ℓ (Q.hgt fr.inst.path) t.size) hR hflat hσ (by omega))
        _ _ _ _ ho fr rfl hfo v h
    · intro i ℓ η lam dd f ft ρ ty hi hd hf hb hk n hn Δ ot v hfo ho h
      subst hk
      obtain ⟨n, rfl⟩ : ∃ n', n = n' + 1 := ⟨n - 1, by omega⟩
      have heq := (read_good (C := C) (pr := pr) hR hσ hi hd hf hb
        (goodEv_restrict (k := Q.meas ρ ℓ η (Q.W - 1)) (n := n) hR hflat hσ (by omega))).1
      change (step P pr C σ (eval P pr C σ n) (instFrame i dd) ft).outcome = .val v at h
      rw [heq] at h
      exact step_o hA hflat (hev n (by omega))
        (evFix_restrict (k := Q.meas ρ ℓ η (Q.W - 1)) hR hflat hσ (by omega))
        _ _ _ _ ho (instFrame i dd) rfl hfo v h

end Big

/-! ## Origin soundness -/

section Main

variable {P : Program S K} {Q : Cfg} {pr : Prim S K} {C : Ctx S} {σ : Request S}
  {A : OAssign S}

/-- Origin soundness (`CORE.md` 12, theorem 6). In a ranked program whose origins are judged
(`OrigOK`), with primitives that return booleans and scalars, under every request whose rows
lie at most `L` segments deep: a ranked term of origin `o`, in a ranked frame that keeps the
claims of origins (`FrameO`), evaluated at any fuel at or above its termination bound
`B = meas + 1` (`termination`), has as a measure value an owner that `o` allows: none for
`·`, the frame's instance for `one(self)`, and for `one(π)` the instance `π` is fixed at, as a
path (`PathFix`). -/
theorem origin_soundness (hR : Ranked P Q) (hflat : PrimFlat pr)
    (hσ : ∀ k m, σ k = some (.rows m) → k.length ≤ Q.L) (hA : OrigOK P C A)
    {fr : Frame S} {Γ : RCtx K} {α lam : Nat} {pt : Option Nat} {ρ ℓ : Nat} {t : Term S}
    {ty : Ty K} (hfr : FrameR P Q fr Γ α lam) (ht : Bnd P Q α pt Γ ρ t ty)
    (hd : DemOK Q Γ lam pt ℓ t) {Δ : List (Nat × OTy S)} {o : Orig S}
    (hfo : FrameO P pr C σ A fr Δ) (ho : Og P A fr.inst.def_ Δ t (.leaf o)) {n : Nat}
    (hn : Q.meas ρ ℓ (Q.hgt fr.inst.path) t.size + 1 ≤ n) {q : S} {F u : Nat}
    {w : Option (Inst S)} (hv : (eval P pr C σ n fr t).outcome = .val (.meas q F u w)) :
    OwnOK P pr C σ fr o w :=
  ValO.meas_inv ((big_o hR hflat hσ hA _).1 fr Γ α lam pt ρ ℓ t ty hfr ht hd rfl n (by omega)
    Δ _ _ hfo ho hv)

theorem origin_self (hR : Ranked P Q) (hflat : PrimFlat pr)
    (hσ : ∀ k m, σ k = some (.rows m) → k.length ≤ Q.L) (hA : OrigOK P C A)
    {fr : Frame S} {Γ : RCtx K} {α lam : Nat} {pt : Option Nat} {ρ ℓ : Nat} {t : Term S}
    {ty : Ty K} (hfr : FrameR P Q fr Γ α lam) (ht : Bnd P Q α pt Γ ρ t ty)
    (hd : DemOK Q Γ lam pt ℓ t) {Δ : List (Nat × OTy S)} (hfo : FrameO P pr C σ A fr Δ)
    (ho : Og P A fr.inst.def_ Δ t (.leaf (.one .self))) {n : Nat}
    (hn : Q.meas ρ ℓ (Q.hgt fr.inst.path) t.size + 1 ≤ n) {q : S} {F u : Nat}
    {w : Option (Inst S)} (hv : (eval P pr C σ n fr t).outcome = .val (.meas q F u w)) :
    w = some fr.inst :=
  origin_soundness hR hflat hσ hA hfr ht hd hfo ho hn hv

theorem origin_dot (hR : Ranked P Q) (hflat : PrimFlat pr)
    (hσ : ∀ k m, σ k = some (.rows m) → k.length ≤ Q.L) (hA : OrigOK P C A)
    {fr : Frame S} {Γ : RCtx K} {α lam : Nat} {pt : Option Nat} {ρ ℓ : Nat} {t : Term S}
    {ty : Ty K} (hfr : FrameR P Q fr Γ α lam) (ht : Bnd P Q α pt Γ ρ t ty)
    (hd : DemOK Q Γ lam pt ℓ t) {Δ : List (Nat × OTy S)} (hfo : FrameO P pr C σ A fr Δ)
    (ho : Og P A fr.inst.def_ Δ t (.leaf .dot)) {n : Nat}
    (hn : Q.meas ρ ℓ (Q.hgt fr.inst.path) t.size + 1 ≤ n) {q : S} {F u : Nat}
    {w : Option (Inst S)} (hv : (eval P pr C σ n fr t).outcome = .val (.meas q F u w)) :
    w = none :=
  origin_soundness hR hflat hσ hA hfr ht hd hfo ho hn hv

/-- A value of origin `several` has no owner (`CORE.md` 3.3, 6.3: values of several origins
are combined in a literal unit, without an owner). -/
theorem origin_several (hR : Ranked P Q) (hflat : PrimFlat pr)
    (hσ : ∀ k m, σ k = some (.rows m) → k.length ≤ Q.L) (hA : OrigOK P C A)
    {fr : Frame S} {Γ : RCtx K} {α lam : Nat} {pt : Option Nat} {ρ ℓ : Nat} {t : Term S}
    {ty : Ty K} (hfr : FrameR P Q fr Γ α lam) (ht : Bnd P Q α pt Γ ρ t ty)
    (hd : DemOK Q Γ lam pt ℓ t) {Δ : List (Nat × OTy S)} (hfo : FrameO P pr C σ A fr Δ)
    (ho : Og P A fr.inst.def_ Δ t (.leaf .several)) {n : Nat}
    (hn : Q.meas ρ ℓ (Q.hgt fr.inst.path) t.size + 1 ≤ n) {q : S} {F u : Nat}
    {w : Option (Inst S)} (hv : (eval P pr C σ n fr t).outcome = .val (.meas q F u w)) :
    w = none :=
  origin_soundness hR hflat hσ hA hfr ht hd hfo ho hn hv

/-- A ranked term fixed at an instance evaluates to it at every fuel at or above its
termination bound. -/
theorem PathFix.at_bound (hR : Ranked P Q) (hflat : PrimFlat pr)
    (hσ : ∀ k m, σ k = some (.rows m) → k.length ≤ Q.L) {fr : Frame S} {Γ : RCtx K}
    {α lam : Nat} {pt : Option Nat} {ρ ℓ : Nat} {π : Term S} {ty : Ty K}
    (hfr : FrameR P Q fr Γ α lam) (hπ : Bnd P Q α pt Γ ρ π ty) (hd : DemOK Q Γ lam pt ℓ π)
    {i : Inst S} (h : PathFix P pr C σ fr π i) :
    ∀ m, Q.meas ρ ℓ (Q.hgt fr.inst.path) π.size + 1 ≤ m →
      (eval P pr C σ m fr π).outcome = .val (.inst i) := by
  intro m hm
  obtain ⟨m₀, hm₀⟩ := h.toFix
  have h₁ := (termination P Q pr C hR hflat σ hσ hfr hπ hd m hm).1
  have h₂ := (termination P Q pr C hR hflat σ hσ hfr hπ hd (max m m₀) (by omega)).1
  rw [h₁, ← h₂]
  exact hm₀ _ (by omega)

/-- Origin soundness for `one(π)`: the owner is exactly the instance `π` evaluates to in
the same frame, at every fuel at or above the bounds of the term and of `π`. -/
theorem origin_term (hR : Ranked P Q) (hflat : PrimFlat pr)
    (hσ : ∀ k m, σ k = some (.rows m) → k.length ≤ Q.L) (hA : OrigOK P C A)
    {fr : Frame S} {Γ : RCtx K} {α lam : Nat} {pt : Option Nat} {ρ ℓ : Nat} {t : Term S}
    {ty : Ty K} (hfr : FrameR P Q fr Γ α lam) (ht : Bnd P Q α pt Γ ρ t ty)
    (hd : DemOK Q Γ lam pt ℓ t) {Γ' : RCtx K} {α' lam' : Nat} {pt' : Option Nat} {ρ' ℓ' : Nat}
    {π : Term S} {ty' : Ty K} (hfr' : FrameR P Q fr Γ' α' lam') (hπ : Bnd P Q α' pt' Γ' ρ' π ty')
    (hd' : DemOK Q Γ' lam' pt' ℓ' π) {Δ : List (Nat × OTy S)} (hfo : FrameO P pr C σ A fr Δ)
    (ho : Og P A fr.inst.def_ Δ t (.leaf (.one (.term π)))) {n : Nat}
    (hn : Q.meas ρ ℓ (Q.hgt fr.inst.path) t.size + 1 ≤ n) {q : S} {F u : Nat}
    {w : Option (Inst S)} (hv : (eval P pr C σ n fr t).outcome = .val (.meas q F u w)) :
    ∃ i, w = some i ∧ ∀ m, Q.meas ρ' ℓ' (Q.hgt fr.inst.path) π.size + 1 ≤ m →
      (eval P pr C σ m fr π).outcome = .val (.inst i) := by
  obtain ⟨i, hw, hi⟩ := origin_soundness hR hflat hσ hA hfr ht hd hfo ho hn hv
  exact ⟨i, hw, hi.at_bound hR hflat hσ hfr' hπ hd'⟩

/-- Origin soundness for ranges of measures: both ends of a range value of a ranked term of
origin `o` have an owner `o` allows, at every fuel at or above the term's bound. -/
theorem origin_soundness_range (hR : Ranked P Q) (hflat : PrimFlat pr)
    (hσ : ∀ k m, σ k = some (.rows m) → k.length ≤ Q.L) (hA : OrigOK P C A)
    {fr : Frame S} {Γ : RCtx K} {α lam : Nat} {pt : Option Nat} {ρ ℓ : Nat} {t : Term S}
    {ty : Ty K} (hfr : FrameR P Q fr Γ α lam) (ht : Bnd P Q α pt Γ ρ t ty)
    (hd : DemOK Q Γ lam pt ℓ t) {Δ : List (Nat × OTy S)} {o : Orig S}
    (hfo : FrameO P pr C σ A fr Δ) (ho : Og P A fr.inst.def_ Δ t (.leaf o)) {n : Nat}
    (hn : Q.meas ρ ℓ (Q.hgt fr.inst.path) t.size + 1 ≤ n) {lo hi : Value S}
    (hv : (eval P pr C σ n fr t).outcome = .val (.mrange lo hi)) :
    ∃ qlo Flo ulo wlo qhi Fhi uhi whi, lo = .meas qlo Flo ulo wlo ∧ hi = .meas qhi Fhi uhi whi ∧
      OwnOK P pr C σ fr o wlo ∧ OwnOK P pr C σ fr o whi := by
  have h := (big_o hR hflat hσ hA _).1 fr Γ α lam pt ρ ℓ t ty hfr ht hd rfl n (by omega)
    Δ _ _ hfo ho hv
  simp only [oclaim] at h
  cases h with
  | mrange hlo hhi => exact ⟨_, _, _, _, _, _, _, _, rfl, rfl, hlo, hhi⟩

/-- The root's frame keeps the claims. -/
theorem rootFrame_o (hA : OrigOK P C A) {dd : Def S K} (hdd : P.defs[C.root]? = some dd) :
    FrameO P pr C σ A (instFrame (rootInst P pr C) dd) [] :=
  instFrame_o hA (rootProvider_o hA).inst' hdd

/-- Origin soundness for the root's results (`evaluate`), at every fuel above the result's
termination bound. -/
theorem origin_root (hR : Ranked P Q) (hflat : PrimFlat pr)
    (hσ : ∀ k m, σ k = some (.rows m) → k.length ≤ Q.L) (hA : OrigOK P C A) {dd : Def S K}
    {i : Nat} {r : ResultDecl S K} {o : Orig S} (hdd : P.defs[C.root]? = some dd)
    (hr : dd.results[i]? = some r) (ho : A.res C.root i = .leaf o) {n : Nat}
    (hn : Q.meas (Q.rank (.result C.root i)) 0 (Q.hgt []) r.body.size + 1 ≤ n) {q : S}
    {F u : Nat} {w : Option (Inst S)}
    (hv : (eval P pr C σ n (instFrame (rootInst P pr C) dd) r.body).outcome =
      .val (.meas q F u w)) :
    OwnOK P pr C σ (instFrame (rootInst P pr C) dd) o w := by
  obtain ⟨hb, hs⟩ := hR.results C.root dd i r hdd hr
  exact origin_soundness hR hflat hσ hA (rootFrame_R P Q pr C hR hdd) hb
    ⟨by simp; omega, by unfold Cfg.lev; omega, fun _ h => by cases h⟩ (rootFrame_o hA hdd)
    (ho ▸ hA.results _ dd i r hdd hr) hn hv

/-- A measure operation that keeps operand `k`, at a fuel `n + 1` above its bound: its
operands evaluate at `n`, the result has operand `k`'s family, unit and owner, and every
operand's owner is one that its origin `o` allows. -/
theorem keep_owner (hR : Ranked P Q) (hflat : PrimFlat pr)
    (hσ : ∀ k m, σ k = some (.rows m) → k.length ≤ Q.L) (hA : OrigOK P C A)
    {fr : Frame S} {Γ : RCtx K} {α lam : Nat} {pt : Option Nat} {ρ ℓ : Nat} {op : Op}
    {ts : List (Term S)} {k : Nat} {owner : Option (Term S)} {ty : Ty K}
    (hfr : FrameR P Q fr Γ α lam) (ht : Bnd P Q α pt Γ ρ (.mop op ts (.keep k) owner) ty)
    (hd : DemOK Q Γ lam pt ℓ (.mop op ts (.keep k) owner)) {Δ : List (Nat × OTy S)}
    {o : Orig S} (hfo : FrameO P pr C σ A fr Δ)
    (hts : ∀ t ∈ ts, Og P A fr.inst.def_ Δ t (.leaf o)) {n : Nat}
    (hn : Q.meas ρ ℓ (Q.hgt fr.inst.path) (Term.mop op ts (.keep k) owner).size ≤ n) {q : S}
    {F u : Nat} {w : Option (Inst S)}
    (hv : (eval P pr C σ (n + 1) fr (.mop op ts (.keep k) owner)).outcome =
      .val (.meas q F u w)) :
    ∃ vs : List (Value S), (ts.map (eval P pr C σ n fr)).map Analysis.outcome = vs.map Outcome.val ∧
      (∃ q', vs[k]? = some (.meas q' F u w)) ∧
      ∀ q' F' u' w', Value.meas q' F' u' w' ∈ vs → OwnOK P pr C σ fr o w' := by
  obtain ⟨hdW, hdl, hdp⟩ := hd
  simp only [eval, step] at hv
  obtain ⟨vs, hvs, hf⟩ := strict_val hv
  refine ⟨vs, hvs, ?_, ?_⟩
  · simp only [mopOutcome] at hf
    cases hk : vs[k]? with
    | none => simp [hk] at hf
    | some x =>
      cases x with
      | meas q' F' u' wk =>
        simp only [hk] at hf
        obtain ⟨q'', h'⟩ := wrapM_val hf
        cases h'
        exact ⟨q', rfl⟩
      | _ => simp [hk] at hf
  · intro q' F' u' w' hm
    obtain ⟨x, hx, h'⟩ := mem_vals hvs hm
    obtain ⟨t, htm, rfl⟩ := List.mem_map.1 hx
    cases ht with
    | @mop _ _ _ _ _ _ _ _ _ _ tys hops _ =>
      have := Term.sizeL_le htm
      have hsz : t.size < (Term.mop op ts (.keep k) owner).size := by
        simp only [Term.size]; omega
      exact origin_soundness hR hflat hσ hA hfr (hops t htm) ⟨by omega, hdl, hdp⟩ hfo
        (hts t htm) (by have := meas_size Q (ρ := ρ) (ℓ := ℓ) (η := Q.hgt fr.inst.path) hsz; omega)
        h'

/-- The keep-owner corollary for `one(π)`: a sum (or any measure operation) kept as
`keep k` over operands of one origin `one(π)` keeps the owner all operands share, the
instance `π` is fixed at. -/
theorem keep_owner_term (hR : Ranked P Q) (hflat : PrimFlat pr)
    (hσ : ∀ k m, σ k = some (.rows m) → k.length ≤ Q.L) (hA : OrigOK P C A)
    {fr : Frame S} {Γ : RCtx K} {α lam : Nat} {pt : Option Nat} {ρ ℓ : Nat} {op : Op}
    {ts : List (Term S)} {k : Nat} {owner : Option (Term S)} {ty : Ty K}
    (hfr : FrameR P Q fr Γ α lam) (ht : Bnd P Q α pt Γ ρ (.mop op ts (.keep k) owner) ty)
    (hd : DemOK Q Γ lam pt ℓ (.mop op ts (.keep k) owner)) {Δ : List (Nat × OTy S)}
    {π : Term S} (hfo : FrameO P pr C σ A fr Δ)
    (hts : ∀ t ∈ ts, Og P A fr.inst.def_ Δ t (.leaf (.one (.term π)))) {n : Nat}
    (hn : Q.meas ρ ℓ (Q.hgt fr.inst.path) (Term.mop op ts (.keep k) owner).size ≤ n) {q : S}
    {F u : Nat} {w : Option (Inst S)}
    (hv : (eval P pr C σ (n + 1) fr (.mop op ts (.keep k) owner)).outcome =
      .val (.meas q F u w)) :
    ∃ i, w = some i ∧ PathFix P pr C σ fr π i ∧
      ∃ vs : List (Value S), (ts.map (eval P pr C σ n fr)).map Analysis.outcome = vs.map Outcome.val ∧
        ∀ q' F' u' w', Value.meas q' F' u' w' ∈ vs → w' = w := by
  obtain ⟨vs, hvs, ⟨q', hk⟩, hown⟩ := keep_owner hR hflat hσ hA hfr ht hd hfo hts hn hv
  obtain ⟨i, hw, hi⟩ := hown _ _ _ _ (List.mem_of_getElem? hk)
  refine ⟨i, hw, hi, vs, hvs, fun q₁ F₁ u₁ w₁ hm => ?_⟩
  obtain ⟨j, hw₁, hj⟩ := hown _ _ _ _ hm
  rw [hw₁, hw, PathFix.unique hj hi]

/-- The keep-owner corollary for `one(self)`: the owner all operands share is the frame's
instance. -/
theorem keep_owner_self (hR : Ranked P Q) (hflat : PrimFlat pr)
    (hσ : ∀ k m, σ k = some (.rows m) → k.length ≤ Q.L) (hA : OrigOK P C A)
    {fr : Frame S} {Γ : RCtx K} {α lam : Nat} {pt : Option Nat} {ρ ℓ : Nat} {op : Op}
    {ts : List (Term S)} {k : Nat} {owner : Option (Term S)} {ty : Ty K}
    (hfr : FrameR P Q fr Γ α lam) (ht : Bnd P Q α pt Γ ρ (.mop op ts (.keep k) owner) ty)
    (hd : DemOK Q Γ lam pt ℓ (.mop op ts (.keep k) owner)) {Δ : List (Nat × OTy S)}
    (hfo : FrameO P pr C σ A fr Δ)
    (hts : ∀ t ∈ ts, Og P A fr.inst.def_ Δ t (.leaf (.one .self))) {n : Nat}
    (hn : Q.meas ρ ℓ (Q.hgt fr.inst.path) (Term.mop op ts (.keep k) owner).size ≤ n) {q : S}
    {F u : Nat} {w : Option (Inst S)}
    (hv : (eval P pr C σ (n + 1) fr (.mop op ts (.keep k) owner)).outcome =
      .val (.meas q F u w)) :
    w = some fr.inst ∧
      ∃ vs : List (Value S), (ts.map (eval P pr C σ n fr)).map Analysis.outcome = vs.map Outcome.val ∧
        ∀ q' F' u' w', Value.meas q' F' u' w' ∈ vs → w' = w := by
  obtain ⟨vs, hvs, ⟨q', hk⟩, hown⟩ := keep_owner hR hflat hσ hA hfr ht hd hfo hts hn hv
  have hw : w = some fr.inst := hown _ _ _ _ (List.mem_of_getElem? hk)
  exact ⟨hw, vs, hvs, fun q₁ F₁ u₁ w₁ hm => (hown _ _ _ _ hm).trans hw.symm⟩

end Main

/-! ## Loose results are in a literal unit

A value of origin `several` has no owner (`origin_several`) and is shown in a literal unit:
a `loose u` result converts its value to unit `u`, which its typing requires to have a
literal scale (`Typed.mopLoose`, `mfoldPickLoose`, `mfoldSumLoose`, `mfoldAvgLoose`), so a
family without a literal unit has no loose result (`CORE.md` 6.3, 7.10). An empty loose sum
is its zero literal, which has no owner (`Og.mfoldLoose`). -/

section Loose

variable {P : Program S K} {pr : Prim S K} {T : PrimTyping K} {C : Ctx S} {σ : Request S}

/-- A loose measure operation's value is in its unit `u`, a unit of the value's family with
a literal scale, and has no owner. -/
theorem loose_literal_unit (hwt : WTProgram P pr T C.root) (hps : PrimSound pr T)
    (hroot : RootOK pr T C) (n : Nat) {fr : Frame S} {Γ : TyCtx K} {o : Op} {ts : List (Term S)}
    {u : Nat} {owner : Option (Term S)} {ty : Ty K} (hfr : FrameOK P pr T C.root fr Γ)
    (ht : Typed P pr T Γ (.mop o ts (.loose u) owner) ty) {q : S} {F u' : Nat}
    {w : Option (Inst S)} (hv : (eval P pr C σ n fr (.mop o ts (.loose u) owner)).outcome =
      .val (.meas q F u' w)) :
    u' = u ∧ w = none ∧ ∃ fam, P.families[F]? = some fam ∧ u < fam.units.length ∧
      ∀ t, fam.units[u]? = some (.term t) → False := by
  have hty := (type_soundness P pr T C hwt hps hroot σ n fr Γ _ ty hfr ht).2 _ hv
  cases n with
  | zero => simp [eval, mk] at hv
  | succ n =>
    simp only [eval, step] at hv
    obtain ⟨vs, -, hf⟩ := strict_val hv
    simp only [mopOutcome] at hf
    have hval : u' = u ∧ w = none := by
      split at hf
      · obtain ⟨q', h'⟩ := wrapM_val hf
        cases h'
        exact ⟨rfl, rfl⟩
      · cases hf
    refine ⟨hval.1, hval.2, ?_⟩
    cases ht with
    | mopLoose _ _ _ hfam hu hlit _ _ =>
      cases hty
      exact ⟨_, hfam, hu, hlit⟩

/-- A loose fold over measures (a `sum`, `avg`, `min` or `max` over values of several
origins): its value has no owner, and it is in its unit `u`, a unit of the value's family
with a literal scale, or it is the zero of an empty sum. -/
theorem loose_fold_literal_unit (hwt : WTProgram P pr T C.root) (hps : PrimSound pr T)
    (hroot : RootOK pr T C) (n : Nat) {fr : Frame S} {Γ : TyCtx K} {k : FoldKind} {l : Term S}
    {b : Nat} {body : Term S} {u : Nat} {zero : Option (Term S)} {ty : Ty K}
    (hfr : FrameOK P pr T C.root fr Γ) (ht : Typed P pr T Γ (.mfold k l b body (.loose u) zero) ty)
    {q : S} {F u' : Nat} {w : Option (Inst S)}
    (hv : (eval P pr C σ n fr (.mfold k l b body (.loose u) zero)).outcome = .val (.meas q F u' w)) :
    (u' = u ∧ w = none ∧ ∃ fam, P.families[F]? = some fam ∧ u < fam.units.length ∧
      ∀ t, fam.units[u]? = some (.term t) → False) ∨
    ∃ z m, k = .sum ∧ zero = some z ∧ n = m + 1 ∧
      (eval P pr C σ m fr z).outcome = .val (.meas q F u' w) := by
  have hty := (type_soundness P pr T C hwt hps hroot σ n fr Γ _ ty hfr ht).2 _ hv
  cases n with
  | zero => simp [eval, mk] at hv
  | succ n =>
    have hlitu : ∃ fam, P.families[F]? = some fam ∧ u < fam.units.length ∧
        ∀ t, fam.units[u]? = some (.term t) → False := by
      cases ht with
      | mfoldPickLoose _ _ _ _ hfam hu hlit => cases hty; exact ⟨_, hfam, hu, hlit⟩
      | mfoldSumLoose _ _ _ _ _ hfam hu hlit => cases hty; exact ⟨_, hfam, hu, hlit⟩
      | mfoldAvgLoose _ _ _ hfam hu hlit => cases hty; exact ⟨_, hfam, hu, hlit⟩
    simp only [eval, step] at hv
    obtain ⟨es, name, -, -, hk⟩ := listOp_val hv
    split at hk
    · next z => exact Or.inr ⟨z, n, rfl, rfl, rfl, hk⟩
    · exact (bugA_val hk).elim
    · simp [mk] at hk
    · obtain ⟨vs, -, hf⟩ := strict_val hk
      rcases mfoldOutcome_val hf with ⟨⟨x, hx⟩, -⟩ | ⟨u'', q', F', hres, hm⟩
      · cases hx
      · cases hres
        cases hm
        exact Or.inl ⟨rfl, rfl, hlitu⟩

/-- An empty sum of measures (`CORE.md` 7.10): its value is in the fallback unit of its
family, the unit of its zero literal (`ZeroLit`). -/
theorem empty_sum_fallback {fr : Frame S} {Γ : TyCtx K} {l : Term S} {b : Nat} {body : Term S}
    {res : MRes} {z : Term S} {ty : Ty K}
    (ht : Typed P pr T Γ (.mfold .sum l b body res (some z)) ty) {n : Nat}
    (hl : (eval P pr C σ n fr l).outcome = .val (.list [])) {q : S} {F u : Nat} {w : Option (Inst S)}
    (hv : (eval P pr C σ (n + 1) fr (.mfold .sum l b body res (some z))).outcome = .val (.meas q F u w)) :
    ∃ fam, P.families[F]? = some fam ∧ u = fam.fallback pr := by
  obtain ⟨F', m, own, o, fam, rfl, hfam⟩ : ∃ F', ZeroLit P pr F' z := by
    cases ht with
    | mfoldSumKeep _ _ _ _ hz => exact ⟨_, hz⟩
    | mfoldSumLoose _ _ _ _ hz _ _ _ => exact ⟨_, hz⟩
    | mfoldPickKeep hk => rcases hk with h | h <;> cases h
    | mfoldPickLoose hk => rcases hk with h | h <;> cases h
  simp only [eval, step] at hv
  obtain ⟨es, name, hl', -, hk⟩ := listOp_val hv
  rw [hl] at hl'
  cases hl'
  cases n with
  | zero => simp [eval, mk] at hk
  | succ n =>
    simp only [eval, step] at hk
    obtain ⟨w', hk', -⟩ := ownerA_val hk
    obtain ⟨q', hq⟩ := sizedA_val hk'
    cases hq
    exact ⟨fam, hfam, rfl⟩

end Loose

/-! ## A program with a dynamic unit and an origin term

The hypotheses of `origin_root` and `origin_term` are satisfiable. A shop (definition `0`,
the root) applies a currency (definition `1`, parameter `rate`) as its result `cur`, and its
result `price` is the literal `5` in the currency's dynamic unit (unit `1` of family `0`,
whose scale is the currency's `rate`), sized by `cur`: origin `one(cur)`. The program is
ranked and its origins are judged, so at every fuel above `price`'s bound, the owner of a
`price` value is the instance `cur` evaluates to in the same frame. -/

section Example

def shopProgram : Program Nat Unit where
  defs := [
    { name := "shop",
      params := [],
      results := [
        { name := "cur", ty := .inst [1], body := .apply 1 "cur" [(0, .lit (.scalar 2))] [] },
        { name := "price", ty := .measure 0 true,
          body := .measLit 5 0 1 OwnKind.term (some (.result 0 0)) }],
      providers := [] },
    { name := "currency",
      params := [
        { name := "rate", kind := .scalar, ty := .scalar (), default := none, preds := [] }],
      results := [],
      providers := [] }]
  implicits := []
  binders := []
  families := [{ owner := 1, units := [.lit 1, .term (.param 1 0)] }]

/-- Ranks `rate ↦ 0`, the dynamic unit's scale `↦ 1`, `cur ↦ 1`, `price ↦ 2`; the shop has
height `1`, the currency `0`. -/
def shopCfg : Cfg where
  rank
    | .param _ _ => 0
    | .scale _ _ => 1
    | .result _ 0 => 1
    | .result _ _ => 2
    | .implicit _ => 0
  ht
    | 0 => 1
    | _ => 0
  W := 8
  L := 0
  N := 1

/-- `cur` is an instance of the currency, `price` has origin `one(cur)`. -/
def shopOrigins : OAssign Nat where
  par _ _ := .leaf .several
  res
    | 0, 0 => .inst [1]
    | 0, 1 => .leaf (.one (.term (.result 0 0)))
    | _, _ => .leaf .several

theorem shop_ranked : Ranked shopProgram shopCfg where
  heights := by intro d; rcases d with _ | d <;> simp [shopCfg]
  defaults := by
    intro d dd i pd t hd hp ht
    rcases d with _ | _ | d <;> simp [shopProgram] at hd <;> subst hd <;>
      rcases i with _ | i <;> simp at hp <;> subst hp <;> simp at ht
  bounds := by
    intro d dd i pd t hd hp ht
    rcases d with _ | _ | d <;> simp [shopProgram] at hd <;> subst hd <;>
      rcases i with _ | i <;> simp at hp <;> subst hp <;> simp at ht
  results := by
    intro d dd i r hd hr
    rcases d with _ | _ | d <;> simp [shopProgram] at hd <;> subst hd <;>
      rcases i with _ | _ | i <;> simp at hr <;> subst hr
    · refine ⟨Bnd.apply (by decide) (List.mem_singleton_self 1) ?_ (by simp) (by simp),
        by decide⟩
      intro p hp dd pd _ _
      simp only [List.mem_singleton] at hp
      subst hp
      exact Bnd.lit
    · refine ⟨Bnd.measLit (ds := [1]) ?_ ?_, by decide⟩
      · intro fam t hfam _
        simp [shopProgram] at hfam
        subst hfam
        decide
      · intro t ht
        cases ht
        exact @Bnd.result _ _ shopProgram shopCfg 1 none [] 2 0 0 _ _ rfl rfl (by decide)
  providers := by
    intro d dd g t ty hd hm
    rcases d with _ | _ | d <;> simp [shopProgram] at hd <;> subst hd <;> simp at hm
  globals := by
    intro g t ty h
    simp [shopProgram] at h
  rows := by
    intro d dd i pd rd hd hp hk
    rcases d with _ | _ | d <;> simp [shopProgram] at hd <;> subst hd <;>
      rcases i with _ | i <;> simp at hp <;> subst hp <;> simp at hk
  scales := by
    intro F fam u t hfam hu
    rcases F with _ | F <;> simp [shopProgram] at hfam
    subst hfam
    rcases u with _ | _ | u <;> simp at hu
    subst hu
    exact ⟨⟨_, @Bnd.param _ _ shopProgram shopCfg 0 none [] 1 1 0 _ _ rfl rfl (by decide)⟩,
      by decide⟩
  origins := by
    intro d dd i pd t hd hp ho
    rcases d with _ | _ | d <;> simp [shopProgram] at hd <;> subst hd <;>
      rcases i with _ | i <;> simp at hp <;> subst hp <;> simp at ho
  measParams := by
    intro d dd i pd F s fam u t hd hp hty
    rcases d with _ | _ | d <;> simp [shopProgram] at hd <;> subst hd <;>
      rcases i with _ | i <;> simp at hp <;> subst hp <;> simp at hty

theorem shop_origins (C : Ctx Nat) : OrigOK shopProgram C shopOrigins where
  res_local := by
    intro d i
    rcases d with _ | d <;> rcases i with _ | _ | i <;>
      first
        | exact Path.result 0 0
        | trivial
  par_local := fun _ _ => trivial
  res_measured := by
    intro d dd i r hd hr
    rcases d with _ | _ | d <;> simp [shopProgram] at hd <;> subst hd <;>
      rcases i with _ | _ | i <;> simp at hr <;> subst hr
    · trivial
    · exact ⟨_, rfl⟩
  par_measured := by
    intro d dd i pd hd hp
    rcases d with _ | _ | d <;> simp [shopProgram] at hd <;> subst hd <;>
      rcases i with _ | i <;> simp at hp <;> subst hp
    trivial
  results := by
    intro d dd i r hd hr
    rcases d with _ | _ | d <;> simp [shopProgram] at hd <;> subst hd <;>
      rcases i with _ | _ | i <;> simp at hr <;> subst hr
    · refine Og.apply (fun _ _ => .leaf .several)
        (fun ds h => by cases h; exact List.mem_singleton_self 1) ?_ ?_ ?_ (fun _ => .top) (by simp) (by simp)
      · intro j t hm hc
        simp only [List.mem_singleton, Prod.mk.injEq] at hm
        obtain ⟨-, rfl⟩ := hm
        cases hc
      · intro j t hm _
        simp only [List.mem_singleton, Prod.mk.injEq] at hm
        obtain ⟨-, rfl⟩ := hm
        exact Og.flat (Flat.lit _)
      · intro j t _ _
        exact Or.inr BindL.several
    · exact Og.litTerm
  defaults := by
    intro d dd i pd t hd hp ht
    rcases d with _ | _ | d <;> simp [shopProgram] at hd <;> subst hd <;>
      rcases i with _ | i <;> simp at hp <;> subst hp <;> simp at ht
  request := by
    intro d dd i pd F s fam hd hp hty
    rcases d with _ | _ | d <;> simp [shopProgram] at hd <;> subst hd <;>
      rcases i with _ | i <;> simp at hp <;> subst hp <;> simp at hty
  rows := by
    intro d dd i pd rd hd hp hk
    rcases d with _ | _ | d <;> simp [shopProgram] at hd <;> subst hd <;>
      rcases i with _ | i <;> simp at hp <;> subst hp <;> simp at hk
  providers := by
    intro d dd g t hd hm
    rcases d with _ | _ | d <;> simp [shopProgram] at hd <;> subst hd <;> simp at hm
  globals := by
    intro g t ty h
    simp [shopProgram] at h

/-- Origin soundness applied to the shop: for every request, primitives that return booleans
and scalars, and every fuel above `price`'s bound, a `price` value has as owner the instance
`cur` evaluates to in the root's frame at that fuel. -/
theorem shop_price_owner (pr : Prim Nat Unit) (hflat : PrimFlat pr) (C : Ctx Nat)
    (hC : C.root = 0) (σ : Request Nat)
    (hσ : ∀ k m, σ k = some (.rows m) → k.length ≤ shopCfg.L) {dd : Def Nat Unit}
    (hdd : shopProgram.defs[C.root]? = some dd) {n : Nat}
    (hn : shopCfg.meas 2 0 (shopCfg.hgt []) 2 + 1 ≤ n) {q : Nat} {F u : Nat}
    {w : Option (Inst Nat)}
    (hv : (eval shopProgram pr C σ n (instFrame (rootInst shopProgram pr C) dd)
      (.measLit 5 0 1 OwnKind.term (some (.result 0 0)))).outcome = .val (.meas q F u w)) :
    ∃ i, w = some i ∧ (eval shopProgram pr C σ n (instFrame (rootInst shopProgram pr C) dd)
      (.result 0 0)).outcome = .val (.inst i) := by
  have hdd0 : dd = shopProgram.defs[0] := by
    rw [hC] at hdd
    simp [shopProgram] at hdd ⊢
    exact hdd.symm
  have hfr := rootFrame_R shopProgram shopCfg pr C shop_ranked hdd
  have hpath : (instFrame (rootInst shopProgram pr C) dd).inst.path = [] := rfl
  have hdef : (instFrame (rootInst shopProgram pr C) dd).inst.def_ = 0 := hC
  have hr : dd.results[1]? = some
      { name := "price", ty := .measure 0 true,
        body := .measLit 5 0 1 OwnKind.term (some (.result 0 0)) } := by
    rw [hdd0]; rfl
  have hown := origin_root shop_ranked hflat hσ (shop_origins C) hdd hr
    (by rw [hC]; rfl) (by rw [hC]; exact hn) hv
  obtain ⟨i, hw, hi⟩ := hown
  have hπ : Bnd shopProgram shopCfg (shopCfg.ht C.root) none [] 2 (.result 0 0 : Term Nat)
      (.inst [1]) := by
    rw [hC]
    exact @Bnd.result _ _ shopProgram shopCfg 1 none [] 2 0 0 _ _ rfl rfl (by decide)
  have hdm : DemOK shopCfg ([] : RCtx Unit) 1 none 0 (.result 0 0 : Term Nat) :=
    ⟨by decide, by decide, fun _ h => by cases h⟩
  refine ⟨i, hw, hi.at_bound shop_ranked hflat hσ hfr hπ hdm n ?_⟩
  rw [hpath]
  have : (Term.result 0 0 : Term Nat).size = 1 := rfl
  rw [this]
  have := meas_size shopCfg (ρ := 2) (ℓ := 0) (η := shopCfg.hgt []) (s := 2) (s' := 1) (by omega)
  omega

/-! The rules for an implicit and a fold that keeps an element's owner are satisfiable, and
so are the conditions on providers and globals. A program with the global `?cur`, an
instance of the currency bound at the root, which the shop also provides to its own
instances and to an application: its result `cur` reads `?cur` (origin: the currency's
instance type, `impOT`), `price` is sized by `cur`, and `local` applies the currency with
`?cur` provided. The sum of a list of literals sized by the frame's instance keeps
`one(self)`, which is not `several`. -/

/-- A currency bound to `rate` `n`. -/
def currencyAt (n : Nat) : Term Nat := .apply 1 "cur" [(0, .lit (.scalar n))] []

def globalProgram : Program Nat Unit where
  defs := [
    { name := "shop",
      params := [],
      results := [
        { name := "cur", ty := .inst [1], body := .implicit 0 },
        { name := "price", ty := .measure 0 true,
          body := .measLit 5 0 1 OwnKind.term (some (.result 0 0)) },
        { name := "local", ty := .inst [1],
          body := .apply 1 "local" [(0, .lit (.scalar 3))] [(0, .implicit 0)] }],
      providers := [(0, currencyAt 4)] },
    { name := "currency",
      params := [
        { name := "rate", kind := .scalar, ty := .scalar (), default := none, preds := [] }],
      results := [],
      providers := [] }]
  implicits := [(.global (currencyAt 2), .inst [1])]
  binders := []
  families := [{ owner := 1, units := [.lit 1, .term (.param 1 0)] }]

/-- `cur` and `local` are instances of the currency, `price` has origin `one(cur)`. -/
def globalOrigins : OAssign Nat where
  par _ _ := .top
  res
    | 0, 0 => .inst [1]
    | 0, 1 => .leaf (.one (.term (.result 0 0)))
    | 0, 2 => .inst [1]
    | _, _ => .top

theorem global_impOT : impOT globalProgram 0 = (.inst [1] : OTy Nat) := rfl

/-- An application of the currency, judged at the currency's instance type. -/
theorem og_currency (n : Nat) (d : Nat) (Δ : List (Nat × OTy Nat)) :
    Og globalProgram globalOrigins d Δ (currencyAt n) (.inst [1]) := by
  refine Og.apply (fun _ _ => .top) (fun ds h => by cases h; exact List.mem_singleton_self 1)
    ?_ ?_ ?_ (fun _ => .top) (by simp) (by simp)
  · intro j t hm hc
    simp only [List.mem_singleton, Prod.mk.injEq] at hm
    obtain ⟨-, rfl⟩ := hm
    cases hc
  · intro j t hm _
    simp only [List.mem_singleton, Prod.mk.injEq] at hm
    obtain ⟨-, rfl⟩ := hm
    exact Og.flat (Flat.lit _)
  · intro j t _ _
    exact Or.inr (BindL.top _)

theorem global_inst :
    Og globalProgram globalOrigins 0 [] (.implicit 0) (.inst [1]) :=
  Og.implicit (P := globalProgram)

/-- The global program's origins are judged: its global and its provider are judged at the
currency's instance type, which is not without a claim. -/
theorem global_origins (C : Ctx Nat) (hC : C.root = 0) :
    OrigOK globalProgram C globalOrigins where
  res_local := by
    intro d i
    rcases d with _ | d <;> rcases i with _ | _ | _ | i <;>
      first
        | exact Path.result 0 0
        | trivial
  par_local := fun _ _ => trivial
  res_measured := by
    intro d dd i r hd hr
    rcases d with _ | _ | d <;> simp [globalProgram] at hd <;> subst hd <;>
      rcases i with _ | _ | _ | i <;> simp at hr <;> subst hr
    · trivial
    · exact ⟨_, rfl⟩
    · trivial
  par_measured := by
    intro d dd i pd hd hp
    rcases d with _ | _ | d <;> simp [globalProgram] at hd <;> subst hd <;>
      rcases i with _ | i <;> simp at hp <;> subst hp
    trivial
  results := by
    intro d dd i r hd hr
    rcases d with _ | _ | d <;> simp [globalProgram] at hd <;> subst hd <;>
      rcases i with _ | _ | _ | i <;> simp at hr <;> subst hr
    · exact global_inst
    · exact Og.litTerm
    · refine Og.apply (fun _ _ => .top) (fun ds h => by cases h; exact List.mem_singleton_self 1)
        ?_ ?_ ?_ (fun p => impOT globalProgram p.1) ?_ ?_
      · intro j t hm hc
        simp only [List.mem_singleton, Prod.mk.injEq] at hm
        obtain ⟨-, rfl⟩ := hm
        cases hc
      · intro j t hm _
        simp only [List.mem_singleton, Prod.mk.injEq] at hm
        obtain ⟨-, rfl⟩ := hm
        exact Og.flat (Flat.lit _)
      · intro j t _ _
        exact Or.inr (BindL.top _)
      · intro p hp
        simp only [List.mem_singleton] at hp
        subst hp
        exact Og.implicit
      · intro p _
        exact OWeak.refl _
  defaults := by
    intro d dd i pd t hd hp ht
    rcases d with _ | _ | d <;> simp [globalProgram] at hd <;> subst hd <;>
      rcases i with _ | i <;> simp at hp <;> subst hp <;> simp at ht
  request := by
    intro d dd i pd F s fam hd hp hty
    rcases d with _ | _ | d <;> simp [globalProgram] at hd <;> subst hd <;>
      rcases i with _ | i <;> simp at hp <;> subst hp <;> simp at hty
  rows := by
    intro d dd i pd rd hd hp hk
    rcases d with _ | _ | d <;> simp [globalProgram] at hd <;> subst hd <;>
      rcases i with _ | i <;> simp at hp <;> subst hp <;> simp at hk
  providers := by
    intro d dd g t hd hm
    rcases d with _ | _ | d <;> simp [globalProgram] at hd <;> subst hd <;> simp at hm
    obtain ⟨rfl, rfl⟩ := hm
    exact ⟨_, og_currency 4 0 [], by rw [global_impOT]; exact OWeak.refl _⟩
  globals := by
    intro g t ty h
    rcases g with _ | g <;> simp [globalProgram] at h
    obtain ⟨rfl, rfl⟩ := h
    rw [hC]
    exact ⟨_, og_currency 2 0 [], by rw [global_impOT]; exact OWeak.refl _⟩

theorem kept_sum_self :
    Og shopProgram shopOrigins 1 [] (.mfold .sum (.listLit [.measLit 5 0 1 .self none]) 0
      (.measLit 5 0 1 .self none) (.keep 0) none) (.leaf (.one .self)) :=
  Og.mfoldKeep (lt := .list (.leaf (.one .self))) (ote := .leaf (.one .self))
    (Og.listLit (fun _ => .leaf (.one .self)) (fun t ht => by simp at ht; subst ht; exact Og.litSelf)
      (fun _ _ => OWeak.refl _)) rfl trivial Og.litSelf
    trivial (by intro h; cases h) (fun z hz => by cases hz)

/-! The rules for measure implicits, loose results, kept results and joins are satisfiable. A program with a static family `0` (one literal unit) and a dynamic family `1`
(a literal unit and the currency's unit), and a global of each: `?fee`, a measure of the
static family, has origin type `·`, and `?base`, a measure of the dynamic family, `several`
(`implOT`). The shop's results: `fee = ?fee` at `·`; `total`, the loose sum of `?base` and
`5` of the literal unit, at `several` (the hypothesis of `origin_several`); `kept`, the kept
sum of `?fee` and `2`, at `·`, a kept term (the hypothesis of `kept_not_several`); a list of
`kept` and `total` at `several`, which weakens `kept` as its operand (`loose_join`). -/

def looseProgram : Program Nat Unit where
  defs := [
    { name := "shop",
      params := [],
      results := [
        { name := "fee", ty := .measure 0 true, body := .implicit 0 },
        { name := "total", ty := .measure 1 false,
          body := .mop .add [.implicit 1, .measLit 5 1 0 .static none] (.loose 0) none },
        { name := "kept", ty := .measure 0 true,
          body := .mop .add [.implicit 0, .measLit 2 0 0 .static none] (.keep 0) none }],
      providers := [] },
    { name := "currency",
      params := [
        { name := "rate", kind := .scalar, ty := .scalar (), default := none, preds := [] }],
      results := [],
      providers := [] }]
  implicits := [(.global (.measLit 3 0 0 .static none), .measure 0 true),
    (.global (.measLit 2 1 0 .static none), .measure 1 false)]
  binders := []
  families := [{ owner := 0, units := [.lit 1] }, { owner := 1, units := [.lit 1, .term (.param 1 0)] }]

/-- `fee` and `kept` have no owner (`·`), `total` has origin `several`. -/
def looseOrigins : OAssign Nat where
  par _ _ := .top
  res
    | 0, 0 => .leaf .dot
    | 0, 1 => .leaf .several
    | 0, 2 => .leaf .dot
    | _, _ => .top

/-- A measure implicit of a static family has origin type `·`. -/
theorem loose_impOT_static : impOT looseProgram 0 = (.leaf .dot : OTy Nat) := rfl

/-- A measure implicit of a dynamic family has origin type `several`. -/
theorem loose_impOT_dynamic : impOT looseProgram 1 = (.leaf .several : OTy Nat) := rfl

theorem loose_fee : Og looseProgram looseOrigins 0 [] (.implicit 0) (.leaf .dot) :=
  loose_impOT_static ▸ Og.implicit (P := looseProgram)

/-- `total` is judged at `several`. -/
theorem loose_several :
    Og looseProgram looseOrigins 0 [] (.mop .add [.implicit 1, .measLit 5 1 0 .static none] (.loose 0) none)
      (.leaf .several) :=
  Og.loose

theorem loose_kept :
    Og looseProgram looseOrigins 0 [] (.mop .add [.implicit 0, .measLit 2 0 0 .static none] (.keep 0) none)
      (.leaf .dot) :=
  Og.keep rfl loose_fee (by intro h; cases h)

/-- `kept` is a kept term (the hypothesis of `kept_not_several`), so it is not judged at
`several`. -/
theorem loose_kept_not_several :
    ¬ Og looseProgram looseOrigins 0 [] (.mop .add [.implicit 0, .measLit 2 0 0 .static none] (.keep 0) none)
      (.leaf .several) :=
  kept_not_several trivial

/-- A list of `kept` and `total` joins their origins, `·` and `several`, at `several`: the
join weakens its operand `kept`, which stays judged at `·`. -/
theorem loose_join :
    Og looseProgram looseOrigins 0 [] (.listLit [
      .mop .add [.implicit 0, .measLit 2 0 0 .static none] (.keep 0) none,
      .mop .add [.implicit 1, .measLit 5 1 0 .static none] (.loose 0) none]) (.list (.leaf .several)) :=
  Og.listLit (fun t => match t with
      | .mop _ _ (.keep _) _ => .leaf .dot
      | _ => .leaf .several)
    (fun t ht => by
      simp only [List.mem_cons, List.mem_nil_iff, or_false] at ht
      rcases ht with rfl | rfl
      · exact loose_kept
      · exact loose_several)
    (fun t ht => by
      simp only [List.mem_cons, List.mem_nil_iff, or_false] at ht
      rcases ht with rfl | rfl
      · exact .dotSeveral
      · exact .refl _)

/-- The loose program's origins are judged: its globals at `·` and `several`, its results at
their origins. -/
theorem loose_origins (C : Ctx Nat) (hC : C.root = 0) :
    OrigOK looseProgram C looseOrigins where
  res_local := by
    intro d i
    rcases d with _ | d <;> rcases i with _ | _ | _ | i <;> trivial
  par_local := fun _ _ => trivial
  res_measured := by
    intro d dd i r hd hr
    rcases d with _ | _ | d <;> simp [looseProgram] at hd <;> subst hd <;>
      rcases i with _ | _ | _ | i <;> simp at hr <;> subst hr <;> exact ⟨_, rfl⟩
  par_measured := by
    intro d dd i pd hd hp
    rcases d with _ | _ | d <;> simp [looseProgram] at hd <;> subst hd <;>
      rcases i with _ | i <;> simp at hp <;> subst hp
    trivial
  results := by
    intro d dd i r hd hr
    rcases d with _ | _ | d <;> simp [looseProgram] at hd <;> subst hd <;>
      rcases i with _ | _ | _ | i <;> simp at hr <;> subst hr
    · exact loose_fee
    · exact loose_several
    · exact loose_kept
  defaults := by
    intro d dd i pd t hd hp ht
    rcases d with _ | _ | d <;> simp [looseProgram] at hd <;> subst hd <;>
      rcases i with _ | i <;> simp at hp <;> subst hp <;> simp at ht
  request := by
    intro d dd i pd F s fam hd hp hty
    rcases d with _ | _ | d <;> simp [looseProgram] at hd <;> subst hd <;>
      rcases i with _ | i <;> simp at hp <;> subst hp <;> simp at hty
  rows := by
    intro d dd i pd rd hd hp hk
    rcases d with _ | _ | d <;> simp [looseProgram] at hd <;> subst hd <;>
      rcases i with _ | i <;> simp at hp <;> subst hp <;> simp at hk
  providers := by
    intro d dd g t hd hm
    rcases d with _ | _ | d <;> simp [looseProgram] at hd <;> subst hd <;> simp at hm
  globals := by
    intro g t ty h
    rcases g with _ | _ | g <;> simp [looseProgram] at h
    · obtain ⟨rfl, rfl⟩ := h
      rw [hC, loose_impOT_static]
      exact ⟨_, Og.litStatic, .refl _⟩
    · obtain ⟨rfl, rfl⟩ := h
      rw [hC, loose_impOT_dynamic]
      exact ⟨_, Og.litStatic, .dotSeveral⟩

/-! A veto binds every parameter and a read of a result whose body is a veto has every origin
(`Og.apply`, `Og.resultFlat`). A program whose `meter` owns the dynamic family `0` and has the
parameter `reading`, of origin `one(self)` (its unit `1` is scaled by `factor`), and the
result `fault = veto`; `site` applies the
meter with `reading = veto`, which `BindL` does not bind (no binding ends at `one(self)`), and
reads `fault` of its own meter: the read is judged at `one(self)`; and `site.fault` projects
`fault` of the meter it applies: the projection is judged at `·`, which no lifting of `fault`'s
origin `several` gives (`Og.projectT`, `FlatField`). -/

def vetoProgram : Program Nat Unit where
  defs := [
    { name := "meter",
      params := [
        { name := "reading", kind := .scalar, ty := .measure 0 true, default := none, preds := [] },
        { name := "factor", kind := .scalar, ty := .scalar (), default := none, preds := [] }],
      results := [
        { name := "fault", ty := .measure 0 true, body := .veto none },
        { name := "copy", ty := .measure 0 true, body := .result 0 0 }],
      providers := [] },
    { name := "site",
      params := [],
      results := [
        { name := "unit", ty := .inst [0], body := .apply 0 "meter" [(0, .veto none)] [] },
        { name := "fault", ty := .measure 0 true, body := .project (.result 1 0) "fault" }],
      providers := [] }]
  implicits := []
  binders := []
  families := [{ owner := 0, units := [.lit 1, .term (.param 0 1)] }]

def vetoOrigins : OAssign Nat where
  par
    | 0, 0 => .leaf (.one .self)
    | _, _ => .top
  res
    | 0, 0 => .leaf .several
    | 0, 1 => .leaf (.one .self)
    | 1, 0 => .inst [0]
    | 1, 1 => .leaf .dot
    | _, _ => .top

/-- `copy`, the read of `fault`, is judged at `one(self)`. -/
theorem veto_read : Og vetoProgram vetoOrigins 0 [] (.result 0 0) (.leaf (.one .self)) :=
  Og.resultFlat rfl rfl (Flat.veto none)

/-- `site.fault`, the projection of the meter's `fault`, is judged at `·`: the field is a result
whose body is a veto. -/
theorem veto_project :
    Og vetoProgram vetoOrigins 1 [] (.project (.result 1 0) "fault") (.leaf .dot) := by
  refine Og.projectT (ds := [0]) Og.result ?_
  intro d' hd dd ft hdd hft
  simp only [List.mem_singleton] at hd
  subst hd
  simp only [vetoProgram, List.getElem?_cons_zero, Option.some.injEq] at hdd
  subst hdd
  have h0 : ft = .result 0 0 := Option.some.inj (hft.symm.trans rfl)
  subst h0
  exact Or.inl ⟨0, _, _, rfl, rfl, rfl, Flat.veto none⟩

/-- The application binds `reading`, of origin `one(self)`, with a veto. -/
theorem veto_arg :
    Og vetoProgram vetoOrigins 1 [] (.apply 0 "meter" [(0, .veto none)] []) (.inst [0]) := by
  refine Og.apply (fun _ _ => .top) (fun ds h => by cases h; exact List.mem_singleton_self 0)
    ?_ ?_ ?_ (fun _ => .top) (by simp) (by simp)
  · intro j t hm hc
    simp only [List.mem_singleton, Prod.mk.injEq] at hm
    obtain ⟨-, rfl⟩ := hm
    cases hc
  · intro j t hm _
    simp only [List.mem_singleton, Prod.mk.injEq] at hm
    obtain ⟨-, rfl⟩ := hm
    exact Og.flat (Flat.veto none)
  · intro j t hm _
    simp only [List.mem_singleton, Prod.mk.injEq] at hm
    obtain ⟨-, rfl⟩ := hm
    exact Or.inl (Flat.veto none)

end Example

end LemmaCore
