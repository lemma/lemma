import LemmaCore.Eval

/-!
# Theorem 1: type soundness

An accepted program never panics: for a well-typed program (`WTProgram`), primitives
that keep their contract (`PrimSound`) and a request instant of the date kind
(`RootOK`), every well-typed term evaluated in a well-typed frame, for every fuel and
every request, has an outcome other than `veto bug`, and its value, if any, has the
term's type (`type_soundness`).

- `Typed`: the typing judgment of terms (`CORE.md` 6.3), one rule per `Term`
  constructor, mirroring what `step` needs.
- `HasTy`, `LazyTy`, `InstOK`, `FrameOK`: the typing of values, thunks, instances and
  frames.
- `OutTy`: an outcome is typed when it is a value of the type or a veto other than `bug`.

Out of fuel is the definitive veto `outOfFuel`, and a request value that does not fit
its parameter's type is the definitive veto `badRequest`, so the theorem holds for every
fuel and every request.

The proof is by induction on the fuel: `step` preserves the property (`step_ok`).
-/

namespace LemmaCore

variable {S K : Type}

/-- The static typing of primitive operators and the kinds the evaluator produces:
`number` for `count` and the divisor of `avg`, `date` for `?now` and `?effective`. -/
structure PrimTyping (K : Type) where
  /-- `opTy o args result`: `o` applies to arguments of types `args` with a result of
  type `result`. -/
  opTy : Op → List (Ty K) → Ty K → Prop
  number : K
  date : K
  /-- The scalar kinds a `sort` key, `min` and `max` may have: numbers, ratios and
  dates in `core/src/check.rs` (`Term::Sort`, `fold_type`). -/
  ordered : K → Bool

/-- A typing context: the definition whose terms are typed and the element binders in
scope, innermost last (looked up like `Frame.binders`). -/
structure TyCtx (K : Type) where
  def_ : Nat
  binders : List (Nat × Ty K)

/-- The context of an element of a list operator with binder `b`. -/
def TyCtx.push (Γ : TyCtx K) (b : Nat) (t : Ty K) : TyCtx K :=
  { Γ with binders := Γ.binders ++ [(b, t)] }

/-- The declared type of implicit parameter `g`. -/
def implTy (P : Program S K) (g : Nat) : Option (Ty K) := (P.implicits[g]?).map (·.2)

section Typing

variable (P : Program S K) (pr : Prim S K) (T : PrimTyping K)

/-- A type with an order (`CORE.md` 4.1): an ordered scalar kind or a measure. Booleans,
lists, instances and ranges of measures have none (`ordered` of `core/src/check.rs`
excludes `Range`). -/
def OrdTy : Ty K → Prop
  | .scalar k => T.ordered k = true
  | .measure _ _ => True
  | .bool => False
  | .list _ => False
  | .inst _ => False
  | .mrange _ _ => False

/-- The side conditions of a `sum`, `avg`, `product`, `min` or `max` fold over elements
of type `ty`: the operators it applies are typed, an empty `sum` has a zero of the type,
and `min` and `max` compare values of an ordered type. -/
def FoldOK (k : FoldKind) (ty : Ty K) (zero : Option S) : Prop :=
  match k with
  | .sum => T.opTy .add [ty, ty] ty ∧ ∃ z, zero = some z ∧ fitsTy pr (.scalar z) ty = true
  | .avg => T.opTy .add [ty, ty] ty ∧ T.opTy .div [ty, .scalar T.number] ty
  | .product => T.opTy .mul [ty, ty] ty
  | .min => OrdTy T ty
  | .max => OrdTy T ty
  | .count => False
  | .any => False
  | .all => False

/-- The type a primitive reads for an operand: a measure's base magnitude is a number. -/
def baseTy : Ty K → Ty K
  | .measure _ _ => .scalar T.number
  | ty => ty

/-- The family of the first measure among types. -/
def measFamTy : List (Ty K) → Option Nat
  | [] => none
  | .measure F _ :: _ => some F
  | _ :: tys => measFamTy tys

/-- The operators that combine measures of one dimension (`CORE.md` 4.2): sums,
differences, comparisons, range construction and range membership. -/
def Op.additive : Op → Bool
  | .add | .sub | .gt | .lt | .ge | .le | .is | .isNot | .rangeOf | .inRange => true
  | _ => false

/-- The family of a measure or range type. -/
def Ty.fam : Ty K → Option Nat
  | .measure F _ => some F
  | .mrange F _ => some F
  | _ => none

/-- The measure and range operands of an additive operator are of one family. -/
def OneFam (o : Op) (tys : List (Ty K)) : Prop :=
  o.additive = true → ∀ a b F G, a ∈ tys → b ∈ tys → a.fam = some F → b.fam = some G → F = G

/-- A term that is a literal sized by the instance whose parameter it binds, or a range
of two such literals. -/
inductive IsCallee : Term S → Prop
  | lit (n : S) (F u : Nat) (o : Option (Term S)) : IsCallee (.measLit n F u .callee o)
  | range (n₁ : S) (F₁ u₁ : Nat) (o₁ : Option (Term S)) (n₂ : S) (F₂ u₂ : Nat)
      (o₂ : Option (Term S)) :
      IsCallee (.mop .rangeOf [.measLit n₁ F₁ u₁ .callee o₁, .measLit n₂ F₂ u₂ .callee o₂] .range none)

/-- A literal sized by the instance whose parameter it binds, of a family `d` owns, at a
measure type of that family; or a range of two such literals of one family at a range
type of that family. -/
def CalleeLit (d : Nat) (t : Term S) (ty : Ty K) : Prop :=
  (∃ n F u o fam s, t = .measLit n F u .callee o ∧ P.families[F]? = some fam ∧
    fam.owner = d ∧ u < fam.units.length ∧ pr.fits n T.number = true ∧ ty = .measure F s) ∨
  ∃ n₁ u₁ o₁ n₂ u₂ o₂ F fam s,
    t = .mop .rangeOf [.measLit n₁ F u₁ .callee o₁, .measLit n₂ F u₂ .callee o₂] .range none ∧
    P.families[F]? = some fam ∧ fam.owner = d ∧ u₁ < fam.units.length ∧
    u₂ < fam.units.length ∧ pr.fits n₁ T.number = true ∧ pr.fits n₂ T.number = true ∧
    ty = .mrange F s

/-- The zero of an empty sum of measures of family `F`: the literal in `F`'s fallback unit
(`CORE.md` 7.10). -/
def ZeroLit (F : Nat) (z : Term S) : Prop :=
  ∃ n own o fam, z = .measLit n F (fam.fallback pr) own o ∧ P.families[F]? = some fam

/-- The typing judgment (`CORE.md` 6.3). -/
inductive Typed : TyCtx K → Term S → Ty K → Prop
  | litBool {Γ} (b : Bool) : Typed Γ (.lit (.bool b)) .bool
  | litScalar {Γ s k} : pr.fits s k = true → Typed Γ (.lit (.scalar s)) (.scalar k)
  | veto {Γ ty} (m : Option String) : Typed Γ (.veto m) ty
  | param {Γ d i dd pd} : d = Γ.def_ → P.defs[d]? = some dd → dd.params[i]? = some pd →
      Typed Γ (.param d i) pd.ty
  | result {Γ d i dd r} : d = Γ.def_ → P.defs[d]? = some dd → dd.results[i]? = some r →
      Typed Γ (.result d i) r.ty
  | rows {Γ d i dd pd rd} : d = Γ.def_ → P.defs[d]? = some dd → dd.params[i]? = some pd →
      pd.kind = .rows rd → Typed Γ (.rows d i) pd.ty
  | bound {Γ b ty} : lookup Γ.binders.reverse b = some ty → Typed Γ (.bound b) ty
  | implicit {Γ g ty} : implTy P g = some ty → Typed Γ (.implicit g) ty
  /-- Every definition the record may be an instance of has the field, at the type. -/
  | project {Γ r f ds ty} : Typed Γ r (.inst ds) → ds ≠ [] →
      (∀ d ∈ ds, ∀ dd, P.defs[d]? = some dd → (fieldTerm dd f d).isSome) →
      (∀ d ∈ ds, ∀ dd ft, P.defs[d]? = some dd → fieldTerm dd f d = some ft →
        Typed ⟨d, []⟩ ft ty) →
      Typed Γ (.project r f) ty
  /-- An application of `d` is an instance of any `ds` containing `d`. -/
  | apply {Γ d name args provides dd ds} : P.defs[d]? = some dd → d ∈ ds →
      (∀ p ∈ args, ∀ pd, dd.params[p.1]? = some pd → ¬ IsCallee p.2 → Typed Γ p.2 pd.ty) →
      (∀ p ∈ args, ∀ pd, dd.params[p.1]? = some pd → IsCallee p.2 → CalleeLit P pr T d p.2 pd.ty) →
      (∀ p ∈ provides, ∀ ty, implTy P p.1 = some ty → Typed Γ p.2 ty) →
      Typed Γ (.apply d name args provides) (.inst ds)
  | select {Γ key k cands ty} : Typed Γ key (.scalar k) → (∀ c ∈ cands, Typed Γ c.2 ty) →
      Typed Γ (.select key cands) ty
  | op {Γ o ts tys ty} : ts.length = tys.length → (∀ p ∈ ts.zip tys, Typed Γ p.1 p.2) →
      T.opTy o tys ty → Typed Γ (.op o ts) ty
  /-- Operands that have every type (vetoes) can only veto, so the operator vetoes and
  has every type. -/
  | opVeto {Γ o ts ty} : ts ≠ [] → (∀ t ∈ ts, ∀ ty', Typed Γ t ty') → Typed Γ (.op o ts) ty
  | and {Γ ts} : (∀ t ∈ ts, Typed Γ t .bool) → Typed Γ (.and ts) .bool
  | or {Γ ts} : (∀ t ∈ ts, Typed Γ t .bool) → Typed Γ (.or ts) .bool
  | choose {Γ d bs ty} : Typed Γ d ty → (∀ p ∈ bs, Typed Γ p.1 .bool) →
      (∀ p ∈ bs, Typed Γ p.2 ty) → Typed Γ (.choose d bs) ty
  | isVeto {Γ t ty} : Typed Γ t ty → Typed Γ (.isVeto t) .bool
  | listLit {Γ ts ty} : (∀ t ∈ ts, Typed Γ t ty) → Typed Γ (.listLit ts) (.list ty)
  | emptyList {Γ ty} : Typed Γ .emptyList (.list ty)
  | map {Γ l b body te ty} : Typed Γ l (.list te) → (P.binders[b]?).isSome →
      Typed (Γ.push b te) body ty → Typed Γ (.map l b body) (.list ty)
  | foldCount {Γ l b body zero te} : Typed Γ l (.list te) → (P.binders[b]?).isSome →
      Typed Γ (.fold .count l b body zero) (.scalar T.number)
  | foldAny {Γ l b body zero te} : Typed Γ l (.list te) → (P.binders[b]?).isSome →
      Typed (Γ.push b te) body .bool → Typed Γ (.fold .any l b body zero) .bool
  | foldAll {Γ l b body zero te} : Typed Γ l (.list te) → (P.binders[b]?).isSome →
      Typed (Γ.push b te) body .bool → Typed Γ (.fold .all l b body zero) .bool
  /-- `sum`, `avg`, `product`, `min`, `max`: the type of the elements' terms. -/
  | fold {Γ k l b body zero te ty} : Typed Γ l (.list te) → (P.binders[b]?).isSome →
      Typed (Γ.push b te) body ty → FoldOK pr T k ty zero → Typed Γ (.fold k l b body zero) ty
  | filter {Γ l b body te} : Typed Γ l (.list te) → (P.binders[b]?).isSome →
      Typed (Γ.push b te) body .bool → Typed Γ (.filter l b body) (.list te)
  /-- The key has an ordered type. -/
  | sort {Γ l b body desc te ty} : Typed Γ l (.list te) → (P.binders[b]?).isSome →
      Typed (Γ.push b te) body ty → OrdTy T ty → Typed Γ (.sort l b body desc) (.list te)
  | find {Γ l b body te} : Typed Γ l (.list te) → (P.binders[b]?).isSome →
      Typed (Γ.push b te) body .bool → Typed Γ (.find l b body) te
  | first {Γ l te} : Typed Γ l (.list te) → Typed Γ (.first l) te
  | last {Γ l te} : Typed Γ l (.list te) → Typed Γ (.last l) te
  | top {Γ l c te} : Typed Γ l (.list te) → Typed Γ c (.scalar T.number) →
      Typed Γ (.top l c) (.list te)
  | append {Γ l r te} : Typed Γ l (.list te) → Typed Γ r (.list te) →
      Typed Γ (.append l r) (.list te)
  /-- Measure literals, sized by no owner, the frame's instance, or a term's instance. -/
  | measLitStatic {Γ n F u fam} : P.families[F]? = some fam → fam.static = true →
      u < fam.units.length → pr.fits n T.number = true →
      Typed Γ (.measLit n F u .static none) (.measure F true)
  /-- A literal without an owner in a unit with a literal scale: unsized (the zero of a
  `loose` sum, of origin `several`, in a dynamic family). -/
  | measLitLoose {Γ n F u fam} : P.families[F]? = some fam →
      (∀ t, fam.units[u]? = some (.term t) → False) →
      u < fam.units.length → pr.fits n T.number = true →
      Typed Γ (.measLit n F u .static none) (.measure F false)
  | measLitSelf {Γ n F u o fam} : P.families[F]? = some fam → fam.owner = Γ.def_ →
      u < fam.units.length → pr.fits n T.number = true →
      Typed Γ (.measLit n F u .self o) (.measure F true)
  | measLitTerm {Γ n F u t fam} : P.families[F]? = some fam → Typed Γ t (.inst [fam.owner]) →
      u < fam.units.length → pr.fits n T.number = true →
      Typed Γ (.measLit n F u .term (some t)) (.measure F true)
  /-- A conversion within one family; to a dynamic unit only of a sized value. -/
  | conv {Γ e F u toNum fam s} : Typed Γ e (.measure F s) → P.families[F]? = some fam →
      u < fam.units.length → (∀ t, fam.units[u]? = some (.term t) → s = true) →
      Typed Γ (.conv e F u toNum) (if toNum then .scalar T.number else .measure F s)
  /-- Measure operations: the primitive is typed at the operands' base types. -/
  | mopPlain {Γ o ts tys owner ty} : ts.length = tys.length → (∀ p ∈ ts.zip tys, Typed Γ p.1 p.2) →
      OneFam o tys → T.opTy o (tys.map (baseTy T)) ty → Typed Γ (.mop o ts .plain owner) ty
  | mopKeep {Γ o ts tys k owner F s} : ts.length = tys.length →
      (∀ p ∈ ts.zip tys, Typed Γ p.1 p.2) → tys[k]? = some (.measure F s) → OneFam o tys →
      T.opTy o (tys.map (baseTy T)) (.scalar T.number) → Typed Γ (.mop o ts (.keep k) owner) (.measure F s)
  | mopLoose {Γ o ts tys u owner F fam} : ts.length = tys.length →
      (∀ p ∈ ts.zip tys, Typed Γ p.1 p.2) → measFamTy tys = some F → P.families[F]? = some fam →
      u < fam.units.length → (∀ t, fam.units[u]? = some (.term t) → False) →
      OneFam o tys → T.opTy o (tys.map (baseTy T)) (.scalar T.number) →
      Typed Γ (.mop o ts (.loose u) owner) (.measure F false)
  | mopFresh {Γ o ts tys F u own owner fam} : ts.length = tys.length →
      (∀ p ∈ ts.zip tys, Typed Γ p.1 p.2) → P.families[F]? = some fam → u < fam.units.length →
      OneFam o tys → T.opTy o (tys.map (baseTy T)) (.scalar T.number) →
      (own = .static ∧ fam.static = true) ∨ (own = .self ∧ fam.owner = Γ.def_) →
      Typed Γ (.mop o ts (.fresh F u own) owner) (.measure F true)
  | mopFreshTerm {Γ o ts tys F u t fam} : ts.length = tys.length →
      (∀ p ∈ ts.zip tys, Typed Γ p.1 p.2) → P.families[F]? = some fam → u < fam.units.length →
      OneFam o tys → T.opTy o (tys.map (baseTy T)) (.scalar T.number) → Typed Γ t (.inst [fam.owner]) →
      Typed Γ (.mop o ts (.fresh F u .term) (some t)) (.measure F true)
  /-- Folds over measures (ordered, so `min` and `max` need no further condition): `min`
  and `max` pick an element and keep its unit and owner (one origin), `sum` and `avg` keep
  the first element's family, unit and owner; over values of origin `several` each drops
  the owner in a literal unit. -/
  | mfoldPickKeep {Γ k l b body x zero te F s} : (k = .min ∨ k = .max) → Typed Γ l (.list te) →
      (P.binders[b]?).isSome → Typed (Γ.push b te) body (.measure F s) →
      Typed Γ (.mfold k l b body (.keep x) zero) (.measure F s)
  | mfoldPickLoose {Γ k l b body u zero te F s fam} : (k = .min ∨ k = .max) →
      Typed Γ l (.list te) → (P.binders[b]?).isSome → Typed (Γ.push b te) body (.measure F s) →
      P.families[F]? = some fam → u < fam.units.length → (∀ t, fam.units[u]? = some (.term t) → False) →
      Typed Γ (.mfold k l b body (.loose u) zero) (.measure F false)
  | mfoldSumKeep {Γ l b body x z te F s} : Typed Γ l (.list te) → (P.binders[b]?).isSome →
      Typed (Γ.push b te) body (.measure F s) → Typed Γ z (.measure F true) → ZeroLit P pr F z →
      Typed Γ (.mfold .sum l b body (.keep x) (some z)) (.measure F s)
  | mfoldSumLoose {Γ l b body u z te F s s' fam} : Typed Γ l (.list te) → (P.binders[b]?).isSome →
      Typed (Γ.push b te) body (.measure F s) → Typed Γ z (.measure F s') → ZeroLit P pr F z →
      P.families[F]? = some fam → u < fam.units.length → (∀ t, fam.units[u]? = some (.term t) → False) →
      Typed Γ (.mfold .sum l b body (.loose u) (some z)) (.measure F false)
  | mfoldAvgKeep {Γ l b body x zero te F s} : Typed Γ l (.list te) → (P.binders[b]?).isSome →
      Typed (Γ.push b te) body (.measure F s) →
      Typed Γ (.mfold .avg l b body (.keep x) zero) (.measure F s)
  | mfoldAvgLoose {Γ l b body u zero te F s fam} : Typed Γ l (.list te) → (P.binders[b]?).isSome →
      Typed (Γ.push b te) body (.measure F s) → P.families[F]? = some fam →
      u < fam.units.length → (∀ t, fam.units[u]? = some (.term t) → False) →
      Typed Γ (.mfold .avg l b body (.loose u) zero) (.measure F false)
  /-- Ranges of measures (`CORE.md` 4.1, 7.11): a range of two measures of one family,
  sized when both ends are; its lower or upper end; whether a measure of its family lies
  in it. A span is a conversion of the difference of the ends. -/
  | mopRange {Γ a b F s₁ s₂} : Typed Γ a (.measure F s₁) → Typed Γ b (.measure F s₂) →
      Typed Γ (.mop .rangeOf [a, b] .range none) (.mrange F (s₁ && s₂))
  | mopBound {Γ o r up F s} : (up = false ∧ o = .lower) ∨ (up = true ∧ o = .upper) →
      Typed Γ r (.mrange F s) → Typed Γ (.mop o [r] (.bound up) none) (.measure F s)
  | mopMember {Γ x r F s₁ s₂} : Typed Γ x (.measure F s₁) → Typed Γ r (.mrange F s₂) →
      Typed Γ (.mop .inRange [x, r] .member none) .bool

end Typing

/-! ## Typing of values -/

/-- An argument thunk that is a literal sized by the instance it binds, or a range of two. -/
def IsCalleeArg (e : Lazy S) : Prop := ∃ fr t, e = .eval fr t ∧ IsCallee t

/-- Such an argument of an instance of `d`, at its parameter's type. -/
def CalleeArg (P : Program S K) (pr : Prim S K) (T : PrimTyping K) (d : Nat) (e : Lazy S)
    (ty : Ty K) : Prop :=
  ∃ fr t, e = .eval fr t ∧ CalleeLit P pr T d t ty

mutual
  /-- A value of a type. -/
  inductive HasTy (P : Program S K) (pr : Prim S K) (T : PrimTyping K) (root : Nat) :
      Value S → Ty K → Prop
    | bool (b : Bool) : HasTy P pr T root (.bool b) .bool
    | scalar {s k} : pr.fits s k = true → HasTy P pr T root (.scalar s) (.scalar k)
    | list {es t} : (∀ e ∈ es, LazyTy P pr T root e t) → HasTy P pr T root (.list es) (.list t)
    | inst {i ds} : InstOK P pr T root i → i.def_ ∈ ds → HasTy P pr T root (.inst i) (.inst ds)
    /-- A measure of a family and unit, owned by an instance of the family's owner; a sized
    one has an owner unless the family is static. -/
    | meas {q F u w s fam} : P.families[F]? = some fam → u < fam.units.length →
        pr.fits q T.number = true →
        (∀ i, w = some i → InstOK P pr T root i) → (∀ i, w = some i → i.def_ = fam.owner) →
        (s = true → fam.static = true ∨ w.isSome) →
        HasTy P pr T root (.meas q F u w) (.measure F s)
    /-- A range of measures: both ends of its family, sized when it is. The order of the
    ends is not part of the type (`range_ordered`). -/
    | mrange {lo hi F s} : HasTy P pr T root lo (.measure F s) → HasTy P pr T root hi (.measure F s) →
        HasTy P pr T root (.mrange lo hi) (.mrange F s)

  /-- A thunk of a type: a typed outcome, a typed term in a typed frame, or a global
  typed in the root's context `root`. -/
  inductive LazyTy (P : Program S K) (pr : Prim S K) (T : PrimTyping K) (root : Nat) :
      Lazy S → Ty K → Prop
    | val {v t} : HasTy P pr T root v t → LazyTy P pr T root (.ready (.val v)) t
    | veto {r t} : r ≠ .bug → LazyTy P pr T root (.ready (.veto r)) t
    | eval {fr Γ term t} : FrameOK P pr T root fr Γ → Typed P pr T Γ term t →
        LazyTy P pr T root (.eval fr term) t
    | global {term t} : Typed P pr T ⟨root, []⟩ term t → LazyTy P pr T root (.global term) t

  /-- An instance of an existing definition, whose arguments are typed at their
  parameters' types and whose outer bindings cover every implicit at its type. -/
  inductive InstOK (P : Program S K) (pr : Prim S K) (T : PrimTyping K) (root : Nat) :
      Inst S → Prop
    | mk {d path args outer} (dd : Def S K) : P.defs[d]? = some dd →
        (∀ j e pd, (j, e) ∈ args → dd.params[j]? = some pd → ¬ IsCalleeArg e →
          LazyTy P pr T root e pd.ty) →
        (∀ j e pd, (j, e) ∈ args → dd.params[j]? = some pd → IsCalleeArg e →
          CalleeArg P pr T d e pd.ty) →
        (∀ g t, implTy P g = some t → (lookup outer g).isSome) →
        (∀ g t e, implTy P g = some t → lookup outer g = some e → LazyTy P pr T root e t) →
        InstOK P pr T root (.mk d path args outer)

  /-- A frame of a context: its instance is of the context's definition, its bindings
  cover every implicit at its type, and its element binders match the context's. -/
  inductive FrameOK (P : Program S K) (pr : Prim S K) (T : PrimTyping K) (root : Nat) :
      Frame S → TyCtx K → Prop
    | mk {i env bs path Γ} : InstOK P pr T root i → i.def_ = Γ.def_ →
        (∀ g t, implTy P g = some t → (lookup env g).isSome) →
        (∀ g t e, implTy P g = some t → lookup env g = some e → LazyTy P pr T root e t) →
        (∀ b t, lookup Γ.binders.reverse b = some t → (lookup bs.reverse b).isSome) →
        (∀ b t e, lookup Γ.binders.reverse b = some t → lookup bs.reverse b = some e →
          LazyTy P pr T root e t) →
        FrameOK P pr T root (.mk i env bs path) Γ
end

section Defs

variable (P : Program S K) (pr : Prim S K) (T : PrimTyping K) (root : Nat)

/-- An outcome of a type: a value of the type, or a veto other than `bug`. -/
def OutTy (o : Outcome S) (ty : Ty K) : Prop :=
  match o with
  | .val v => HasTy P pr T root v ty
  | .veto r => r ≠ .bug

/-- What a primitive returns, for a result of type `ty`: never `bug`. -/
def PrimOK (po : PrimOut S) (ty : Ty K) : Prop :=
  match po with
  | .ok v => HasTy P pr T root v ty
  | .computation => True
  | .bug => False

/-- An evaluator that is type sound on every typed term in every typed frame. -/
def EvOK (ev : Frame S → Term S → Analysis S) : Prop :=
  ∀ fr Γ t ty, FrameOK P pr T root fr Γ → Typed P pr T Γ t ty → OutTy P pr T root (ev fr t).outcome ty

/-- A parameter's kind agrees with its type: the rows of `rd` are a list of instances
of `rd`, which exists, and a list parameter has a list type. -/
structure ParamOK (d : Nat) (pd : ParamDecl S K) : Prop where
  rows : ∀ rd, pd.kind = .rows rd → pd.ty = .list (.inst [rd]) ∧ (P.defs[rd]?).isSome
  list : pd.kind = .list → ∃ t, pd.ty = .list t
  /-- A measure or range parameter's request value is sized by its origin, its own
  instance, or no owner for a static family. -/
  measure : ∀ F s, (pd.ty = .measure F s ∨ pd.ty = .mrange F s) → ∃ fam, P.families[F]? = some fam ∧
    (∀ t, pd.origin = some t → Typed P pr T ⟨d, []⟩ t (.inst [fam.owner])) ∧
    (pd.origin = none → fam.static = true ∨ fam.owner = d)

/-- A well-typed program, with root definition `root`: every definition's parameters,
defaults, predicate bounds, results and providers are typed in its context, and every
implicit's root binding is typed. -/
structure WTProgram : Prop where
  params : ∀ (d : Nat) (dd : Def S K) pd, P.defs[d]? = some dd → pd ∈ dd.params → ParamOK P pr T d pd
  /-- Every family has an owner; a literal scale is a number, a scale term is a number in
  its owner's context. -/
  families : ∀ (F : Nat) (fam : Family S), P.families[F]? = some fam → (P.defs[fam.owner]?).isSome ∧
    (∀ (u : Nat) (sc : S), fam.units[u]? = some (Scale.lit sc) → pr.fits sc T.number = true) ∧
    (∀ (u : Nat) (t : Term S), fam.units[u]? = some (Scale.term t) →
      Typed P pr T ⟨fam.owner, []⟩ t (.scalar T.number))
  defaults : ∀ (d : Nat) (dd : Def S K) pd t, P.defs[d]? = some dd → pd ∈ dd.params → pd.default = some t →
    Typed P pr T ⟨d, []⟩ t pd.ty
  /-- A bound may have any type: `compare` and `equal` read values they cannot compare
  as a failed predicate. -/
  bounds : ∀ (d : Nat) (dd : Def S K) pd t, P.defs[d]? = some dd → pd ∈ dd.params →
    t ∈ (pd.preds.map predBounds).flatten → ∃ ty, Typed P pr T ⟨d, []⟩ t ty
  results : ∀ (d : Nat) (dd : Def S K) r, P.defs[d]? = some dd → r ∈ dd.results → Typed P pr T ⟨d, []⟩ r.body r.ty
  providers : ∀ (d : Nat) (dd : Def S K) g t ty, P.defs[d]? = some dd → (g, t) ∈ dd.providers →
    implTy P g = some ty → Typed P pr T ⟨d, []⟩ t ty
  now : ∀ ty, (RootBinding.now, ty) ∈ P.implicits → ty = .scalar T.date
  effective : ∀ ty, (RootBinding.effective, ty) ∈ P.implicits → ty = .scalar T.date
  global : ∀ t ty, (RootBinding.global t, ty) ∈ P.implicits → Typed P pr T ⟨root, []⟩ t ty
  root : (P.defs[root]?).isSome

/-- The contract of the primitives (`CORE.md` 8) that type soundness needs. -/
structure PrimSound : Prop where
  /-- Operators take and return booleans and scalars. -/
  base : ∀ o tys ty, T.opTy o tys ty → (∀ t ∈ tys, t.isBase = true) ∧ ty.isBase = true
  /-- An operator applied to values of its argument types never returns `bug`. -/
  apply_ne_bug : ∀ o tys ty vs, T.opTy o tys ty → vs.length = tys.length →
    (∀ p ∈ vs.zip tys, fitsTy pr p.1 p.2 = true) → pr.apply o vs ≠ .bug
  /-- Its value is of the result type. -/
  apply_ok : ∀ o tys ty vs v, T.opTy o tys ty → vs.length = tys.length →
    (∀ p ∈ vs.zip tys, fitsTy pr p.1 p.2 = true) → pr.apply o vs = .ok v →
    fitsTy pr v ty = true
  /-- Placing a scalar in a zone keeps its kind. -/
  place : ∀ s k z, pr.fits s k = true → pr.fits (pr.place s z) k = true
  ofNat : ∀ n, pr.fits (pr.ofNat n) T.number = true
  /-- Arithmetic on numbers gives numbers. -/
  addS : ∀ a b c, pr.fits a T.number = true → pr.fits b T.number = true → pr.addS a b = some c →
    pr.fits c T.number = true
  mulS : ∀ a b c, pr.fits a T.number = true → pr.fits b T.number = true → pr.mulS a b = some c →
    pr.fits c T.number = true
  divS : ∀ a b c, pr.fits a T.number = true → pr.fits b T.number = true → pr.divS a b = some c →
    pr.fits c T.number = true
  number : ∀ a, pr.number a = true → pr.fits a T.number = true

/-- The request instant is a date. -/
structure RootOK (C : Ctx S) : Prop where
  now : pr.fits C.now T.date = true
  effective : pr.fits C.effective T.date = true

end Defs

/-! ## Lemmas on lookups and strict operators -/

section Generic

theorem lookup_nil {α : Type} (k : Nat) : lookup ([] : List (Nat × α)) k = none := rfl

theorem lookup_cons {α : Type} (a : Nat) (x : α) (l : List (Nat × α)) (k : Nat) :
    lookup ((a, x) :: l) k = if a = k then some x else lookup l k := by
  unfold lookup
  rw [List.find?_cons]
  by_cases h : a = k
  · simp [h]
  · have : (a == k) = false := by simpa using h
    simp only [this, h, ite_false]

theorem lookup_mem {α : Type} {l : List (Nat × α)} {k : Nat} {v : α} (h : lookup l k = some v) :
    (k, v) ∈ l := by
  induction l with
  | nil => simp [lookup_nil] at h
  | cons p l ih =>
    obtain ⟨a, x⟩ := p
    rw [lookup_cons] at h
    split at h
    · rename_i ha
      cases h
      subst ha
      exact List.mem_cons_self
    · exact List.mem_cons_of_mem _ (ih h)

theorem lookup_append {α : Type} (l₁ l₂ : List (Nat × α)) (k : Nat) :
    lookup (l₁ ++ l₂) k = match lookup l₁ k with
      | some v => some v
      | none => lookup l₂ k := by
  induction l₁ with
  | nil => rfl
  | cons p l ih =>
    obtain ⟨a, x⟩ := p
    rw [List.cons_append, lookup_cons, lookup_cons]
    by_cases h : a = k
    · simp [h]
    · simp only [h, ite_false]
      exact ih

/-- Entry `g` of a list indexed from `n` by `zipIdx`. -/
theorem lookup_zipIdx {α β : Type} (f : α → β) :
    ∀ (l : List α) (n g : Nat) (x : α), l[g]? = some x →
      lookup ((l.zipIdx n).map (fun (b, i) => (i, f b))) (n + g) = some (f x) := by
  intro l
  induction l with
  | nil => intro n g x h; simp at h
  | cons a l ih =>
    intro n g x h
    rw [List.zipIdx_cons, List.map_cons, lookup_cons]
    cases g with
    | zero =>
      simp only [List.getElem?_cons_zero, Option.some.injEq] at h
      subst h
      simp
    | succ g =>
      simp only [List.getElem?_cons_succ] at h
      have hne : n ≠ n + (g + 1) := by omega
      simp only [hne, ite_false]
      have := ih (n + 1) g x h
      rw [show n + (g + 1) = n + 1 + g by omega]
      exact this

theorem vetoOf_reason : ∀ {os : List (Outcome S)} {r : Reason}, vetoOf os = some r →
    r.isMissing = true ∨ Outcome.veto r ∈ os := by
  intro os
  induction os with
  | nil => intro r h; simp [vetoOf] at h
  | cons o os ih =>
    intro r h
    cases o with
    | val v =>
      simp only [vetoOf] at h
      rcases ih h with h' | h'
      · exact Or.inl h'
      · exact Or.inr (List.mem_cons_of_mem _ h')
    | veto r0 =>
      simp only [vetoOf] at h
      split at h
      · split at h
        · split at h
          · cases h
            exact Or.inl rfl
          · rename_i r' hr' _
            cases h
            rcases ih hr' with h' | h'
            · exact Or.inl h'
            · exact Or.inr (List.mem_cons_of_mem _ h')
        · cases h
          exact Or.inr List.mem_cons_self
      · cases h
        exact Or.inr List.mem_cons_self

theorem allVals_eq : ∀ {os : List (Outcome S)} {vs : List (Value S)}, allVals os = some vs →
    os = vs.map Outcome.val := by
  intro os
  induction os with
  | nil => intro vs h; simp [allVals] at h; subst h; rfl
  | cons o os ih =>
    intro vs h
    cases o with
    | val v =>
      simp only [allVals, Option.map_eq_some_iff] at h
      obtain ⟨ws, hws, rfl⟩ := h
      simp [ih hws]
    | veto r => simp [allVals] at h

/-- Values read from outcomes: each comes from an element. -/
theorem vals_of_map {α : Type} {xs : List α} {F : α → Outcome S} {vs : List (Value S)}
    {R : Value S → Prop} (h : xs.map F = vs.map Outcome.val)
    (hr : ∀ x ∈ xs, ∀ v, F x = .val v → R v) : ∀ v ∈ vs, R v := by
  intro v hv
  have : Outcome.val v ∈ xs.map F := by rw [h]; exact List.mem_map_of_mem hv
  obtain ⟨x, hx, hfx⟩ := List.mem_map.1 this
  exact hr x hx v hfx

/-- Values read from outcomes, pointwise with a list of types. -/
theorem vals_zip {α : Type} {R : Value S → Ty K → Prop} {F : α → Outcome S} :
    ∀ {xs : List α} {tys : List (Ty K)} {vs : List (Value S)},
      xs.map F = vs.map Outcome.val → xs.length = tys.length →
      (∀ p ∈ xs.zip tys, ∀ v, F p.1 = .val v → R v p.2) →
      vs.length = tys.length ∧ ∀ p ∈ vs.zip tys, R p.1 p.2 := by
  intro xs
  induction xs with
  | nil =>
    intro tys vs h hl _
    cases vs with
    | nil => cases tys with
      | nil => simp
      | cons _ _ => simp at hl
    | cons _ _ => simp at h
  | cons x xs ih =>
    intro tys vs h hl hr
    cases vs with
    | nil => simp at h
    | cons v vs =>
      cases tys with
      | nil => simp at hl
      | cons ty tys =>
        simp only [List.map_cons, List.cons.injEq] at h
        simp only [List.length_cons, Nat.add_right_cancel_iff] at hl
        obtain ⟨ih1, ih2⟩ := ih h.2 hl (fun p hp => hr p (List.mem_cons_of_mem _ hp))
        refine ⟨by simp [ih1], fun p hp => ?_⟩
        simp only [List.zip_cons_cons, List.mem_cons] at hp
        rcases hp with rfl | hp
        · exact hr (x, ty) List.mem_cons_self v h.1
        · exact ih2 p hp

theorem exists_zip {α β : Type} : ∀ {xs : List α} {ys : List β} {x : α}, x ∈ xs →
    xs.length = ys.length → ∃ y, (x, y) ∈ xs.zip ys := by
  intro xs
  induction xs with
  | nil => intro ys x hx; simp at hx
  | cons a xs ih =>
    intro ys x hx hl
    cases ys with
    | nil => simp at hl
    | cons b ys =>
      simp only [List.length_cons, Nat.add_right_cancel_iff] at hl
      simp only [List.mem_cons] at hx
      rcases hx with rfl | hx
      · exact ⟨b, by simp⟩
      · obtain ⟨y, hy⟩ := ih hx hl
        exact ⟨y, by simp [hy]⟩

end Generic

section Prims

variable (pr : Prim S K)

theorem holds_ne_bug (v : Value S) (p : Pred S) (bs : List (Value S))
    (h : bs.length = (predBounds p).length) : holds pr v p bs ≠ .bug := by
  cases p with
  | minimum t =>
    match bs, h with
    | [b], _ =>
      simp only [holds]
      split <;> simp
  | maximum t =>
    match bs, h with
    | [b], _ =>
      simp only [holds]
      split <;> simp
  | options ts =>
    simp only [holds]
    split
    · split <;> simp
    · simp

theorem checkPreds_ne_bug (v : Value S) :
    ∀ (preds : List (Pred S)) (bs : List (Value S)),
      bs.length = ((preds.map predBounds).flatten).length → checkPreds pr v preds bs ≠ .bug := by
  intro preds
  induction preds with
  | nil =>
    intro bs h
    cases bs with
    | nil => simp [checkPreds]
    | cons _ _ => simp at h
  | cons p ps ih =>
    intro bs h
    simp only [List.map_cons, List.flatten_cons, List.length_append] at h
    simp only [checkPreds]
    have hw : (bs.take (predBounds p).length).length = (predBounds p).length := by
      rw [List.length_take]; omega
    split
    · exact ih _ (by rw [List.length_drop]; omega)
    · simp
    · rename_i hb
      exact absurd hb (holds_ne_bug pr v p _ hw)

end Prims

/-! ## Lemmas on typed values, outcomes and combinators -/

section Values

variable {P : Program S K} {pr : Prim S K} {T : PrimTyping K} {root : Nat}

theorem InstOK.elim {i : Inst S} (h : InstOK P pr T root i) :
    ∃ dd, P.defs[i.def_]? = some dd ∧
      (∀ j e pd, (j, e) ∈ i.args → dd.params[j]? = some pd → ¬ IsCalleeArg e →
        LazyTy P pr T root e pd.ty) ∧
      (∀ j e pd, (j, e) ∈ i.args → dd.params[j]? = some pd → IsCalleeArg e →
        CalleeArg P pr T i.def_ e pd.ty) ∧
      (∀ g t, implTy P g = some t → (lookup i.outer g).isSome) ∧
      (∀ g t e, implTy P g = some t → lookup i.outer g = some e → LazyTy P pr T root e t) := by
  cases h with
  | mk dd hd ha hc hs ht => exact ⟨dd, hd, ha, hc, hs, ht⟩

theorem FrameOK.inst {fr : Frame S} {Γ : TyCtx K} (h : FrameOK P pr T root fr Γ) :
    InstOK P pr T root fr.inst := by
  cases h with
  | mk hi _ _ _ _ _ => exact hi

theorem FrameOK.def_eq {fr : Frame S} {Γ : TyCtx K} (h : FrameOK P pr T root fr Γ) :
    fr.inst.def_ = Γ.def_ := by
  cases h with
  | mk _ hd _ _ _ _ => exact hd

theorem FrameOK.env_some {fr : Frame S} {Γ : TyCtx K} (h : FrameOK P pr T root fr Γ) :
    ∀ g t, implTy P g = some t → (lookup fr.env g).isSome := by
  cases h with
  | mk _ _ hs _ _ _ => exact hs

theorem FrameOK.env_ty {fr : Frame S} {Γ : TyCtx K} (h : FrameOK P pr T root fr Γ) :
    ∀ g t e, implTy P g = some t → lookup fr.env g = some e → LazyTy P pr T root e t := by
  cases h with
  | mk _ _ _ ht _ _ => exact ht

theorem FrameOK.bind_some {fr : Frame S} {Γ : TyCtx K} (h : FrameOK P pr T root fr Γ) :
    ∀ b t, lookup Γ.binders.reverse b = some t → (lookup fr.binders.reverse b).isSome := by
  cases h with
  | mk _ _ _ _ hs _ => exact hs

theorem FrameOK.bind_ty {fr : Frame S} {Γ : TyCtx K} (h : FrameOK P pr T root fr Γ) :
    ∀ b t e, lookup Γ.binders.reverse b = some t → lookup fr.binders.reverse b = some e →
      LazyTy P pr T root e t := by
  cases h with
  | mk _ _ _ _ _ ht => exact ht

theorem OutTy.ne_bug {o : Outcome S} {ty : Ty K} (h : OutTy P pr T root o ty) : o ≠ .veto .bug := by
  intro he
  subst he
  exact h rfl

theorem outTy_mk {o : Outcome S} {ty : Ty K} {opn ask dflt : List Key}
    (h : OutTy P pr T root o ty) : OutTy P pr T root (mk o opn ask dflt).outcome ty := h

theorem outTy_veto {r : Reason} {ty : Ty K} (h : r ≠ .bug) :
    OutTy P pr T root (.veto r : Outcome S) ty := h

theorem hasTy_of_fitsTy {v : Value S} {ty : Ty K} (h : fitsTy pr v ty = true) :
    HasTy P pr T root v ty := by
  cases v <;> cases ty <;> simp [fitsTy] at h
  · exact HasTy.bool _
  · exact HasTy.scalar h

theorem fitsTy_of_hasTy {v : Value S} {ty : Ty K} (h : HasTy P pr T root v ty)
    (hb : ty.isBase = true) : fitsTy pr v ty = true := by
  cases h with
  | bool b => rfl
  | scalar hs => exact hs
  | list _ => simp [Ty.isBase] at hb
  | inst _ _ => simp [Ty.isBase] at hb
  | meas _ _ _ _ _ _ => simp [Ty.isBase] at hb
  | mrange _ _ => simp [Ty.isBase] at hb

theorem primOutcome_ok {po : PrimOut S} {ty : Ty K} (h : PrimOK P pr T root po ty) :
    OutTy P pr T root (primOutcome po) ty := by
  cases po with
  | ok v => exact h
  | computation => exact outTy_veto (by simp)
  | bug => exact h.elim

theorem strict_ok {as : List (Analysis S)} {f : List (Value S) → Outcome S} {ty : Ty K}
    (h : ∀ a ∈ as, a.outcome ≠ .veto .bug)
    (hf : ∀ vs, as.map Analysis.outcome = vs.map Outcome.val → OutTy P pr T root (f vs) ty) :
    OutTy P pr T root (strict as f).outcome ty := by
  show OutTy P pr T root (combine (as.map Analysis.outcome) f) ty
  unfold combine
  split
  · rename_i r hr
    refine outTy_veto ?_
    rcases vetoOf_reason hr with hm | hm
    · intro hb; subst hb; simp [Reason.isMissing] at hm
    · obtain ⟨a, ha, hao⟩ := List.mem_map.1 hm
      intro hb
      subst hb
      exact h a ha hao
  · rename_i hn
    obtain ⟨vs, hvs⟩ := allVals_of_vetoOf_none hn
    rw [hvs]
    exact hf vs (allVals_eq hvs)

theorem dependent_ok {sel : Analysis S} {g : Value S → Analysis S} {ts ty : Ty K}
    (hs : OutTy P pr T root sel.outcome ts)
    (hg : ∀ v, sel.outcome = .val v → HasTy P pr T root v ts → OutTy P pr T root (g v).outcome ty) :
    OutTy P pr T root (dependent sel (restOf sel g)).outcome ty := by
  show OutTy P pr T root (restOf sel g).outcome ty
  unfold restOf
  split
  · rename_i v hv
    rw [hv] at hs
    exact hg v hv hs
  · rename_i r hr
    rw [hr]
    rw [hr] at hs
    exact hs

theorem junctionOutcome_cases (a : Bool) (os : List (Outcome S)) :
    (∃ b, junctionOutcome a os = .val (.bool b)) ∨ junctionOutcome a os ∈ os := by
  unfold junctionOutcome
  split
  · exact Or.inl ⟨_, rfl⟩
  · split
    · rename_i o ho
      exact Or.inr (List.mem_of_find?_eq_some ho)
    · exact Or.inl ⟨_, rfl⟩

theorem junction_ok (a : Bool) {as : List (Analysis S)}
    (h : ∀ x ∈ as, OutTy P pr T root x.outcome .bool) :
    OutTy P pr T root (junction a as).outcome .bool := by
  show OutTy P pr T root (junctionOutcome a (as.map Analysis.outcome)) .bool
  rcases junctionOutcome_cases a (as.map Analysis.outcome) with ⟨b, hb⟩ | hm
  · rw [hb]; exact HasTy.bool b
  · obtain ⟨x, hx, hxo⟩ := List.mem_map.1 hm
    rw [← hxo]
    exact h x hx

theorem chooseA_ok {c b d : Analysis S} {ty : Ty K} (hc : OutTy P pr T root c.outcome .bool)
    (hb : OutTy P pr T root b.outcome ty) (hd : OutTy P pr T root d.outcome ty) :
    OutTy P pr T root (chooseA c b d).outcome ty := by
  rw [chooseA_outcome]
  unfold chooseOutcome
  split
  · exact hb
  · exact hd
  · rename_i v h1 h2 h3
    rw [h3] at hc
    cases hc with
    | bool x =>
      cases x
      · exact absurd rfl h2
      · exact absurd rfl h1
  · rename_i r hr
    rw [hr] at hc
    exact hc

theorem findA_ok {ty : Ty K} : ∀ (ps : List (Analysis S × Analysis S)),
    (∀ p ∈ ps, OutTy P pr T root p.1.outcome .bool ∧ OutTy P pr T root p.2.outcome ty) →
    OutTy P pr T root (findA ps).outcome ty := by
  intro ps
  induction ps with
  | nil => intro _; exact outTy_veto (by simp)
  | cons p ps ih =>
    intro h
    exact chooseA_ok (h p List.mem_cons_self).1 (h p List.mem_cons_self).2
      (ih fun q hq => h q (List.mem_cons_of_mem _ hq))

theorem refineA_ok {v : Analysis S} {bounds : List (Analysis S)} {key : Option Key}
    {preds : List (Pred S)} {ty : Ty K} (hv : OutTy P pr T root v.outcome ty)
    (hb : ∀ a ∈ bounds, a.outcome ≠ .veto .bug)
    (hlen : bounds.length = ((preds.map predBounds).flatten).length) :
    OutTy P pr T root (refineA pr v bounds key preds).outcome ty := by
  unfold refineA
  split
  · exact hv
  · split
    · rename_i x hx
      apply strict_ok
      · intro a ha
        simp only [List.mem_cons] at ha
        rcases ha with rfl | ha
        · rw [hx]; simp
        · exact hb a ha
      · intro vs hvs
        cases vs with
        | nil => simp at hvs
        | cons w ws =>
          simp only [List.map_cons, List.cons.injEq] at hvs
          have hw : v.outcome = .val w := hvs.1
          rw [hw] at hv
          have hl : ws.length = ((preds.map predBounds).flatten).length := by
            rw [← hlen]
            have := congrArg List.length hvs.2
            simpa using this.symm
          simp only [refineOutcome]
          have hne := checkPreds_ne_bug pr w preds ws hl
          split
          · exact hv
          · exact outTy_veto (by simp)
          · exact outTy_veto (by simp)
          · rename_i hc
            exact absurd hc hne
    · exact hv

end Values

/-! ## Typed frames -/

section Frames

variable {P : Program S K} {pr : Prim S K} {T : PrimTyping K} {C : Ctx S}

theorem hasTy_place (hps : PrimSound pr T) {v : Value S} {ty : Ty K}
    (h : fitsTy pr v ty = true) : HasTy P pr T C.root (placeValue pr C v) ty := by
  cases v <;> cases ty <;> simp [fitsTy] at h
  · exact HasTy.bool _
  · exact HasTy.scalar (hps.place _ _ _ h)

theorem rootEnv_lookup {g : Nat} {ty : Ty K} (h : implTy P g = some ty) :
    ∃ b, (b, ty) ∈ P.implicits ∧ lookup (rootEnv P pr C) g = some (rootLazy pr C b) := by
  unfold implTy at h
  obtain ⟨⟨b, ty'⟩, hx, he⟩ := Option.map_eq_some_iff.1 h
  simp only at he
  subst he
  refine ⟨b, List.mem_of_getElem? hx, ?_⟩
  have := lookup_zipIdx (fun b : RootBinding S × Ty K => rootLazy pr C b.1) P.implicits 0 g _ hx
  rw [Nat.zero_add] at this
  exact this

theorem rootLazy_ok (hwt : WTProgram P pr T C.root) (hps : PrimSound pr T)
    (hroot : RootOK pr T C) {b : RootBinding S} {ty : Ty K} (hm : (b, ty) ∈ P.implicits) :
    LazyTy P pr T C.root (rootLazy pr C b) ty := by
  cases b with
  | now =>
    rw [hwt.now ty hm]
    exact LazyTy.val (HasTy.scalar (hps.place _ _ _ hroot.now))
  | effective =>
    rw [hwt.effective ty hm]
    exact LazyTy.val (HasTy.scalar (hps.place _ _ _ hroot.effective))
  | global t => exact LazyTy.global (hwt.global t ty hm)

theorem rootInst_ok (hwt : WTProgram P pr T C.root) (hps : PrimSound pr T)
    (hroot : RootOK pr T C) : InstOK P pr T C.root (rootInst P pr C) := by
  obtain ⟨dd, hdd⟩ := Option.isSome_iff_exists.1 hwt.root
  refine InstOK.mk dd hdd (by intro j e pd h; cases h) (by intro j e pd h; cases h) ?_ ?_
  · intro g t h
    obtain ⟨b, _, hl⟩ := rootEnv_lookup (pr := pr) (C := C) h
    simp [hl]
  · intro g t e h he
    obtain ⟨b, hm, hl⟩ := rootEnv_lookup (pr := pr) (C := C) h
    rw [hl] at he
    cases he
    exact rootLazy_ok hwt hps hroot hm

theorem rootProvider_ok (hwt : WTProgram P pr T C.root) (hps : PrimSound pr T)
    (hroot : RootOK pr T C) : FrameOK P pr T C.root (rootProvider P pr C) ⟨C.root, []⟩ := by
  have hi := rootInst_ok hwt hps hroot
  obtain ⟨_, _, _, _, hs, ht⟩ := hi.elim
  exact FrameOK.mk hi rfl hs ht (by intro b t h; simp [lookup_nil] at h)
    (by intro b t e h; simp [lookup_nil] at h)

theorem instFrame_ok (hwt : WTProgram P pr T C.root) {i : Inst S} {dd : Def S K}
    (hi : InstOK P pr T C.root i) (hd : P.defs[i.def_]? = some dd) :
    FrameOK P pr T C.root (instFrame i dd) ⟨i.def_, []⟩ := by
  obtain ⟨_, _, _, _, hos, hot⟩ := hi.elim
  have hpf : FrameOK P pr T C.root (Frame.mk i i.outer [] i.path) ⟨i.def_, []⟩ :=
    FrameOK.mk hi rfl hos hot (by intro b t h; simp [lookup_nil] at h)
      (by intro b t e h; simp [lookup_nil] at h)
  unfold instFrame
  refine FrameOK.mk hi rfl ?_ ?_ (by intro b t h; simp [lookup_nil] at h)
    (by intro b t e h; simp [lookup_nil] at h)
  · intro g t h
    rw [lookup_append]
    split
    · simp
    · exact hos g t h
  · intro g t e h he
    rw [lookup_append] at he
    split at he
    · rename_i e' he'
      cases he
      obtain ⟨⟨g', t'⟩, hm, heq⟩ := List.mem_map.1 (lookup_mem he')
      simp only [Prod.mk.injEq] at heq
      obtain ⟨rfl, rfl⟩ := heq
      exact LazyTy.eval hpf (hwt.providers _ dd _ t' t hd hm h)
    · exact hot g t e h he

theorem elementFrame_ok {fr : Frame S} {Γ : TyCtx K} {b : Nat} {e : Lazy S} {te : Ty K}
    (path : Key) (h : FrameOK P pr T C.root fr Γ) (he : LazyTy P pr T C.root e te) :
    FrameOK P pr T C.root (Frame.mk fr.inst fr.env (fr.binders ++ [(b, e)]) path) (Γ.push b te) := by
  refine FrameOK.mk h.inst h.def_eq h.env_some h.env_ty ?_ ?_
  · intro b' t ht
    simp only [TyCtx.push, List.reverse_append, List.reverse_cons, List.reverse_nil,
      List.nil_append, List.cons_append] at ht ⊢
    rw [lookup_cons] at ht ⊢
    by_cases hb : b = b'
    · simp [hb]
    · simp only [hb, ite_false] at ht ⊢
      exact h.bind_some b' t ht
  · intro b' t e' ht he'
    simp only [TyCtx.push, List.reverse_append, List.reverse_cons, List.reverse_nil,
      List.nil_append, List.cons_append] at ht he'
    rw [lookup_cons] at ht he'
    by_cases hb : b = b'
    · simp only [hb, ite_true, Option.some.injEq] at ht he'
      subst ht he'
      exact he
    · simp only [hb, ite_false] at ht he'
      exact h.bind_ty b' t e' ht he'

theorem elementFrames_ok {fr : Frame S} {Γ : TyCtx K} {name : String} {b : Nat}
    {es : List (Lazy S)} {te : Ty K} (h : FrameOK P pr T C.root fr Γ)
    (hes : ∀ e ∈ es, LazyTy P pr T C.root e te) :
    ∀ f ∈ elementFrames fr name b es, FrameOK P pr T C.root f (Γ.push b te) := by
  intro f hf
  unfold elementFrames at hf
  obtain ⟨⟨e, i⟩, hm, rfl⟩ := List.mem_map.1 hf
  have hmem : e ∈ es := by
    obtain ⟨_, h2, h3⟩ := List.mem_zipIdx hm
    rw [h3]
    apply List.getElem_mem
  exact elementFrame_ok _ h (hes e hmem)

end Frames

/-! ## Primitives and the outcomes of list operators -/

section Ops

variable {P : Program S K} {pr : Prim S K} {T : PrimTyping K} {root : Nat}

theorem apply_ok (hps : PrimSound pr T) {o : Op} {tys : List (Ty K)} {ty : Ty K}
    {vs : List (Value S)} (ho : T.opTy o tys ty) (hl : vs.length = tys.length)
    (hv : ∀ p ∈ vs.zip tys, HasTy P pr T root p.1 p.2) : PrimOK P pr T root (pr.apply o vs) ty := by
  have hb := hps.base o tys ty ho
  have hf : ∀ p ∈ vs.zip tys, fitsTy pr p.1 p.2 = true :=
    fun p hp => fitsTy_of_hasTy (hv p hp) (hb.1 _ (List.of_mem_zip hp).2)
  cases h : pr.apply o vs with
  | ok v => exact hasTy_of_fitsTy (hps.apply_ok o tys ty vs v ho hl hf h)
  | computation => trivial
  | bug => exact hps.apply_ne_bug o tys ty vs ho hl hf h

theorem accStep_ok (hps : PrimSound pr T) {k : FoldKind} {ty : Ty K} {zero : Option S}
    (hk : FoldOK pr T k ty zero) {w x : Value S} (hw : HasTy P pr T root w ty)
    (hx : HasTy P pr T root x ty) : PrimOK P pr T root (accStep pr k w x) ty := by
  have h2 : ∀ p ∈ [w, x].zip [ty, ty], HasTy P pr T root p.1 p.2 := by
    intro p hp
    simp only [List.zip_cons_cons, List.zip_nil_right, List.mem_cons, List.not_mem_nil,
      or_false] at hp
    rcases hp with rfl | rfl
    · exact hw
    · exact hx
  cases k with
  | sum => exact apply_ok hps hk.1 rfl h2
  | avg => exact apply_ok hps hk.1 rfl h2
  | product => exact apply_ok hps hk rfl h2
  | min =>
    simp only [accStep]
    split
    · exact hx
    · exact hw
    · trivial
  | max =>
    simp only [accStep]
    split
    · exact hx
    · exact hw
    · trivial
  | count => exact hk.elim
  | any => exact hk.elim
  | all => exact hk.elim

theorem foldl_accStep_ok (hps : PrimSound pr T) {k : FoldKind} {ty : Ty K} {zero : Option S}
    (hk : FoldOK pr T k ty zero) : ∀ (xs : List (Value S)) (acc : PrimOut S),
      PrimOK P pr T root acc ty → (∀ x ∈ xs, HasTy P pr T root x ty) →
      PrimOK P pr T root (xs.foldl (fun acc x => bindP acc (accStep pr k · x)) acc) ty := by
  intro xs
  induction xs with
  | nil => intro acc h _; exact h
  | cons x xs ih =>
    intro acc h hxs
    simp only [List.foldl_cons]
    apply ih _ _ (fun y hy => hxs y (List.mem_cons_of_mem _ hy))
    cases acc with
    | ok w => exact accStep_ok hps hk h (hxs x List.mem_cons_self)
    | computation => trivial
    | bug => exact h.elim

theorem accumulate_ok (hps : PrimSound pr T) {k : FoldKind} {ty : Ty K} {zero : Option S}
    (hk : FoldOK pr T k ty zero) (vs : List (Value S)) (hvs : ∀ v ∈ vs, HasTy P pr T root v ty) :
    OutTy P pr T root (accumulate pr k zero vs) ty := by
  cases vs with
  | nil =>
    cases k with
    | sum =>
      obtain ⟨_, z, hz, hzt⟩ := hk
      subst hz
      exact hasTy_of_fitsTy hzt
    | count => exact hk.elim
    | any => exact hk.elim
    | all => exact hk.elim
    | _ => exact outTy_veto (by simp)
  | cons v vs =>
    have htot := foldl_accStep_ok hps hk vs (.ok v) (hvs v List.mem_cons_self)
      (fun x hx => hvs x (List.mem_cons_of_mem _ hx))
    cases k with
    | avg =>
      simp only [accumulate]
      apply primOutcome_ok
      revert htot
      generalize vs.foldl (fun acc x => bindP acc (accStep pr .avg · x)) (.ok v) = tot
      intro htot
      cases tot with
      | ok t =>
        apply apply_ok hps hk.2 rfl
        intro p hp
        simp only [List.zip_cons_cons, List.zip_nil_right, List.mem_cons, List.not_mem_nil,
          or_false] at hp
        rcases hp with rfl | rfl
        · exact htot
        · exact HasTy.scalar (hps.ofNat _)
      | computation => trivial
      | bug => exact htot.elim
    | count => exact hk.elim
    | any => exact hk.elim
    | all => exact hk.elim
    | _ => exact primOutcome_ok htot

theorem outTy_ite {c : Prop} [Decidable c] {a b : Outcome S} {ty : Ty K}
    (ha : c → OutTy P pr T root a ty) (hb : ¬c → OutTy P pr T root b ty) :
    OutTy P pr T root (if c then a else b) ty := by
  by_cases h : c
  · rw [ite_eq_left h]; exact ha h
  · rw [ite_eq_right h]; exact hb h

theorem filterOutcome_ok {es : List (Lazy S)} {keep : List (Value S)} {te : Ty K}
    (hes : ∀ e ∈ es, LazyTy P pr T root e te) :
    OutTy P pr T root (filterOutcome es keep) (.list te) := by
  refine HasTy.list ?_
  intro x hx
  obtain ⟨⟨e, kv⟩, hp, hf⟩ := List.mem_filterMap.1 hx
  have hex : e = x := by
    simp only at hf
    split at hf
    · cases hf; rfl
    · cases hf
  subst hex
  exact hes _ (List.of_mem_zip hp).1

theorem sortOutcome_ok {desc : Bool} {es : List (Lazy S)} {keys : List (Value S)} {te : Ty K}
    (hes : ∀ e ∈ es, LazyTy P pr T root e te) :
    OutTy P pr T root (sortOutcome pr desc es keys) (.list te) := by
  unfold sortOutcome
  dsimp only
  apply outTy_ite
  · intro _
    refine HasTy.list ?_
    intro x hx
    obtain ⟨p, hp, rfl⟩ := List.mem_map.1 hx
    exact hes _ (List.of_mem_zip (List.mem_mergeSort.1 hp)).1
  · intro _
    exact outTy_veto (by simp)

theorem topOutcome_ok {v₁ v₂ : Value S} {te : Ty K} {k : K}
    (h₁ : HasTy P pr T root v₁ (.list te)) (h₂ : HasTy P pr T root v₂ (.scalar k)) :
    OutTy P pr T root (topOutcome pr [v₁, v₂]) (.list te) := by
  cases h₁ with
  | list hes =>
    cases h₂ with
    | scalar _ =>
      simp only [topOutcome]
      split
      · exact HasTy.list (fun e he => hes e (List.mem_of_mem_take he))
      · exact outTy_veto (by simp)

theorem appendOutcome_ok {v₁ v₂ : Value S} {te : Ty K}
    (h₁ : HasTy P pr T root v₁ (.list te)) (h₂ : HasTy P pr T root v₂ (.list te)) :
    OutTy P pr T root (appendOutcome [v₁, v₂]) (.list te) := by
  cases h₁ with
  | list hes₁ =>
    cases h₂ with
    | list hes₂ =>
      refine HasTy.list ?_
      intro e he
      rcases List.mem_append.1 he with he | he
      · exact hes₁ e he
      · exact hes₂ e he

/-- A measure of a sized type has the type of every sizedness it implies. -/
theorem hasTy_meas_weaken {v : Value S} {F : Nat} {s s' : Bool}
    (h : HasTy P pr T root v (.measure F s)) (hs : s' = true → s = true) :
    HasTy P pr T root v (.measure F s') := by
  cases h with
  | meas a b c d e f => exact HasTy.meas a b c d e (fun h => f (hs h))

/-- A range of two measures of one family: its ends, in order of base magnitude. -/
theorem range_ok {o : Op} {w : Option (Inst S)} {a b : Value S} {F : Nat} {s₁ s₂ s : Bool}
    (ha : HasTy P pr T root a (.measure F s₁)) (hb : HasTy P pr T root b (.measure F s₂))
    (h₁ : s = true → s₁ = true) (h₂ : s = true → s₂ = true) :
    OutTy P pr T root (mopOutcome pr o .range w [a, b]) (.mrange F s) := by
  have ha' := hasTy_meas_weaken ha h₁
  have hb' := hasTy_meas_weaken hb h₂
  cases ha
  cases hb
  simp only [mopOutcome]
  split
  · exact HasTy.mrange hb' ha'
  · exact HasTy.mrange ha' hb'
  · exact outTy_veto (by simp)

theorem rangeA_ok {lo hi : Analysis S} {F : Nat} {s₁ s₂ s : Bool}
    (hlo : OutTy P pr T root lo.outcome (.measure F s₁))
    (hhi : OutTy P pr T root hi.outcome (.measure F s₂)) (h₁ : s = true → s₁ = true)
    (h₂ : s = true → s₂ = true) : OutTy P pr T root (rangeA pr lo hi).outcome (.mrange F s) := by
  apply strict_ok
  · intro a ha
    simp only [List.mem_cons, List.not_mem_nil, or_false] at ha
    rcases ha with rfl | rfl
    · exact hlo.ne_bug
    · exact hhi.ne_bug
  · intro vs hvs
    rcases vs with _ | ⟨v₁, _ | ⟨v₂, _ | _⟩⟩ <;> simp at hvs
    rw [hvs.1] at hlo
    rw [hvs.2] at hhi
    exact range_ok hlo hhi h₁ h₂

end Ops

/-! ## `step` preserves type soundness -/

section Step

variable {P : Program S K} {pr : Prim S K} {T : PrimTyping K} {C : Ctx S} {σ : Request S}
  {ev : Frame S → Term S → Analysis S}

theorem force_ok (hwt : WTProgram P pr T C.root) (hps : PrimSound pr T) (hroot : RootOK pr T C)
    (hev : EvOK P pr T C.root ev) {e : Lazy S} {ty : Ty K} (he : LazyTy P pr T C.root e ty) :
    OutTy P pr T C.root (force P pr C ev e).outcome ty := by
  cases he with
  | val h => exact h
  | veto h => exact h
  | eval hfr ht => exact hev _ _ _ _ hfr ht
  | global ht => exact hev _ _ _ _ (rootProvider_ok hwt hps hroot) ht

/-! ### Measures -/

theorem static_lit {fam : Family S} (h : fam.static = true) {u : Nat} {t : Term S}
    (hu : fam.units[u]? = some (.term t)) : False := by
  unfold Family.static at h
  have := List.all_eq_true.1 h _ (List.mem_of_getElem? hu)
  simp at this

/-- The scale of a unit is a number: a literal, or the scale term in the owner's frame. -/
theorem scaleA_ok (hwt : WTProgram P pr T C.root) (hev : EvOK P pr T C.root ev) {F u : Nat}
    {w : Option (Inst S)} {fam : Family S} (hfam : P.families[F]? = some fam)
    (hu : u < fam.units.length) (hw : ∀ i, w = some i → InstOK P pr T C.root i)
    (hwd : ∀ i, w = some i → i.def_ = fam.owner)
    (hdyn : ∀ t, fam.units[u]? = some (.term t) → w.isSome) :
    OutTy P pr T C.root (scaleA P ev F u w).outcome (.scalar T.number) := by
  obtain ⟨hown, hlit, hterm⟩ := hwt.families F fam hfam
  obtain ⟨odd, hodd⟩ := Option.isSome_iff_exists.1 hown
  unfold scaleA
  rw [hfam]
  dsimp only
  split
  · rename_i sc hsc
    exact HasTy.scalar (hlit u sc hsc)
  · rename_i t ht
    split
    · rename_i i
      simp only [hwd i rfl, ↓reduceIte, hodd]
      have hfr := instFrame_ok hwt (hw i rfl) (by rw [hwd i rfl]; exact hodd)
      rw [hwd i rfl] at hfr
      exact hev _ _ _ _ hfr (hterm u t ht)
    · have := hdyn t ht
      simp at this
  · rename_i hn
    rw [List.getElem?_eq_getElem hu] at hn
    simp at hn

theorem sizedA_ok_gen (hwt : WTProgram P pr T C.root) (hps : PrimSound pr T)
    (hev : EvOK P pr T C.root ev) {n : S} {F u : Nat} {w : Option (Inst S)} {fam : Family S}
    (hfam : P.families[F]? = some fam) (hu : u < fam.units.length)
    (hn : pr.fits n T.number = true) (hw : ∀ i, w = some i → InstOK P pr T C.root i)
    (hwd : ∀ i, w = some i → i.def_ = fam.owner)
    (hscale : ∀ t, fam.units[u]? = some (.term t) → w.isSome) {sz : Bool}
    (hdyn : sz = true → fam.static = true ∨ w.isSome) :
    OutTy P pr T C.root (sizedA P pr ev n F u w).outcome (.measure F sz) := by
  have hsc := scaleA_ok hwt hev hfam hu hw hwd hscale
  apply strict_ok
  · intro a ha
    simp only [List.mem_singleton] at ha
    subst ha
    exact hsc.ne_bug
  · intro vs hvs
    cases vs with
    | nil => simp at hvs
    | cons v vs =>
      cases vs with
      | cons _ _ => simp at hvs
      | nil =>
        simp only [List.map_cons, List.map_nil, List.cons.injEq, and_true] at hvs
        rw [hvs] at hsc
        cases hsc with
        | scalar hs =>
          simp only [sizeOutcome]
          split
          · split
            · rename_i q hq
              exact HasTy.meas hfam hu (hps.mulS _ _ _ hn hs hq) hw hwd hdyn
            · exact outTy_veto (by simp)
          · exact outTy_veto (by simp)

theorem sizedA_ok (hwt : WTProgram P pr T C.root) (hps : PrimSound pr T)
    (hev : EvOK P pr T C.root ev) {n : S} {F u : Nat} {w : Option (Inst S)} {fam : Family S}
    (hfam : P.families[F]? = some fam) (hu : u < fam.units.length)
    (hn : pr.fits n T.number = true) (hw : ∀ i, w = some i → InstOK P pr T C.root i)
    (hwd : ∀ i, w = some i → i.def_ = fam.owner) (hdyn : fam.static = true ∨ w.isSome) :
    OutTy P pr T C.root (sizedA P pr ev n F u w).outcome (.measure F true) :=
  sizedA_ok_gen hwt hps hev hfam hu hn hw hwd (fun t ht => by
    rcases hdyn with hs | hs
    · exact (static_lit hs ht).elim
    · exact hs) (fun _ => hdyn)

/-- A literal of a type: sized by the frame's instance or a term's, or no owner. -/
theorem measLit_ok (hwt : WTProgram P pr T C.root) (hps : PrimSound pr T)
    (hev : EvOK P pr T C.root ev) {fr : Frame S} {Γ : TyCtx K} {n : S} {F u : Nat} {own : OwnKind}
    {o : Option (Term S)} {ty : Ty K} (hfr : FrameOK P pr T C.root fr Γ)
    (ht : Typed P pr T Γ (.measLit n F u own o) ty) :
    OutTy P pr T C.root (ownerA ev fr own o (fun w => sizedA P pr ev n F u w)).outcome ty := by
  cases ht with
  | measLitStatic hfam hst hu hn =>
    exact sizedA_ok hwt hps hev hfam hu hn (fun i h => by cases h) (fun i h => by cases h)
      (Or.inl hst)
  | measLitLoose hfam hlit hu hn =>
    exact sizedA_ok_gen hwt hps hev hfam hu hn (fun i h => by cases h) (fun i h => by cases h)
      (fun t ht => (hlit t ht).elim) (fun h => by cases h)
  | measLitSelf hfam hown hu hn =>
    simp only [ownerA]
    exact sizedA_ok hwt hps hev hfam hu hn (fun i h => by obtain rfl := Option.some_inj.1 h; exact hfr.inst)
      (fun i h => by obtain rfl := Option.some_inj.1 h; exact hfr.def_eq.trans hown.symm) (Or.inr rfl)
  | measLitTerm hfam hto hu hn =>
    simp only [ownerA]
    apply dependent_ok (hev _ _ _ _ hfr hto)
    intro v _ hv
    cases hv with
    | inst hi hm =>
      simp only [List.mem_singleton] at hm
      exact sizedA_ok hwt hps hev hfam hu hn (fun i' h => by cases h; exact hi)
        (fun i' h => by cases h; exact hm) (Or.inr rfl)

/-- A measure also has its family's unsized type. -/
theorem outTy_drop {o : Outcome S} {F : Nat} {s : Bool}
    (h : OutTy P pr T C.root o (.measure F s)) : OutTy P pr T C.root o (.measure F false) := by
  cases o with
  | veto r => exact h
  | val v =>
    cases h with
    | meas a b c d e f => exact HasTy.meas a b c d e (fun h => by cases h)

/-- A sized measure also has its family's unsized type. -/
theorem outTy_unsize {o : Outcome S} {F : Nat} {s : Bool}
    (h : OutTy P pr T C.root o (.measure F true)) : OutTy P pr T C.root o (.measure F s) := by
  cases o with
  | veto r => exact h
  | val v =>
    cases h with
    | meas a b c d e f => exact HasTy.meas a b c d e (fun _ => f rfl)

/-- The owner of a request value: the instance of the parameter's origin, the
parameter's own instance, or no owner for a static family. -/
theorem reqOwnerA_ok (hev : EvOK P pr T C.root ev) {fr : Frame S} {d : Nat}
    {pd : ParamDecl S K} {fam : Family S} {k : Option (Inst S) → Analysis S} {ty : Ty K}
    (hfr : FrameOK P pr T C.root fr ⟨d, []⟩)
    (horig : ∀ t, pd.origin = some t → Typed P pr T ⟨d, []⟩ t (.inst [fam.owner]))
    (hnone : pd.origin = none → fam.static = true ∨ fam.owner = d)
    (hk : ∀ w, (∀ i, w = some i → InstOK P pr T C.root i) → (∀ i, w = some i → i.def_ = fam.owner) →
      (fam.static = true ∨ w.isSome) → OutTy P pr T C.root (k w).outcome ty) :
    OutTy P pr T C.root (reqOwnerA ev fr pd fam k).outcome ty := by
  unfold reqOwnerA
  split
  · rename_i t ht
    apply dependent_ok (hev _ _ _ _ hfr (horig t ht))
    intro v _ hv
    cases hv with
    | inst hi hm =>
      simp only [List.mem_singleton] at hm
      exact hk _ (fun i' h => by obtain rfl := Option.some_inj.1 h; exact hi)
        (fun i' h => by obtain rfl := Option.some_inj.1 h; exact hm) (Or.inr rfl)
  · rename_i ht
    cases hst : fam.static
    · rcases hnone ht with h | h
      · rw [hst] at h; cases h
      · simp only [Bool.false_eq_true, ite_false]
        exact hk _ (fun i' h' => by obtain rfl := Option.some_inj.1 h'; exact hfr.inst)
          (fun i' h' => by obtain rfl := Option.some_inj.1 h'; exact hfr.def_eq.trans h.symm)
          (Or.inr rfl)
    · simp only [ite_true]
      exact hk _ (fun i' h => by cases h) (fun i' h => by cases h) (Or.inl hst)

/-- A request measure of a parameter's type, sized by the parameter's origin. -/
theorem reqMeasA_ok (hwt : WTProgram P pr T C.root) (hps : PrimSound pr T)
    (hev : EvOK P pr T C.root ev) {fr : Frame S} {d : Nat} {pd : ParamDecl S K} {n : S} {u : Nat}
    {key : Key} (hfr : FrameOK P pr T C.root fr ⟨d, []⟩) (hpd : ParamOK P pr T d pd) :
    OutTy P pr T C.root (reqMeasA P pr ev fr pd n u key).outcome pd.ty := by
  unfold reqMeasA
  split
  · rename_i F s hty
    obtain ⟨fam, hfam, horig, hnone⟩ := hpd.measure F s (Or.inl hty)
    rw [hty, hfam]
    dsimp only
    split
    · rename_i hc
      obtain ⟨hu, hn⟩ := hc
      exact reqOwnerA_ok hev hfr horig hnone (fun w hw hwd hs =>
        outTy_unsize (sizedA_ok hwt hps hev hfam hu (hps.number n hn) hw hwd hs))
    · exact outTy_veto (by simp)
  · exact outTy_veto (by simp)

/-- A request range of a parameter's type: both ends sized by the parameter's origin. -/
theorem reqMRangeA_ok (hwt : WTProgram P pr T C.root) (hps : PrimSound pr T)
    (hev : EvOK P pr T C.root ev) {fr : Frame S} {d : Nat} {pd : ParamDecl S K} {nlo nhi : S}
    {ulo uhi : Nat} {key : Key} (hfr : FrameOK P pr T C.root fr ⟨d, []⟩) (hpd : ParamOK P pr T d pd) :
    OutTy P pr T C.root (reqMRangeA P pr ev fr pd nlo ulo nhi uhi key).outcome pd.ty := by
  unfold reqMRangeA
  split
  · rename_i F s hty
    obtain ⟨fam, hfam, horig, hnone⟩ := hpd.measure F s (Or.inr hty)
    rw [hty, hfam]
    dsimp only
    split
    · rename_i hc
      obtain ⟨hlo, hhi, hnlo, hnhi⟩ := hc
      exact reqOwnerA_ok hev hfr horig hnone (fun w hw hwd hs =>
        rangeA_ok (sizedA_ok hwt hps hev hfam hlo (hps.number _ hnlo) hw hwd hs)
          (sizedA_ok hwt hps hev hfam hhi (hps.number _ hnhi) hw hwd hs) (fun _ => rfl) (fun _ => rfl))
    · exact outTy_veto (by simp)
  · exact outTy_veto (by simp)

/-- A conversion within a family; to a dynamic unit only of a value with an owner. -/
theorem convA_ok (hwt : WTProgram P pr T C.root) (hps : PrimSound pr T)
    (hev : EvOK P pr T C.root ev) {v : Value S} {F u : Nat} {toNum : Bool} {s : Bool}
    {fam : Family S} (hv : HasTy P pr T C.root v (.measure F s)) (hfam : P.families[F]? = some fam)
    (hu : u < fam.units.length) (hdyn : ∀ t, fam.units[u]? = some (.term t) → s = true) :
    OutTy P pr T C.root (convA P pr ev v F u toNum).outcome
      (if toNum then .scalar T.number else .measure F s) := by
  cases hv with
  | @meas q _ u0 w _ fam' hfam' hu0 hq hw hwd hs =>
    rw [hfam] at hfam'
    cases hfam'
    simp only [convA, ite_true]
    have hsc := scaleA_ok hwt hev hfam hu hw hwd (fun t ht => by
      rcases hs (hdyn t ht) with h | h
      · exact (static_lit h ht).elim
      · exact h)
    apply strict_ok
    · intro a ha
      simp only [List.mem_singleton] at ha
      subst ha
      exact hsc.ne_bug
    · intro vs hvs
      cases vs with
      | nil => simp at hvs
      | cons x vs =>
        cases vs with
        | cons _ _ => simp at hvs
        | nil =>
          simp only [List.map_cons, List.map_nil, List.cons.injEq, and_true] at hvs
          rw [hvs] at hsc
          cases hsc with
          | scalar hsf =>
            simp only [convOutcome]
            split
            · cases toNum
              · exact HasTy.meas hfam hu hq hw hwd hs
              · simp only [ite_true]
                split
                · rename_i x hx
                  exact HasTy.scalar (hps.divS _ _ _ hq hsf hx)
                · exact outTy_veto (by simp)
            · cases toNum <;> exact outTy_veto (by simp)

/-- A value's base magnitude has its type's base type. -/
theorem hasTy_base {v : Value S} {ty : Ty K} (h : HasTy P pr T root v ty) :
    HasTy P pr T root (base v) (baseTy T ty) := by
  cases h with
  | bool b => exact HasTy.bool b
  | scalar hs => exact HasTy.scalar hs
  | list hes => exact HasTy.list hes
  | inst hi hm => exact HasTy.inst hi hm
  | meas _ _ hq _ _ _ => exact HasTy.scalar hq
  | mrange hlo hhi => exact HasTy.mrange hlo hhi

theorem zip_base {vs : List (Value S)} {tys : List (Ty K)}
    (h : ∀ p ∈ vs.zip tys, HasTy P pr T root p.1 p.2) :
    ∀ p ∈ (vs.map base).zip (tys.map (baseTy T)), HasTy P pr T root p.1 p.2 := by
  intro p hp
  rw [List.zip_map] at hp
  obtain ⟨⟨v, ty⟩, hm, rfl⟩ := List.mem_map.1 hp
  exact hasTy_base (h _ hm)

theorem measFam_eq : ∀ {vs : List (Value S)} {tys : List (Ty K)}, vs.length = tys.length →
    (∀ p ∈ vs.zip tys, HasTy P pr T root p.1 p.2) → measFam vs = measFamTy tys := by
  intro vs
  induction vs with
  | nil => intro tys hl _; cases tys with
    | nil => rfl
    | cons _ _ => simp at hl
  | cons v vs ih =>
    intro tys hl h
    cases tys with
    | nil => simp at hl
    | cons ty tys =>
      have hv := h (v, ty) List.mem_cons_self
      have hrest := ih (by simpa using hl) (fun p hp => h p (List.mem_cons_of_mem _ hp))
      cases hv with
      | meas _ _ _ _ _ _ => rfl
      | bool _ => simpa [measFam, measFamTy] using hrest
      | scalar _ => simpa [measFam, measFamTy] using hrest
      | list _ => simpa [measFam, measFamTy] using hrest
      | inst _ _ => simpa [measFam, measFamTy] using hrest
      | mrange _ _ => simpa [measFam, measFamTy] using hrest

/-- A primitive's number as a measure of a family and unit, owned by `w`. -/
theorem wrapM_ok {po : PrimOut S} {F u : Nat} {w : Option (Inst S)} {s : Bool} {fam : Family S}
    (hpo : PrimOK P pr T root po (.scalar T.number)) (hfam : P.families[F]? = some fam)
    (hu : u < fam.units.length) (hw : ∀ i, w = some i → InstOK P pr T root i)
    (hwd : ∀ i, w = some i → i.def_ = fam.owner) (hs : s = true → fam.static = true ∨ w.isSome) :
    OutTy P pr T root (wrapM F u w po) (.measure F s) := by
  cases po with
  | ok v =>
    cases hpo with
    | scalar hq => exact HasTy.meas hfam hu hq hw hwd hs
  | computation => exact outTy_veto (by simp)
  | bug => exact hpo.elim

/-- The values of a strict list of typed analyses are typed. -/
theorem vals_typed {ts : List (Term S)} {tys : List (Ty K)} {fr : Frame S} {Γ : TyCtx K}
    (hev : EvOK P pr T C.root ev) (hfr : FrameOK P pr T C.root fr Γ) (hl : ts.length = tys.length)
    (hts : ∀ p ∈ ts.zip tys, Typed P pr T Γ p.1 p.2) {vs : List (Value S)}
    (hvs : (ts.map (ev fr)).map Analysis.outcome = vs.map Outcome.val) :
    vs.length = tys.length ∧ ∀ p ∈ vs.zip tys, HasTy P pr T C.root p.1 p.2 := by
  rw [List.map_map] at hvs
  exact vals_zip (R := HasTy P pr T C.root) hvs hl (fun p hp v hv => by
    have := hev _ _ _ _ hfr (hts p hp)
    simp only [Function.comp] at hv
    rw [hv] at this
    exact this)

theorem ops_ne_bug {ts : List (Term S)} {tys : List (Ty K)} {fr : Frame S} {Γ : TyCtx K}
    (hev : EvOK P pr T C.root ev) (hfr : FrameOK P pr T C.root fr Γ) (hl : ts.length = tys.length)
    (hts : ∀ p ∈ ts.zip tys, Typed P pr T Γ p.1 p.2) :
    ∀ a ∈ ts.map (ev fr), a.outcome ≠ .veto .bug := by
  intro a ha
  obtain ⟨t, htm, rfl⟩ := List.mem_map.1 ha
  obtain ⟨ty', hty'⟩ := exists_zip htm hl
  exact (hev _ _ _ _ hfr (hts _ hty')).ne_bug

/-- The sum of base magnitudes is a number. -/
theorem mtotal_fits (hps : PrimSound pr T) {F : Nat} {s : Bool} :
    ∀ (vs : List (Value S)) (acc x : S), pr.fits acc T.number = true →
      (∀ v ∈ vs, HasTy P pr T root v (.measure F s)) → mtotal pr acc vs = some x →
      pr.fits x T.number = true := by
  intro vs
  induction vs with
  | nil => intro acc x hacc _ h; simp [mtotal] at h; subst h; exact hacc
  | cons v vs ih =>
    intro acc x hacc hvs h
    have hv := hvs v List.mem_cons_self
    cases hv with
    | @meas q _ _ _ _ _ _ _ hq _ _ _ =>
      simp only [mtotal, baseOf] at h
      split at h
      · rename_i a ha
        exact ih a x (hps.addS _ _ _ hacc hq ha) (fun w hw => hvs w (List.mem_cons_of_mem _ hw)) h
      · cases h

theorem mpick_mem {k : FoldKind} : ∀ (vs : List (Value S)) (acc x : Value S),
    mpick pr k acc vs = some x → x = acc ∨ x ∈ vs := by
  intro vs
  induction vs with
  | nil => intro acc x h; simp [mpick] at h; exact Or.inl h.symm
  | cons y ys ih =>
    intro acc x h
    simp only [mpick] at h
    split at h
    · split at h
      · rcases ih y x h with rfl | hm
        · exact Or.inr List.mem_cons_self
        · exact Or.inr (List.mem_cons_of_mem _ hm)
      · rcases ih acc x h with hm | hm
        · exact Or.inl hm
        · exact Or.inr (List.mem_cons_of_mem _ hm)
    · cases h

/-- The element `min` or `max` picks has the type of the elements. -/
theorem mpick_ty {k : FoldKind} {v : Value S} {vs : List (Value S)} {ty : Ty K}
    (hvt : ∀ w ∈ v :: vs, HasTy P pr T C.root w ty) :
    ∀ x, mpick pr k v vs = some x → HasTy P pr T C.root x ty := by
  intro x hx
  rcases mpick_mem vs v x hx with rfl | hm
  · exact hvt _ List.mem_cons_self
  · exact hvt x (List.mem_cons_of_mem _ hm)

/-- An argument as its parameter reads it. -/

theorem argA_ok (hwt : WTProgram P pr T C.root) (hps : PrimSound pr T) (hroot : RootOK pr T C)
    (hev : EvOK P pr T C.root ev) {fr : Frame S} {e : Lazy S} {ty : Ty K}
    (hfr : FrameOK P pr T C.root fr ⟨fr.inst.def_, []⟩)
    (hl : ¬ IsCalleeArg e → LazyTy P pr T C.root e ty)
    (hc : IsCalleeArg e → CalleeArg P pr T fr.inst.def_ e ty) :
    OutTy P pr T C.root (argA P pr C ev fr e).outcome ty := by
  by_cases hce : IsCalleeArg e
  · obtain ⟨f, t, rfl, hct⟩ := hce
    obtain ⟨f', t', heq, hcl⟩ := hc ⟨f, t, rfl, hct⟩
    cases heq
    have hw : ∀ i, some fr.inst = some i → InstOK P pr T C.root i :=
      fun i h => by obtain rfl := Option.some_inj.1 h; exact hfr.inst
    rcases hcl with ⟨n, F, u, o, fam, s, rfl, hfam, hown, hu, hn, rfl⟩ |
      ⟨n₁, u₁, o₁, n₂, u₂, o₂, F, fam, s, rfl, hfam, hown, hu₁, hu₂, hn₁, hn₂, rfl⟩
    · simp only [argA]
      exact outTy_unsize (sizedA_ok hwt hps hev hfam hu hn hw
        (fun i h => by obtain rfl := Option.some_inj.1 h; exact hown.symm) (Or.inr rfl))
    · simp only [argA]
      have hwd : ∀ i, some fr.inst = some i → i.def_ = fam.owner :=
        fun i h => by obtain rfl := Option.some_inj.1 h; exact hown.symm
      exact rangeA_ok (sizedA_ok hwt hps hev hfam hu₁ hn₁ hw hwd (Or.inr rfl))
        (sizedA_ok hwt hps hev hfam hu₂ hn₂ hw hwd (Or.inr rfl)) (fun _ => rfl) (fun _ => rfl)
  · have hl' := hl hce
    unfold argA
    split
    · exact (hce ⟨_, _, rfl, IsCallee.lit _ _ _ _⟩).elim
    · exact (hce ⟨_, _, rfl, IsCallee.range _ _ _ _ _ _ _ _⟩).elim
    · exact force_ok hwt hps hroot hev hl'

theorem rowsA_ok (hwt : WTProgram P pr T C.root) (hev : EvOK P pr T C.root ev) {fr : Frame S}
    {d : Nat} {dd : Def S K} {pd : ParamDecl S K} {rd : Nat}
    (hfr : FrameOK P pr T C.root fr ⟨d, []⟩) (hd : P.defs[d]? = some dd) (hpd : pd ∈ dd.params)
    (hk : pd.kind = .rows rd) : OutTy P pr T C.root (rowsA σ ev fr pd rd).outcome pd.ty := by
  obtain ⟨hty, hrd⟩ := (hwt.params d dd pd hd hpd).rows rd hk
  obtain ⟨rdd, hrdd⟩ := Option.isSome_iff_exists.1 hrd
  unfold rowsA
  dsimp only
  split
  · rw [hty]
    refine HasTy.list ?_
    intro e he
    obtain ⟨r, _, rfl⟩ := List.mem_map.1 he
    exact LazyTy.val (HasTy.inst (InstOK.mk rdd hrdd (by intro j e pd h; simp at h)
      (by intro j e pd h; simp at h) hfr.env_some hfr.env_ty) (List.mem_singleton_self _))
  · exact outTy_veto (by simp)
  · exact outTy_veto (by simp)
  · exact outTy_veto (by simp)
  · split
    · rename_i t ht
      exact hev _ _ _ _ hfr (hwt.defaults d dd pd t hd hpd ht)
    · rw [hty]
      exact HasTy.list (by simp)

theorem paramA_ok (hwt : WTProgram P pr T C.root) (hps : PrimSound pr T) (hroot : RootOK pr T C)
    (hev : EvOK P pr T C.root ev) {fr : Frame S} {d i : Nat} {dd : Def S K} {pd : ParamDecl S K}
    (hfr : FrameOK P pr T C.root fr ⟨d, []⟩) (hd : P.defs[d]? = some dd)
    (hi : dd.params[i]? = some pd) :
    OutTy P pr T C.root (paramA P pr C σ ev fr pd i).outcome pd.ty := by
  have hpd := List.mem_of_getElem? hi
  have hbounds : ∀ a ∈ ((pd.preds.map predBounds).flatten).map (ev fr), a.outcome ≠ .veto .bug := by
    intro a ha
    obtain ⟨t, ht, rfl⟩ := List.mem_map.1 ha
    obtain ⟨ty', hty'⟩ := hwt.bounds d dd pd t hd hpd ht
    exact (hev _ _ _ _ hfr hty').ne_bug
  have hlen : (((pd.preds.map predBounds).flatten).map (ev fr)).length =
      ((pd.preds.map predBounds).flatten).length := List.length_map _
  obtain ⟨dd', hd', hargs, hcal, _, _⟩ := hfr.inst.elim
  have hdef : fr.inst.def_ = d := hfr.def_eq
  rw [hdef, hd] at hd'
  cases hd'
  unfold paramA
  dsimp only
  split
  · rename_i rd hk
    exact rowsA_ok hwt hev hfr hd hpd hk
  · split
    · rename_i arg harg
      have hfr' : FrameOK P pr T C.root fr ⟨fr.inst.def_, []⟩ := by rw [hdef]; exact hfr
      refine refineA_ok (argA_ok hwt hps hroot hev hfr' (hargs i arg pd (lookup_mem harg) hi) ?_)
        hbounds hlen
      intro hc
      have := hcal i arg pd (lookup_mem harg) hi hc
      exact this
    · split
      · rename_i v hv
        split
        · rename_i hfit
          exact refineA_ok (hasTy_place hps hfit) hbounds hlen
        · exact outTy_veto (by simp)
      · exact outTy_veto (by simp)
      · exact refineA_ok (reqMeasA_ok hwt hps hev hfr (hwt.params d dd pd hd hpd)) hbounds hlen
      · exact refineA_ok (reqMRangeA_ok hwt hps hev hfr (hwt.params d dd pd hd hpd)) hbounds hlen
      · split
        · rename_i t ht
          exact refineA_ok (hev _ _ _ _ hfr (hwt.defaults d dd pd t hd hpd ht)) hbounds hlen
        · rename_i hk
          obtain ⟨t, ht⟩ := (hwt.params d dd pd hd hpd).list hk
          rw [ht]
          exact HasTy.list (by simp)
        · exact outTy_veto (by simp)

theorem member_ok (hwt : WTProgram P pr T C.root) {fr : Frame S} {Γ : TyCtx K} {d : Nat}
    {dd : Def S K} {k : Def S K → Frame S → Analysis S} {ty : Ty K}
    (hfr : FrameOK P pr T C.root fr Γ) (hd : d = Γ.def_) (hdd : P.defs[d]? = some dd)
    (hk : FrameOK P pr T C.root (instFrame fr.inst dd) ⟨d, []⟩ →
      OutTy P pr T C.root (k dd (instFrame fr.inst dd)).outcome ty) :
    OutTy P pr T C.root (member P fr d k).outcome ty := by
  have hdef : fr.inst.def_ = d := hfr.def_eq.trans hd.symm
  unfold member
  rw [ite_eq_left hdef.symm, hdd]
  apply hk
  have := instFrame_ok hwt hfr.inst (by rw [hdef]; exact hdd)
  rw [hdef] at this
  exact this

theorem listOp_ok {fr : Frame S} {l : Term S} {b : Nat} {te ty : Ty K}
    {k : List (Lazy S) → List (Frame S) → Analysis S}
    (hl : OutTy P pr T C.root (ev fr l).outcome (.list te)) (hb : (P.binders[b]?).isSome)
    (hk : ∀ es name, P.binders[b]? = some name → (∀ e ∈ es, LazyTy P pr T C.root e te) →
      OutTy P pr T C.root (k es (elementFrames fr name b es)).outcome ty) :
    OutTy P pr T C.root (listOp P ev fr l b k).outcome ty := by
  unfold listOp
  apply dependent_ok hl
  intro v _ hv
  cases hv with
  | list hes =>
    obtain ⟨name, hn⟩ := Option.isSome_iff_exists.1 hb
    simp only [hn]
    exact hk _ name hn hes

theorem selectA_ok (hev : EvOK P pr T C.root ev) {fr : Frame S} {Γ : TyCtx K} {instant : S}
    {ty : Ty K} (hfr : FrameOK P pr T C.root fr Γ) :
    ∀ (cands : List (Option S × Term S)) (chosen : Option (Term S)),
      (∀ c ∈ cands, Typed P pr T Γ c.2 ty) → (∀ t, chosen = some t → Typed P pr T Γ t ty) →
      OutTy P pr T C.root (selectA pr C ev fr instant cands chosen).outcome ty := by
  intro cands
  induction cands with
  | nil =>
    intro chosen _ hc
    cases chosen with
    | some t => exact hev _ _ _ _ hfr (hc t rfl)
    | none => exact outTy_veto (by simp)
  | cons c cands ih =>
    intro chosen hcs hc
    obtain ⟨start, t⟩ := c
    have ht : Typed P pr T Γ t ty := hcs _ List.mem_cons_self
    have hrest := fun c hc => hcs c (List.mem_cons_of_mem _ hc)
    cases start with
    | none => exact ih (some t) hrest (fun t' h => by cases h; exact ht)
    | some st =>
      simp only [selectA]
      split
      · exact ih chosen hrest hc
      · exact ih (some t) hrest (fun t' h => by cases h; exact ht)
      · exact outTy_veto (by simp)

theorem choose_ok (hev : EvOK P pr T C.root ev) {fr : Frame S} {Γ : TyCtx K} {ty : Ty K}
    (hfr : FrameOK P pr T C.root fr Γ) :
    ∀ (bs : List (Term S × Term S)) (acc : Analysis S),
      (∀ p ∈ bs, Typed P pr T Γ p.1 .bool) → (∀ p ∈ bs, Typed P pr T Γ p.2 ty) →
      OutTy P pr T C.root acc.outcome ty →
      OutTy P pr T C.root (bs.foldl (fun acc (c, b) => chooseA (ev fr c) (ev fr b) acc) acc).outcome ty := by
  intro bs
  induction bs with
  | nil => intro acc _ _ h; exact h
  | cons p bs ih =>
    intro acc hc hb h
    simp only [List.foldl_cons]
    exact ih _ (fun q hq => hc q (List.mem_cons_of_mem _ hq))
      (fun q hq => hb q (List.mem_cons_of_mem _ hq))
      (chooseA_ok (hev _ _ _ _ hfr (hc p List.mem_cons_self))
        (hev _ _ _ _ hfr (hb p List.mem_cons_self)) h)

theorem step_ok (hwt : WTProgram P pr T C.root) (hps : PrimSound pr T) (hroot : RootOK pr T C)
    (hev : EvOK P pr T C.root ev) : EvOK P pr T C.root (step P pr C σ ev) := by
  intro fr Γ t ty hfr ht
  have hbody : ∀ {frs : List (Frame S)} {body : Term S} {Γ' : TyCtx K} {ty' : Ty K},
      (∀ f ∈ frs, FrameOK P pr T C.root f Γ') → Typed P pr T Γ' body ty' →
      ∀ a ∈ frs.map (ev · body), OutTy P pr T C.root a.outcome ty' := by
    intro frs body Γ' ty' hfrs hb a ha
    obtain ⟨f, hf, rfl⟩ := List.mem_map.1 ha
    exact hev _ _ _ _ (hfrs f hf) hb
  cases ht with
  | litBool b => exact HasTy.bool b
  | litScalar hs => exact HasTy.scalar (hps.place _ _ _ hs)
  | veto m => exact outTy_veto (by simp)
  | param hd hdd hi =>
    simp only [step]
    exact member_ok hwt hfr hd hdd (fun hifr => by
      simp only [hi]
      exact paramA_ok hwt hps hroot hev hifr hdd hi)
  | result hd hdd hi =>
    simp only [step]
    exact member_ok hwt hfr hd hdd (fun hifr => by
      simp only [hi]
      exact hev _ _ _ _ hifr (hwt.results _ _ _ hdd (List.mem_of_getElem? hi)))
  | rows hd hdd hi hk =>
    simp only [step]
    exact member_ok hwt hfr hd hdd (fun hifr => by
      simp only [hi, hk]
      exact rowsA_ok hwt hev hifr hdd (List.mem_of_getElem? hi) hk)
  | bound hb =>
    simp only [step]
    obtain ⟨e, he⟩ := Option.isSome_iff_exists.1 (hfr.bind_some _ _ hb)
    rw [he]
    exact force_ok hwt hps hroot hev (hfr.bind_ty _ _ _ hb he)
  | implicit hg =>
    simp only [step]
    obtain ⟨e, he⟩ := Option.isSome_iff_exists.1 (hfr.env_some _ _ hg)
    rw [he]
    exact force_ok hwt hps hroot hev (hfr.env_ty _ _ _ hg he)
  | project hr _ hsome hft =>
    simp only [step]
    apply dependent_ok (hev _ _ _ _ hfr hr)
    intro v _ hv
    cases hv with
    | inst hi hmem =>
      obtain ⟨dd, hdd, _⟩ := hi.elim
      obtain ⟨ft, hft'⟩ := Option.isSome_iff_exists.1 (hsome _ hmem dd hdd)
      simp only [hdd, hft']
      exact hev _ _ _ _ (instFrame_ok hwt hi hdd) (hft _ hmem dd ft hdd hft')
  | apply hdd hmem hargs hcal hprov =>
    simp only [step]
    refine HasTy.inst (InstOK.mk _ hdd ?_ ?_ ?_ ?_) hmem
    · intro j e pd hm hpd hnc
      obtain ⟨⟨j', t⟩, hm', heq⟩ := List.mem_map.1 hm
      simp only [Prod.mk.injEq] at heq
      obtain ⟨rfl, rfl⟩ := heq
      exact LazyTy.eval hfr (hargs _ hm' pd hpd (fun h => hnc ⟨fr, _, rfl, h⟩))
    · intro j e pd hm hpd hc
      obtain ⟨⟨j', t⟩, hm', heq⟩ := List.mem_map.1 hm
      simp only [Prod.mk.injEq] at heq
      obtain ⟨rfl, rfl⟩ := heq
      obtain ⟨f, t', he, hct⟩ := hc
      cases he
      exact ⟨fr, _, rfl, hcal _ hm' pd hpd hct⟩
    · intro g t' hg
      rw [lookup_append]
      split
      · simp
      · exact hfr.env_some g t' hg
    · intro g t' e hg he
      rw [lookup_append] at he
      split at he
      · rename_i e' he'
        cases he
        obtain ⟨⟨g', t⟩, hm', heq⟩ := List.mem_map.1 (lookup_mem he')
        simp only [Prod.mk.injEq] at heq
        obtain ⟨rfl, rfl⟩ := heq
        exact LazyTy.eval hfr (hprov _ hm' t' hg)
      · exact hfr.env_ty g t' e hg he
  | select hk hc =>
    simp only [step]
    apply dependent_ok (hev _ _ _ _ hfr hk)
    intro v _ hv
    cases hv with
    | scalar _ => exact selectA_ok hev hfr _ none hc (by simp)
  | op hl hts ho =>
    simp only [step]
    apply strict_ok
    · intro a ha
      obtain ⟨t, htm, rfl⟩ := List.mem_map.1 ha
      obtain ⟨ty', hty'⟩ := exists_zip htm hl
      exact (hev _ _ _ _ hfr (hts _ hty')).ne_bug
    · intro vs hvs
      rw [List.map_map] at hvs
      obtain ⟨hl', hz⟩ := vals_zip (R := HasTy P pr T C.root) hvs hl (fun p hp v hv => by
        have := hev _ _ _ _ hfr (hts p hp)
        simp only [Function.comp] at hv
        rw [hv] at this
        exact this)
      exact primOutcome_ok (apply_ok hps ho hl' hz)
  | @opVeto _ o ts _ hne hts =>
    simp only [step]
    apply strict_ok
    · intro a ha
      obtain ⟨t, htm, rfl⟩ := List.mem_map.1 ha
      exact (hev _ _ _ _ hfr (hts t htm .bool)).ne_bug
    · intro vs hvs
      exfalso
      obtain ⟨t0, ht0⟩ := List.exists_mem_of_ne_nil _ hne
      have hm : (ev fr t0).outcome ∈ (ts.map (ev fr)).map Analysis.outcome :=
        List.mem_map.2 ⟨ev fr t0, List.mem_map.2 ⟨t0, ht0, rfl⟩, rfl⟩
      rw [hvs] at hm
      obtain ⟨v, -, heq⟩ := List.mem_map.1 hm
      have h1 := hev _ _ _ _ hfr (hts t0 ht0 .bool)
      have h2 := hev _ _ _ _ hfr (hts t0 ht0 (.list .bool))
      rw [← heq] at h1 h2
      simp only [OutTy] at h1 h2
      cases h1 <;> cases h2
  | and hts =>
    simp only [step]
    exact junction_ok false (fun x hx => by
      obtain ⟨t, ht, rfl⟩ := List.mem_map.1 hx
      exact hev _ _ _ _ hfr (hts t ht))
  | or hts =>
    simp only [step]
    exact junction_ok true (fun x hx => by
      obtain ⟨t, ht, rfl⟩ := List.mem_map.1 hx
      exact hev _ _ _ _ hfr (hts t ht))
  | choose hd hc hb =>
    simp only [step]
    exact choose_ok hev hfr _ _ hc hb (hev _ _ _ _ hfr hd)
  | isVeto _ => exact HasTy.bool _
  | listLit hts =>
    simp only [step]
    refine HasTy.list ?_
    intro e he
    obtain ⟨t, ht, rfl⟩ := List.mem_map.1 he
    exact LazyTy.eval hfr (hts t ht)
  | emptyList => exact HasTy.list (by simp)
  | map hl hb hbd =>
    simp only [step]
    apply listOp_ok (hev _ _ _ _ hfr hl) hb
    intro es name _ hes
    refine HasTy.list ?_
    intro e he
    obtain ⟨f, hf, rfl⟩ := List.mem_map.1 he
    exact LazyTy.eval (elementFrames_ok hfr hes f hf) hbd
  | foldCount hl hb =>
    simp only [step]
    apply listOp_ok (hev _ _ _ _ hfr hl) hb
    intro es name _ _
    exact HasTy.scalar (hps.ofNat _)
  | foldAny hl hb hbd =>
    simp only [step]
    apply listOp_ok (hev _ _ _ _ hfr hl) hb
    intro es name _ hes
    exact junction_ok true (hbody (elementFrames_ok (name := name) hfr hes) hbd)
  | foldAll hl hb hbd =>
    simp only [step]
    apply listOp_ok (hev _ _ _ _ hfr hl) hb
    intro es name _ hes
    exact junction_ok false (hbody (elementFrames_ok (name := name) hfr hes) hbd)
  | @fold _ k l b body zero te _ hl hb hbd hk =>
    simp only [step]
    apply listOp_ok (hev _ _ _ _ hfr hl) hb
    intro es name _ hes
    have hb' := hbody (elementFrames_ok (name := name) hfr hes) hbd
    have hstrict : OutTy P pr T C.root
        (strict ((elementFrames fr name b es).map (ev · body)) (accumulate pr k zero)).outcome ty := by
      apply strict_ok
      · intro a ha
        exact (hb' a ha).ne_bug
      · intro vs hvs
        exact accumulate_ok hps hk vs (vals_of_map hvs (fun a ha v hv => by
          have := hb' a ha
          rw [hv] at this
          exact this))
    cases k with
    | count => exact hk.elim
    | any => exact hk.elim
    | all => exact hk.elim
    | _ => exact hstrict
  | filter hl hb hbd =>
    simp only [step]
    apply listOp_ok (hev _ _ _ _ hfr hl) hb
    intro es name _ hes
    have hb' := hbody (elementFrames_ok (name := name) hfr hes) hbd
    apply strict_ok
    · intro a ha
      exact (hb' a ha).ne_bug
    · intro vs _
      exact filterOutcome_ok hes
  | sort hl hb hbd _ =>
    simp only [step]
    apply listOp_ok (hev _ _ _ _ hfr hl) hb
    intro es name _ hes
    have hb' := hbody (elementFrames_ok (name := name) hfr hes) hbd
    apply strict_ok
    · intro a ha
      exact (hb' a ha).ne_bug
    · intro vs _
      exact sortOutcome_ok hes
  | find hl hb hbd =>
    simp only [step]
    apply listOp_ok (hev _ _ _ _ hfr hl) hb
    intro es name _ hes
    apply findA_ok
    intro p hp
    obtain ⟨q, hq, rfl⟩ := List.mem_map.1 hp
    have hq' := List.of_mem_zip hq
    exact ⟨hev _ _ _ _ (elementFrames_ok hfr hes _ hq'.2) hbd,
      force_ok hwt hps hroot hev (hes _ hq'.1)⟩
  | first hl =>
    simp only [step]
    apply dependent_ok (hev _ _ _ _ hfr hl)
    intro v _ hv
    cases hv with
    | @list es _ hes =>
      cases es with
      | nil => exact outTy_veto (by simp)
      | cons e _ => exact force_ok hwt hps hroot hev (hes e List.mem_cons_self)
  | last hl =>
    simp only [step]
    apply dependent_ok (hev _ _ _ _ hfr hl)
    intro v _ hv
    cases hv with
    | list hes =>
      simp only []
      split
      · rename_i e he
        exact force_ok hwt hps hroot hev (hes e (List.mem_of_getLast? he))
      · exact outTy_veto (by simp)
  | top hl hc =>
    simp only [step]
    apply strict_ok
    · intro a ha
      simp only [List.mem_cons, List.not_mem_nil, or_false] at ha
      rcases ha with rfl | rfl
      · exact (hev _ _ _ _ hfr hl).ne_bug
      · exact (hev _ _ _ _ hfr hc).ne_bug
    · intro vs hvs
      rcases vs with _ | ⟨v₁, _ | ⟨v₂, _ | _⟩⟩ <;> simp at hvs
      have h₁ := hev _ _ _ _ hfr hl
      have h₂ := hev _ _ _ _ hfr hc
      rw [hvs.1] at h₁
      rw [hvs.2] at h₂
      exact topOutcome_ok h₁ h₂
  | append hl hr =>
    simp only [step]
    apply strict_ok
    · intro a ha
      simp only [List.mem_cons, List.not_mem_nil, or_false] at ha
      rcases ha with rfl | rfl
      · exact (hev _ _ _ _ hfr hl).ne_bug
      · exact (hev _ _ _ _ hfr hr).ne_bug
    · intro vs hvs
      rcases vs with _ | ⟨v₁, _ | ⟨v₂, _ | _⟩⟩ <;> simp at hvs
      have h₁ := hev _ _ _ _ hfr hl
      have h₂ := hev _ _ _ _ hfr hr
      rw [hvs.1] at h₁
      rw [hvs.2] at h₂
      exact appendOutcome_ok h₁ h₂
  | measLitStatic hfam hst hu hn =>
    simp only [step]
    exact measLit_ok hwt hps hev hfr (Typed.measLitStatic hfam hst hu hn)
  | measLitLoose hfam hlit hu hn =>
    simp only [step]
    exact measLit_ok hwt hps hev hfr (Typed.measLitLoose hfam hlit hu hn)
  | measLitSelf hfam hown hu hn =>
    simp only [step]
    exact measLit_ok hwt hps hev hfr (Typed.measLitSelf hfam hown hu hn)
  | measLitTerm hfam hto hu hn =>
    simp only [step]
    exact measLit_ok hwt hps hev hfr (Typed.measLitTerm hfam hto hu hn)
  | conv he hfam hu hdyn =>
    simp only [step]
    apply dependent_ok (hev _ _ _ _ hfr he)
    intro v _ hv
    exact convA_ok hwt hps hev hv hfam hu hdyn
  | mopPlain hl hts _ ho =>
    simp only [step]
    apply strict_ok (ops_ne_bug hev hfr hl hts)
    intro vs hvs
    obtain ⟨hl', hz⟩ := vals_typed hev hfr hl hts hvs
    exact primOutcome_ok (apply_ok hps ho (by simp [hl']) (zip_base hz))
  | @mopKeep _ o ts tys k _ F s hl hts hk _ ho =>
    simp only [step]
    apply strict_ok (ops_ne_bug hev hfr hl hts)
    intro vs hvs
    obtain ⟨hl', hz⟩ := vals_typed hev hfr hl hts hvs
    have hpo := apply_ok hps ho (by simp [hl']) (zip_base hz)
    simp only [mopOutcome]
    obtain ⟨hkt, hkeq⟩ := List.getElem?_eq_some_iff.1 hk
    have hkv : k < vs.length := by omega
    have hvk := hz (vs[k], tys[k]) (by
      rw [List.mem_iff_getElem?]
      exact ⟨k, by simp [List.getElem?_zip_eq_some, List.getElem?_eq_getElem hkv,
        List.getElem?_eq_getElem hkt]⟩)
    rw [List.getElem?_eq_getElem hkv]
    rw [hkeq] at hvk
    revert hvk
    generalize vs[k] = vk
    intro hvk
    cases hvk with
    | meas hfam hu _ hw hwd hs => exact wrapM_ok hpo hfam hu hw hwd hs
  | @mopLoose _ o ts tys u _ F fam hl hts hf hfam hu _ _ ho =>
    simp only [step]
    apply strict_ok (ops_ne_bug hev hfr hl hts)
    intro vs hvs
    obtain ⟨hl', hz⟩ := vals_typed hev hfr hl hts hvs
    have hpo := apply_ok hps ho (by simp [hl']) (zip_base hz)
    simp only [mopOutcome]
    rw [measFam_eq hl' hz, hf]
    exact wrapM_ok hpo hfam hu (fun i h => by cases h) (fun i h => by cases h) (fun h => by cases h)
  | @mopFresh _ o ts tys F u own _ fam hl hts hfam hu _ ho hown =>
    simp only [step]
    have hk : ∀ w, (∀ i, w = some i → InstOK P pr T C.root i) →
        (∀ i, w = some i → i.def_ = fam.owner) → (fam.static = true ∨ w.isSome) →
        OutTy P pr T C.root (strict (ts.map (ev fr)) (mopOutcome pr o (.fresh F u own) w)).outcome
          (.measure F true) := by
      intro w hw hwd hs
      apply strict_ok (ops_ne_bug hev hfr hl hts)
      intro vs hvs
      obtain ⟨hl', hz⟩ := vals_typed hev hfr hl hts hvs
      exact wrapM_ok (apply_ok hps ho (by simp [hl']) (zip_base hz)) hfam hu hw hwd (fun _ => hs)
    rcases hown with ⟨rfl, hst⟩ | ⟨rfl, hdef⟩
    · exact hk none (fun i h => by cases h) (fun i h => by cases h) (Or.inl hst)
    · exact hk (some fr.inst) (fun i h => by obtain rfl := Option.some_inj.1 h; exact hfr.inst)
        (fun i h => by obtain rfl := Option.some_inj.1 h; exact hfr.def_eq.trans hdef.symm) (Or.inr rfl)
  | @mopFreshTerm _ o ts tys F u t fam hl hts hfam hu _ ho hto =>
    simp only [step, ownerA]
    apply dependent_ok (hev _ _ _ _ hfr hto)
    intro v _ hv
    cases hv with
    | inst hi hm =>
      simp only [List.mem_singleton] at hm
      apply strict_ok (ops_ne_bug hev hfr hl hts)
      intro vs hvs
      obtain ⟨hl', hz⟩ := vals_typed hev hfr hl hts hvs
      exact wrapM_ok (apply_ok hps ho (by simp [hl']) (zip_base hz)) hfam hu
        (fun i' h => by obtain rfl := Option.some_inj.1 h; exact hi)
        (fun i' h => by obtain rfl := Option.some_inj.1 h; exact hm) (fun _ => Or.inr rfl)
  | @mfoldPickKeep _ k l b body x zero te F s hk hl hb hbd =>
    simp only [step]
    apply listOp_ok (hev _ _ _ _ hfr hl) hb
    intro es name _ hes
    have hb' := hbody (elementFrames_ok (name := name) hfr hes) hbd
    cases es with
    | nil => rcases hk with rfl | rfl <;> exact outTy_veto (by simp)
    | cons e es =>
      dsimp only
      apply strict_ok (fun a ha => (hb' a ha).ne_bug)
      intro vs hvs
      have hvt : ∀ v ∈ vs, HasTy P pr T C.root v (.measure F s) := vals_of_map hvs (fun a ha v hv => by
        have := hb' a ha
        rw [hv] at this
        exact this)
      cases vs with
      | nil =>
        have := congrArg List.length hvs
        simp [elementFrames] at this
      | cons v vs =>
        have hpick := mpick_ty (k := k) hvt
        rcases hk with rfl | rfl <;> simp only [mfoldOutcome] <;>
        · cases hm : mpick pr _ v vs with
          | none => exact outTy_veto (by simp)
          | some y =>
            have hy := hpick y hm
            cases hy with
            | meas a b c d e f => exact HasTy.meas a b c d e f
  | @mfoldPickLoose _ k l b body u zero te F s fam hk hl hb hbd hfam hu _ =>
    simp only [step]
    apply listOp_ok (hev _ _ _ _ hfr hl) hb
    intro es name _ hes
    have hb' := hbody (elementFrames_ok (name := name) hfr hes) hbd
    cases es with
    | nil => rcases hk with rfl | rfl <;> exact outTy_veto (by simp)
    | cons e es =>
      dsimp only
      apply strict_ok (fun a ha => (hb' a ha).ne_bug)
      intro vs hvs
      have hvt : ∀ v ∈ vs, HasTy P pr T C.root v (.measure F s) := vals_of_map hvs (fun a ha v hv => by
        have := hb' a ha
        rw [hv] at this
        exact this)
      cases vs with
      | nil =>
        have := congrArg List.length hvs
        simp [elementFrames] at this
      | cons v vs =>
        have hpick := mpick_ty (k := k) hvt
        rcases hk with rfl | rfl <;> simp only [mfoldOutcome] <;>
        · cases hm : mpick pr _ v vs with
          | none => exact outTy_veto (by simp)
          | some y =>
            have hy := hpick y hm
            cases hy with
            | meas _ _ hq _ _ _ =>
              exact HasTy.meas hfam hu hq (fun i h => by cases h) (fun i h => by cases h)
                (fun h => by cases h)
  | @mfoldSumKeep _ l b body x z te F s hl hb hbd hz _ =>
    simp only [step]
    apply listOp_ok (hev _ _ _ _ hfr hl) hb
    intro es name _ hes
    have hb' := hbody (elementFrames_ok (name := name) hfr hes) hbd
    cases es with
    | nil => exact outTy_unsize (hev _ _ _ _ hfr hz)
    | cons e es =>
      dsimp only
      apply strict_ok (fun a ha => (hb' a ha).ne_bug)
      intro vs hvs
      have hvt : ∀ v ∈ vs, HasTy P pr T C.root v (.measure F s) := vals_of_map hvs (fun a ha v hv => by
        have := hb' a ha
        rw [hv] at this
        exact this)
      cases vs with
      | nil =>
        have := congrArg List.length hvs
        simp [elementFrames] at this
      | cons v vs =>
        have hv := hvt v List.mem_cons_self
        cases hv with
        | @meas q _ u w _ fam hfam hu hq hw hwd hs =>
          simp only [mfoldOutcome]
          cases hy : mtotal pr q vs with
          | none => exact outTy_veto (by simp)
          | some y =>
            exact HasTy.meas hfam hu (mtotal_fits hps vs q y hq
              (fun w' hw' => hvt w' (List.mem_cons_of_mem _ hw')) hy) hw hwd hs
  | @mfoldSumLoose _ l b body u z te F s s' fam hl hb hbd hz _ hfam hu _ =>
    simp only [step]
    apply listOp_ok (hev _ _ _ _ hfr hl) hb
    intro es name _ hes
    have hb' := hbody (elementFrames_ok (name := name) hfr hes) hbd
    cases es with
    | nil => exact outTy_drop (hev _ _ _ _ hfr hz)
    | cons e es =>
      dsimp only
      apply strict_ok (fun a ha => (hb' a ha).ne_bug)
      intro vs hvs
      have hvt : ∀ v ∈ vs, HasTy P pr T C.root v (.measure F s) := vals_of_map hvs (fun a ha v hv => by
        have := hb' a ha
        rw [hv] at this
        exact this)
      cases vs with
      | nil =>
        have := congrArg List.length hvs
        simp [elementFrames] at this
      | cons v vs =>
        have hv := hvt v List.mem_cons_self
        cases hv with
        | @meas q _ u0 w _ fam' hfam' hu0 hq hw hwd hs =>
          simp only [mfoldOutcome]
          cases hy : mtotal pr q vs with
          | none => exact outTy_veto (by simp)
          | some y =>
            exact HasTy.meas hfam hu (mtotal_fits hps vs q y hq
              (fun w' hw' => hvt w' (List.mem_cons_of_mem _ hw')) hy)
              (fun i h => by cases h) (fun i h => by cases h) (fun h => by cases h)
  | @mfoldAvgKeep _ l b body x zero te F s hl hb hbd =>
    simp only [step]
    apply listOp_ok (hev _ _ _ _ hfr hl) hb
    intro es name _ hes
    have hb' := hbody (elementFrames_ok (name := name) hfr hes) hbd
    cases es with
    | nil => exact outTy_veto (by simp)
    | cons e es =>
      dsimp only
      apply strict_ok (fun a ha => (hb' a ha).ne_bug)
      intro vs hvs
      have hvt : ∀ v ∈ vs, HasTy P pr T C.root v (.measure F s) := vals_of_map hvs (fun a ha v hv => by
        have := hb' a ha
        rw [hv] at this
        exact this)
      cases vs with
      | nil =>
        have := congrArg List.length hvs
        simp [elementFrames] at this
      | cons v vs =>
        have hv := hvt v List.mem_cons_self
        cases hv with
        | @meas q _ u w _ fam hfam hu hq hw hwd hs =>
          simp only [mfoldOutcome]
          cases hy : mtotal pr q vs with
          | none => exact outTy_veto (by simp)
          | some t =>
            cases hd : pr.divS t (pr.ofNat (vs.length + 1)) with
            | none => simp only [Option.bind_some, hd]; exact outTy_veto (by simp)
            | some y =>
              simp only [Option.bind_some, hd]
              exact HasTy.meas hfam hu (hps.divS _ _ _ (mtotal_fits hps vs q t hq
                (fun w' hw' => hvt w' (List.mem_cons_of_mem _ hw')) hy) (hps.ofNat _) hd) hw hwd hs
  | @mfoldAvgLoose _ l b body u zero te F s fam hl hb hbd hfam hu _ =>
    simp only [step]
    apply listOp_ok (hev _ _ _ _ hfr hl) hb
    intro es name _ hes
    have hb' := hbody (elementFrames_ok (name := name) hfr hes) hbd
    cases es with
    | nil => exact outTy_veto (by simp)
    | cons e es =>
      dsimp only
      apply strict_ok (fun a ha => (hb' a ha).ne_bug)
      intro vs hvs
      have hvt : ∀ v ∈ vs, HasTy P pr T C.root v (.measure F s) := vals_of_map hvs (fun a ha v hv => by
        have := hb' a ha
        rw [hv] at this
        exact this)
      cases vs with
      | nil =>
        have := congrArg List.length hvs
        simp [elementFrames] at this
      | cons v vs =>
        have hv := hvt v List.mem_cons_self
        cases hv with
        | @meas q _ u0 w _ fam' hfam' hu0 hq hw hwd hs =>
          simp only [mfoldOutcome]
          cases hy : mtotal pr q vs with
          | none => exact outTy_veto (by simp)
          | some t =>
            cases hd : pr.divS t (pr.ofNat (vs.length + 1)) with
            | none => simp only [Option.bind_some, hd]; exact outTy_veto (by simp)
            | some y =>
              simp only [Option.bind_some, hd]
              exact HasTy.meas hfam hu (hps.divS _ _ _ (mtotal_fits hps vs q t hq
                (fun w' hw' => hvt w' (List.mem_cons_of_mem _ hw')) hy) (hps.ofNat _) hd)
                (fun i h => by cases h) (fun i h => by cases h) (fun h => by cases h)
  | mopRange ha hb =>
    simp only [step, List.map_cons, List.map_nil]
    exact rangeA_ok (hev _ _ _ _ hfr ha) (hev _ _ _ _ hfr hb)
      (fun h => by simp only [Bool.and_eq_true] at h; exact h.1)
      (fun h => by simp only [Bool.and_eq_true] at h; exact h.2)
  | @mopBound _ o r up F s _ hr =>
    simp only [step, List.map_cons, List.map_nil]
    have h₁ := hev _ _ _ _ hfr hr
    apply strict_ok
    · intro a ha
      simp only [List.mem_singleton] at ha
      subst ha
      exact h₁.ne_bug
    · intro vs hvs
      rcases vs with _ | ⟨v₁, _ | _⟩ <;> simp at hvs
      rw [hvs] at h₁
      cases h₁ with
      | mrange hlo hhi =>
        simp only [mopOutcome]
        cases up
        · exact hlo
        · exact hhi
  | mopMember hx hr =>
    simp only [step, List.map_cons, List.map_nil]
    have h₁ := hev _ _ _ _ hfr hx
    have h₂ := hev _ _ _ _ hfr hr
    apply strict_ok
    · intro a ha
      simp only [List.mem_cons, List.not_mem_nil, or_false] at ha
      rcases ha with rfl | rfl
      · exact h₁.ne_bug
      · exact h₂.ne_bug
    · intro vs hvs
      rcases vs with _ | ⟨v₁, _ | ⟨v₂, _ | _⟩⟩ <;> simp at hvs
      rw [hvs.2] at h₂
      cases h₂ with
      | mrange _ _ =>
        simp only [mopOutcome]
        split
        · exact HasTy.bool _
        · exact outTy_veto (by simp)

end Step

/-! ## Theorem 1 -/

section Main

variable (P : Program S K) (pr : Prim S K) (T : PrimTyping K) (C : Ctx S)

theorem eval_ok (hwt : WTProgram P pr T C.root) (hps : PrimSound pr T) (hroot : RootOK pr T C)
    (σ : Request S) : ∀ n, EvOK P pr T C.root (eval P pr C σ n) := by
  intro n
  induction n with
  | zero => exact fun _ _ _ _ _ _ => outTy_veto (by simp)
  | succ n ih => exact step_ok hwt hps hroot ih

/-- Type soundness: in a well-typed program, with primitives that keep their contract and
a request instant of the date kind, every well-typed term evaluated in a well-typed frame,
for every fuel and every request, never vetoes with `bug`, and its value, if any, has the
term's type. -/
theorem type_soundness (hwt : WTProgram P pr T C.root) (hps : PrimSound pr T)
    (hroot : RootOK pr T C) (σ : Request S) (n : Nat) (fr : Frame S) (Γ : TyCtx K)
    (t : Term S) (ty : Ty K) (hfr : FrameOK P pr T C.root fr Γ) (ht : Typed P pr T Γ t ty) :
    (eval P pr C σ n fr t).outcome ≠ .veto .bug ∧
      ∀ v, (eval P pr C σ n fr t).outcome = .val v → HasTy P pr T C.root v ty := by
  have h := eval_ok P pr T C hwt hps hroot σ n fr Γ t ty hfr ht
  refine ⟨h.ne_bug, fun v hv => ?_⟩
  rw [hv] at h
  exact h

/-- The frame the root's results are evaluated in (`evaluate`) is well typed. -/
theorem rootFrame_ok (hwt : WTProgram P pr T C.root) (hps : PrimSound pr T)
    (hroot : RootOK pr T C) {d : Def S K} (hd : P.defs[C.root]? = some d) :
    FrameOK P pr T C.root (instFrame (rootInst P pr C) d) ⟨C.root, []⟩ :=
  instFrame_ok hwt (rootInst_ok hwt hps hroot) hd

/-- The results of the root (`evaluate`) never veto with `bug`, and a result's value has
the result's declared type. -/
theorem evaluate_sound (hwt : WTProgram P pr T C.root) (hps : PrimSound pr T)
    (hroot : RootOK pr T C) (σ : Request S) (n : Nat) {d : Def S K}
    (hd : P.defs[C.root]? = some d) {r : ResultDecl S K} (hr : r ∈ d.results) :
    OutTy P pr T C.root (eval P pr C σ n (instFrame (rootInst P pr C) d) r.body).outcome r.ty :=
  eval_ok P pr T C hwt hps hroot σ n _ _ _ _ (rootFrame_ok P pr T C hwt hps hroot hd)
    (hwt.results _ _ _ hd hr)

end Main


/-! ## Theorem 6: dimension soundness -/

section Dimension

variable {P : Program S K} {pr : Prim S K} {T : PrimTyping K} {C : Ctx S} {σ : Request S}

/-- The families of the measures a value is, or has as the ends of a range. -/
def endFams : Value S → List Nat
  | .meas _ F _ _ => [F]
  | _ => []

def measFams : Value S → List Nat
  | .meas _ F _ _ => [F]
  | .mrange lo hi => endFams lo ++ endFams hi
  | _ => []

/-- A typed value's measures are of its type's family. -/
theorem hasTy_fams {v : Value S} {ty : Ty K} (h : HasTy P pr T C.root v ty) :
    ∀ F ∈ measFams v, ty.fam = some F := by
  cases h with
  | meas _ _ _ _ _ _ => intro F hF; simp only [measFams, List.mem_singleton] at hF; subst hF; rfl
  | mrange hlo hhi =>
    cases hlo
    cases hhi
    intro F hF
    simp only [measFams, endFams, List.cons_append, List.nil_append, List.mem_cons,
      List.not_mem_nil, or_false] at hF
    rcases hF with rfl | rfl <;> rfl
  | bool _ => intro F hF; simp [measFams] at hF
  | scalar _ => intro F hF; simp [measFams] at hF
  | list _ => intro F hF; simp [measFams] at hF
  | inst _ _ => intro F hF; simp [measFams] at hF

/-- Operand types all of family `F`, or of none, are of one family. -/
theorem oneFam_of {o : Op} {tys : List (Ty K)} {F : Nat} (h : ∀ a ∈ tys, a.fam = some F) :
    OneFam o tys := by
  intro _ a b F₁ F₂ ha hb h₁ h₂
  rw [h a ha] at h₁
  rw [h b hb] at h₂
  cases h₁
  cases h₂
  rfl

/-- Dimension soundness (theorem 6 of `CORE.md`): in a well-typed program, under every
request and fuel, the measure values a sum, difference, comparison, range construction or
range membership combines are of one family, so of one dimension, and so are the ends of
the ranges among them. A conversion is within one family by its typing, and so is a span,
a conversion of the difference of a range's ends. -/
theorem dimension_soundness (hwt : WTProgram P pr T C.root) (hps : PrimSound pr T)
    (hroot : RootOK pr T C) (n : Nat) {fr : Frame S} {Γ : TyCtx K} {o : Op} {ts : List (Term S)}
    {res : MRes} {owner : Option (Term S)} {ty : Ty K}
    (hfr : FrameOK P pr T C.root fr Γ) (ht : Typed P pr T Γ (.mop o ts res owner) ty)
    (ho : o.additive = true) {vs : List (Value S)}
    (hvs : (ts.map (eval P pr C σ n fr)).map Analysis.outcome = vs.map Outcome.val) :
    ∀ v₁ ∈ vs, ∀ v₂ ∈ vs, ∀ F₁ ∈ measFams v₁, ∀ F₂ ∈ measFams v₂, F₁ = F₂ := by
  have hev := eval_ok P pr T C hwt hps hroot σ n
  have key : ∀ (tys : List (Ty K)), ts.length = tys.length →
      (∀ p ∈ ts.zip tys, Typed P pr T Γ p.1 p.2) → OneFam o tys →
      ∀ v₁ ∈ vs, ∀ v₂ ∈ vs, ∀ F₁ ∈ measFams v₁, ∀ F₂ ∈ measFams v₂, F₁ = F₂ := by
    intro tys hl hts hone v₁ h₁ v₂ h₂ F₁ hF₁ F₂ hF₂
    obtain ⟨hl', hz⟩ := vals_typed hev hfr hl hts hvs
    have tyOf : ∀ v ∈ vs, ∀ F ∈ measFams v, ∃ a ∈ tys, a.fam = some F := by
      intro v hm F hF
      obtain ⟨k, hk, hkv⟩ := List.mem_iff_getElem.1 hm
      have hkt : k < tys.length := by omega
      have hv := hz (vs[k], tys[k]) (by
        rw [List.mem_iff_getElem?]
        exact ⟨k, by simp [List.getElem?_zip_eq_some, List.getElem?_eq_getElem hk,
          List.getElem?_eq_getElem hkt]⟩)
      simp only [hkv] at hv
      exact ⟨tys[k], List.getElem_mem hkt, hasTy_fams hv F hF⟩
    obtain ⟨a, ha, haF⟩ := tyOf _ h₁ _ hF₁
    obtain ⟨b, hb, hbF⟩ := tyOf _ h₂ _ hF₂
    exact hone ho a b F₁ F₂ ha hb haF hbF
  cases ht with
  | mopPlain hl hts hone _ => exact key _ hl hts hone
  | mopKeep hl hts _ hone _ => exact key _ hl hts hone
  | mopLoose hl hts _ _ _ _ hone _ => exact key _ hl hts hone
  | mopFresh hl hts _ _ hone _ _ => exact key _ hl hts hone
  | mopFreshTerm hl hts _ _ hone _ _ => exact key _ hl hts hone
  | @mopRange _ a b F s₁ s₂ ha hb =>
    refine key [.measure F s₁, .measure F s₂] rfl ?_ (oneFam_of (F := F) ?_)
    · intro p hp
      simp only [List.zip_cons_cons, List.zip_nil_right, List.mem_cons, List.not_mem_nil,
        or_false] at hp
      rcases hp with rfl | rfl
      · exact ha
      · exact hb
    · intro a ha
      simp only [List.mem_cons, List.not_mem_nil, or_false] at ha
      rcases ha with rfl | rfl <;> rfl
  | @mopBound _ _ r _ F s _ hr =>
    refine key [.mrange F s] rfl ?_ (oneFam_of (F := F) ?_)
    · intro p hp
      simp only [List.zip_cons_cons, List.zip_nil_right, List.mem_cons, List.not_mem_nil,
        or_false] at hp
      subst hp
      exact hr
    · intro a ha
      simp only [List.mem_cons, List.not_mem_nil, or_false] at ha
      subst ha
      rfl
  | @mopMember _ x r F s₁ s₂ hx hr =>
    refine key [.measure F s₁, .mrange F s₂] rfl ?_ (oneFam_of (F := F) ?_)
    · intro p hp
      simp only [List.zip_cons_cons, List.zip_nil_right, List.mem_cons, List.not_mem_nil,
        or_false] at hp
      rcases hp with rfl | rfl
      · exact hx
      · exact hr
    · intro a ha
      simp only [List.mem_cons, List.not_mem_nil, or_false] at ha
      rcases ha with rfl | rfl <;> rfl

/-- The range a range construction builds has both ends of one family, the family of its
operands (`CORE.md` 12.6, "builds a range of"). -/
theorem range_dimension_soundness (hwt : WTProgram P pr T C.root) (hps : PrimSound pr T)
    (hroot : RootOK pr T C) (n : Nat) {fr : Frame S} {Γ : TyCtx K} {a b : Term S} {ty : Ty K}
    (hfr : FrameOK P pr T C.root fr Γ) (ht : Typed P pr T Γ (.mop .rangeOf [a, b] .range none) ty)
    {v : Value S} (hv : (eval P pr C σ n fr (.mop .rangeOf [a, b] .range none)).outcome = .val v) :
    ∃ F, ty.fam = some F ∧ ∀ G ∈ measFams v, G = F := by
  have h := eval_ok P pr T C hwt hps hroot σ n fr Γ _ ty hfr ht
  rw [hv] at h
  cases ht with
  | mopRange _ _ =>
    exact ⟨_, rfl, fun G hG => by
      have := hasTy_fams (C := C) h G hG
      simp only [Ty.fam, Option.some.injEq] at this
      exact this.symm⟩

/-- Dimension soundness of folds over measures: in a well-typed program, under every
request and fuel, the measure values a `sum`, `avg`, `min` or `max` over measures folds
are of one family, the family of its result. -/
theorem fold_dimension_soundness (hwt : WTProgram P pr T C.root) (hps : PrimSound pr T)
    (hroot : RootOK pr T C) (n : Nat) {fr : Frame S} {Γ : TyCtx K} {k : FoldKind}
    {l : Term S} {b : Nat} {body : Term S} {res : MRes} {zero : Option (Term S)} {ty : Ty K}
    (hfr : FrameOK P pr T C.root fr Γ) (ht : Typed P pr T Γ (.mfold k l b body res zero) ty)
    {es : List (Lazy S)} (hl : (eval P pr C σ n fr l).outcome = .val (.list es)) (name : String) :
    ∃ F s, ty = .measure F s ∧ ∀ f ∈ elementFrames fr name b es, ∀ q G u w,
      (eval P pr C σ n f body).outcome = .val (.meas q G u w) → G = F := by
  have hev := eval_ok P pr T C hwt hps hroot σ n
  have key : ∀ te F s, Typed P pr T Γ l (.list te) → Typed P pr T (Γ.push b te) body (.measure F s) →
      ∀ f ∈ elementFrames fr name b es, ∀ q G u w,
        (eval P pr C σ n f body).outcome = .val (.meas q G u w) → G = F := by
    intro te F s htl htb f hf q G u w hv
    have hlt := hev _ _ _ _ hfr htl
    rw [hl] at hlt
    cases hlt with
    | list hes =>
      have hbt := hev _ _ _ _ (elementFrames_ok hfr hes f hf) htb
      rw [hv] at hbt
      cases hbt
      rfl
  cases ht with
  | mfoldPickKeep _ htl _ htb => exact ⟨_, _, rfl, key _ _ _ htl htb⟩
  | mfoldPickLoose _ htl _ htb _ _ _ => exact ⟨_, _, rfl, key _ _ _ htl htb⟩
  | mfoldSumKeep htl _ htb _ _ => exact ⟨_, _, rfl, key _ _ _ htl htb⟩
  | mfoldSumLoose htl _ htb _ _ _ _ _ => exact ⟨_, _, rfl, key _ _ _ htl htb⟩
  | mfoldAvgKeep htl _ htb => exact ⟨_, _, rfl, key _ _ _ htl htb⟩
  | mfoldAvgLoose htl _ htb _ _ _ => exact ⟨_, _, rfl, key _ _ _ htl htb⟩

end Dimension

end LemmaCore
