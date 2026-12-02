module
public import Specification.Ir.Answers
public import Specification.Ir.Reports
public import Specification.Ir.Representable

/-! The guarantees of the IR as propositions (theorems 0, 2 to 5, 7, 9 and 10, numbered as in the
table of `Proofs/Theorems.lean`; the theorems of types and of units are in `Soundness.lean`). A proposition is proven in `Proofs`; the
Rust is proven to meet the laws of the functions. -/

@[expose] public section

namespace Lemma.Ir

open Classical

/-- What planning and evaluation are given: a plan for the program with its annotations and limits, the
annotations of the context being those of the plan, and an accepted request. The evidence of
the ranking, the sites and the applications is that of the plan (`Ctx.evidence`): it is no part of
the setup, it follows from `planned` (`Setup.agrees`, `Setup.sites`). -/
structure Setup (c : Ctx) (A : Annotations) (L : Limits) : Prop where
  planned : Planned c.prog A L
  ann : c.ann = A
  intake : c.Intake L.rows

/-! ## The functions -/

/-- The functions of the core, as what a program gives of them (12, theorem 0). -/
structure Functions where
  /-- The working precision that the functions decide. -/
  precision : Precision
  /-- `plan`: a plan, or the reports of the rejection. -/
  plan : Program → Annotations → Limits → Except (List Report) Unit
  /-- `intake`: whether a request is accepted by a plan. -/
  intake : Ctx → Limits → Bool
  /-- `eval`: the answer for the root places. -/
  eval : Ctx → Annotations → Limits → List Entry
  /-- `sweep`: the answer for the swept places. -/
  sweep : Ctx → Annotations → Limits → List Entry
  /-- `explain`: the answer for a place with its reads. -/
  explain : Ctx → Annotations → Limits → Place → List Entry

/-- Theorem 0, answering: for the programs that `plan` takes (`Program.Representable`) and the working precision that the functions
decide (`Faithful`), `plan` gives a plan exactly when the program is planned, and otherwise each
report of `Reports` once, and none when the program is planned; `intake` accepts exactly the accepted requests;
`eval` and `sweep` give the answers of their laws, within the bound, and `sweep` gives every place
that `eval` gives the same outcome and the same reads; and `explain` gives the
explanation of every place that has an entry in the answer of `sweep` (every swept place and every
place that a swept place reads, directly or not), with the outcome that `eval` and `sweep` give each
of its places.
The reports are given in one order, which the statement leaves open. -/
def Answering (F : Functions) : Prop :=
  Faithful F.precision ∧
  (∀ P A L, P.Representable → Annotations.Representable P A → L.Representable →
    (F.plan P A L = .ok () ↔ Planned P A L) ∧
    ∀ rs, F.plan P A L = .error rs →
      rs.Nodup ∧ rs ≠ [] ∧ ∀ r, r ∈ rs ↔ r ∈ Reports P A L) ∧
  (∀ c L, c.Representable → L.Representable → Planned c.prog c.ann L →
    (F.intake c L = true ↔ c.Intake L.rows)) ∧
  (∀ c A L, c.δ = F.precision → c.Representable → Setup c A L →
    EvalLaw c (c.prog.bound A L.rows) (F.eval c A L)) ∧
  (∀ c A L, c.δ = F.precision → c.Representable → Setup c A L →
    SweepLaw c (c.prog.bound A L.rows) (F.sweep c A L)) ∧
  (∀ c A L, c.δ = F.precision → c.Representable → Setup c A L →
    Entries.Agree (F.sweep c A L) (F.eval c A L)) ∧
  (∀ c A L π, c.δ = F.precision → c.Representable → Setup c A L →
    HasEntry (F.sweep c A L) π →
    ExplainLaw c π (F.explain c A L π) ∧ Entries.Agree (F.explain c A L π) (F.sweep c A L) ∧
      Entries.Agree (F.explain c A L π) (F.eval c A L))

/-! ## Determinism (theorem 3) -/

/-- Two answers for the same program and request give every place they share the same outcome and
the same reads. -/
def Determinism (c : Ctx) : Prop :=
  ∀ es es', IsAnswer c es → IsAnswer c es' → ∀ e ∈ es, ∀ e' ∈ es', e.place = e'.place →
    e.outcome = e'.outcome ∧ e.reads = e'.reads

/-! ## Explanation faithfulness (theorem 5) -/

/-- The outcome of a place and the places it reads, in order, are determined by the outcomes of the
places it reads. -/
def Explains (c : Ctx) : Prop :=
  ∀ M M' π rs o rs' o', Step c M π rs o → Step c M' π rs' o' → (∀ r ∈ rs, M r = M' r) →
    rs = rs' ∧ o = o'

/-! ## Provenance (theorem 4) -/

/-- The value that decides an expression that a final violation does not decide: `false` for `and` and
`all`, `true` for `or` and `any`. -/
def Expr.Absorbing : Expr → Option Bool
  | .and _ => some false
  | .or _ => some true
  | .any .. => some true
  | .all .. => some false
  | _ => none

/-- The requirement is one that a primitive raises, for some operator and operands (8). -/
def Requirement.IsPrimitive (r : Requirement) : Prop :=
  ∃ (cause : Cause) (op : Op) (vs : List Value), r = cause.requirement op vs

/-- The requirements that an expression can raise. -/
def Expr.CanRaise : Expr → Requirement → Prop
  | .prim .., r => r.IsPrimitive
  | .sum .., r => r.IsPrimitive
  | .product .., r => r.IsPrimitive ∨ r = .listNotEmpty
  | .unit _, r => r.IsPrimitive
  | .sizeOf _ _, r => ∃ m u q, r = .scalePositive m u q
  | .given _ _, r => r.IsPrimitive ∨ (∃ T, r = .shape T) ∨ r = .present
  | .first _, r => r = .listNotEmpty
  | .last _, r => r = .listNotEmpty
  | .top .., r => ∃ n, r = .countWhole n
  | .find .., r => ∃ vs, r = .match_ vs
  | .lookup .., r => ∃ vs, r = .match_ vs
  | .unique _, r => ∃ v, r = .keyContainsValue v
  | .index _, r => (∃ v, r = .keyContainsValue v) ∨ ∃ k k', r = .keysDistinct k k'
  | .violate g _ _, r => ∃ vs, r = .stated g vs
  | _, _ => False

/-- A left fold of a primitive fails at a step: the first failing step, from the accumulator
`a`, gives its requirement. -/
inductive FoldFails (δ : Precision) (op : Op) : Value → List Value → Requirement → Prop where
  | stop {a v : Value} {vs : List Value} {cause : Cause}
      (h : op.apply δ [a, v] = some (.error cause)) :
      FoldFails δ op a (v :: vs) (cause.requirement op [a, v])
  | next {a v r' : Value} {vs : List Value} {r : Requirement}
      (h : op.apply δ [a, v] = some (.ok r')) (hr : FoldFails δ op r' vs r) :
      FoldFails δ op a (v :: vs) r

/-- The conditions of the elements from the position `k`, each read, are all false. -/
inductive NoneTrue (M : Memo) (op : Expr) (Φ : Frame) (cond : Expr) :
    Nat → List Thunk → List Place → Prop where
  | nil {k : Nat} : NoneTrue M op Φ cond k [] []
  | cons {k : Nat} {t : Thunk} {rest : List Thunk} {rs : List Place}
      (hc : M ⟨Φ.extend op t k, cond⟩ = some (.val (.bool false)))
      (hr : NoneTrue M op Φ cond (k + 1) rest rs) :
      NoneTrue M op Φ cond k (t :: rest) (⟨Φ.extend op t k, cond⟩ :: rs)

/-- A supplied value of the `given` of member `l` of definition `d`, of the member's type `Tm`, fails
a requirement: it has not the shape of its type, an amount names a row that no request can
make, or the primitives `pow` and `mul` that make an amount of it, on the sizes read, fail. -/
inductive SuppliedFails (c : Ctx) (M : Memo) (Φ : Frame) (d l : Nat) (Tm : Ty) :
    Ty → ReqVal → Requirement → Prop where
  | wrong {T : Ty} {rv : ReqVal} (h : ¬ Shape c d l T rv) :
      SuppliedFails c M Φ d l Tm T rv (.shape Tm)
  | path {M' : Meas} {n : ℚ} {fs : List (Key × Nat × Nat × Int)}
      (hs : Shape c d l (.elem (.measure M')) (.amount n fs))
      (h : ∃ f ∈ fs, ¬ (c.PathMade f.1 ∨ c.PathPending f.1)) :
      SuppliedFails c M Φ d l Tm (.elem (.measure M')) (.amount n fs) (.shape Tm)
  | amount {M' : Meas} {n : ℚ} {fs : List (Key × Nat × Nat × Int)}
      {os osS : List Outcome} {rj : List Place} {vs : List Value} {qs : List ℚ}
      {e : Op × Cause}
      (hs : Shape c d l (.elem (.measure M')) (.amount n fs))
      (hj : PathsReadW c M (c.raise Φ (.shape Tm)) (fs.map (·.1)) os rj)
      (h : Gets M (sizePlaces (fs.map fun f => (f.2.1, f.2.2.1)) os) osS)
      (hv : os ++ osS = vs.map Outcome.val)
      (hq : (vs.drop fs.length).mapM numOf = some qs)
      (hl : qs.length = fs.length) (hp : ∀ q ∈ qs, 0 < q)
      (he : suppliedProduct n (qs.zip (fs.map fun f => f.2.2.2)) = .error e) :
      SuppliedFails c M Φ d l Tm (.elem (.measure M')) (.amount n fs)
        (e.2.requirement e.1 (vs.drop fs.length))
  | ratio {n : ℚ} {u : RatioUnit} {cause : Cause}
      (hs : Shape c d l (.elem (.measure .ratio)) (.ratio n u))
      (h : Op.apply c.δ .mul [.num n, .num u.size] = some (.error cause)) :
      SuppliedFails c M Φ d l Tm (.elem (.measure .ratio)) (.ratio n u)
        (cause.requirement .mul [.num n, .num u.size])
  | rangeLo {r : RangeOf} {a b : ReqVal} {q : Requirement}
      (hs : Shape c d l (.elem (.range r)) (.range a b))
      (h : SuppliedFails c M Φ d l Tm (.elem r.elem) a q) :
      SuppliedFails c M Φ d l Tm (.elem (.range r)) (.range a b) q
  | rangeHi {r : RangeOf} {a b : ReqVal} {q : Requirement}
      (hs : Shape c d l (.elem (.range r)) (.range a b))
      (h : SuppliedFails c M Φ d l Tm (.elem r.elem) b q) :
      SuppliedFails c M Φ d l Tm (.elem (.range r)) (.range a b) q
  | list {e : Elem} {items : List ReqVal} {x : ReqVal} {q : Requirement}
      (hs : Shape c d l (.list e) (.list items)) (hx : x ∈ items)
      (h : SuppliedFails c M Φ d l Tm (.elem e) x q) :
      SuppliedFails c M Φ d l Tm (.list e) (.list items) q

/-- The keys of rows that a `unique` or an `index` reads fail a requirement: a range among
the key parts contains no value, or, for `index`, two keys conflict. -/
def KeyedFails (c : Ctx) (index : Bool) (vs : List Value) (r : Requirement) : Prop :=
  ∃ rows, c.prog.parseRows vs.length vs = some rows ∧
    ((∃ v, r = .keyContainsValue v ∧ ∃ r0 ∈ rows, v ∈ r0.2 ∧ EmptyPart v) ∨
      (index = true ∧ ∃ k k', r = .keysDistinct k k' ∧ ∃ r0 ∈ rows, ∃ r1 ∈ rows,
        k = r0.2 ∧ k' = r1.2 ∧ Conflict k k'))

/-- A requirement fails on the values that the rule of a place read, the places `rs`:

- `present`: the `given` has no fallback, and nothing supplies it and no argument binds it;
- `shape(T)`: a supplied value has not the shape of `T`;
- `divisorNotZero`, `stepPositive`, `insideDomain`, `withinExactLimit`, `precisionEnough`: the
  primitive applied to the values read gives that cause, in a primitive, a step of a fold, the
  product of the sizes of a unit or of a supplied amount;
- `scalePositive`: the size read is not greater than zero;
- `listNotEmpty`: the list read is empty;
- `countWhole`: the count read is not a whole number of at least zero;
- `match`: no condition read is true, or the key read is of no row;
- `keyContainsValue`, `keysDistinct`: a key range read contains no value, or two keys read conflict;
- `stated`: the goal, with the values read. -/
def Requirement.FailsOn (c : Ctx) (M : Memo) (π : Place) (rs : List Place) (r : Requirement) :
    Prop :=
  match π with
  | ⟨Φ, .prim op es⟩ =>
    ∃ (vs : List Value) (cause : Cause), rs = es.map (fun e => ⟨Φ, e⟩) ∧
      Gets M rs (vs.map Outcome.val) ∧ op.apply c.δ vs = some (.error cause) ∧
      r = cause.requirement op vs
  | ⟨Φ, .sum l body ty⟩ =>
    ∃ (v : Value) (ts : List Thunk) (vs : List Value) (z : Value),
      rs = ⟨Φ, l⟩ :: elementPlaces (.sum l body ty) Φ ts body ∧
      M ⟨Φ, l⟩ = some (.val v) ∧ v.asList? = some ts ∧
      Gets M (elementPlaces (.sum l body ty) Φ ts body) (vs.map Outcome.val) ∧
      zeroOf ty = some z ∧ FoldFails c.δ .add z vs r
  | ⟨Φ, .product l body⟩ =>
    ∃ (v : Value) (ts : List Thunk) (vs : List Value),
      rs = ⟨Φ, l⟩ :: elementPlaces (.product l body) Φ ts body ∧
      M ⟨Φ, l⟩ = some (.val v) ∧ v.asList? = some ts ∧
      Gets M (elementPlaces (.product l body) Φ ts body) (vs.map Outcome.val) ∧
      ((vs = [] ∧ r = .listNotEmpty) ∨ ∃ v vs', vs = v :: vs' ∧ FoldFails c.δ .mul v vs' r)
  | ⟨Φ, .unit fs⟩ =>
    ∃ (os osS : List Outcome) (vs : List Value) (qs : List ℚ) (e : Op × Cause),
      Gets M (fs.map fun f => ⟨Φ, f.1⟩) os ∧
      Gets M (sizePlaces (fs.map fun f => (f.2.1, f.2.2.1)) os) osS ∧
      rs = (fs.map fun f => ⟨Φ, f.1⟩) ++ sizePlaces (fs.map fun f => (f.2.1, f.2.2.1)) os ∧
      os ++ osS = vs.map Outcome.val ∧ (vs.drop fs.length).mapM numOf = some qs ∧
      qs.length = fs.length ∧ (∀ q ∈ qs, 0 < q) ∧
      unitProduct 1 (qs.zip (fs.map fun f => f.2.2.2)) = .error e ∧
      r = e.2.requirement e.1 (vs.drop fs.length)
  | ⟨Φ, .sizeOf m u⟩ =>
    ∃ (e : Expr) (v : Value) (q : ℚ), rs = [⟨Φ, e⟩] ∧ M ⟨Φ, e⟩ = some (.val v) ∧
      numOf v = some q ∧ q ≤ 0 ∧ r = .scalePositive m u q
  | ⟨Φ, .first l⟩ =>
    ∃ v : Value, rs = [⟨Φ, l⟩] ∧ M ⟨Φ, l⟩ = some (.val v) ∧ v.asList? = some [] ∧
      r = .listNotEmpty
  | ⟨Φ, .last l⟩ =>
    ∃ v : Value, rs = [⟨Φ, l⟩] ∧ M ⟨Φ, l⟩ = some (.val v) ∧ v.asList? = some [] ∧
      r = .listNotEmpty
  | ⟨Φ, .top l n⟩ =>
    ∃ (v : Value) (ts : List Thunk) (q : ℚ), rs = [⟨Φ, l⟩, ⟨Φ, n⟩] ∧ M ⟨Φ, l⟩ = some (.val v) ∧ v.asList? = some ts ∧
      M ⟨Φ, n⟩ = some (.val (.num q)) ∧ ¬ (∃ k : ℕ, (k : ℚ) = q) ∧ r = .countWhole (.num q)
  | ⟨Φ, .find l cond⟩ =>
    ∃ (v : Value) (ts : List Thunk) (rs' : List Place), rs = ⟨Φ, l⟩ :: rs' ∧
      M ⟨Φ, l⟩ = some (.val v) ∧ v.asList? = some ts ∧ NoneTrue M (.find l cond) Φ cond 1 ts rs' ∧
      r = .match_ []
  | ⟨Φ, .lookup t ks⟩ =>
    ∃ (rows : List (Instance × List Value)) (vs : List Value) (sc : List Sc),
      rs = ⟨Φ, t⟩ :: ks.map (fun e => ⟨Φ, e⟩) ∧
      Gets M rs (.val (.keyed rows) :: vs.map Outcome.val) ∧ vs.mapM scOf = some sc ∧
      ¬ (∃ r0 key, (r0, key) ∈ rows ∧ List.Forall₂ partMatches key sc) ∧ r = .match_ vs
  | ⟨Φ, .unique l⟩ =>
    ∃ (v : Value) (ts : List Thunk) (rs' : List Place) (vs : List Value), rs = ⟨Φ, l⟩ :: rs' ∧
      M ⟨Φ, l⟩ = some (.val v) ∧ v.asList? = some ts ∧ Keys c M ts rs' (vs.map Outcome.val) ∧
      KeyedFails c false vs r
  | ⟨Φ, .index l⟩ =>
    ∃ (v : Value) (ts : List Thunk) (rs' : List Place) (vs : List Value), rs = ⟨Φ, l⟩ :: rs' ∧
      M ⟨Φ, l⟩ = some (.val v) ∧ v.asList? = some ts ∧ Keys c M ts rs' (vs.map Outcome.val) ∧
      KeyedFails c true vs r
  | ⟨Φ, .violate g es _⟩ =>
    ∃ vs : List Value, rs = es.map (fun e => ⟨Φ, e⟩) ∧ Gets M rs (vs.map Outcome.val) ∧
      r = .stated g vs
  | ⟨Φ, .given l fb⟩ =>
    (fb = none ∧ r = .present ∧ Φ.instance.argument l = none ∧
      c.req (Φ.instance.path ++ [.label l]) = none) ∨
    (Φ.instance.argument l = none ∧
      ∃ (rv : ReqVal) (D : Definition) (m : MemberDecl),
        c.req (Φ.instance.path ++ [.label l]) = some rv ∧
        c.prog.definitions[Φ.instance.definition]? = some D ∧ D.member l = some m ∧
        SuppliedFails c M Φ Φ.instance.definition l m.ty m.ty rv r)
  | _ => False

/-- The sources held by the outcomes of the places, in the order of the places. -/
def Memo.sourcesOf (M : Memo) (rs : List Place) : List Source :=
  rs.flatMap fun r => (M r).toList.flatMap Outcome.sources

/-- The sources held by the places that a rule read, each once, in the order of first read. -/
noncomputable def ReadSources (M : Memo) (rs : List Place) : List Source :=
  Sources.dedup (M.sourcesOf rs)

/-- The sources of those read that the rule of an expression selects: the junctions `and`,
`or`, `any` and `all` the ones that may settle (`Sources.mayYet`); the forms that give what one place
they read gives (a member, a binder, a projection, `choose`, `find`, `first`, `last`) all of them; every
other form, a `given` included, the ones that are all needed (`Sources.needed`). -/
def Expr.Selects : Expr → List Source → List Source
  | .and _, ss => Sources.mayYet ss
  | .or _, ss => Sources.mayYet ss
  | .any .., ss => Sources.mayYet ss
  | .all .., ss => Sources.mayYet ss
  | .name _, ss => ss
  | .binder _, ss => ss
  | .project .., ss => ss
  | .choose .., ss => ss
  | .find .., ss => ss
  | .first _, ss => ss
  | .last _, ss => ss
  | _, ss => Sources.needed ss

/-- A requirement fails where a rule is: the subject of the place, a requirement that its
expression can raise, that fails on the values the rule read. -/
def Fails (c : Ctx) (M : Memo) (e : Entry) (s : Source) : Prop :=
  s.subject = c.subject e.place.frame ∧ e.place.expr.CanRaise s.requirement ∧
    s.requirement.FailsOn c M e.place e.reads

/-- The sources of the outcome of a strict operator, before "all needed" is applied to them: the
sources of the operands, in order, when one of them is no value; otherwise the sources of what the
operation gives (the one source of a failing product, or none). -/
noncomputable def strictSources (os : List Outcome) (f : List Value → Option Outcome) : List Source :=
  if os.all Outcome.IsVal then ((os.mapM Outcome.value?).bind f).toList.flatMap Outcome.sources
  else os.flatMap Outcome.sources

mutual

/-- The sources that the parts of a supplied value contribute to the `given` of member `l` of
definition `d`, in the order in which they are read (items of a list in order, lo then hi of a range, for an amount its
paths in order and then the sizes of its units in the instances they name). A part that fails by the
rule itself (`shape(Tm)` or the failing `mul`) contributes its own source; every other part
contributes the sources of the places it reads. The relation follows `ReadsSup`. -/
inductive SuppliedSources (c : Ctx) (M : Memo) (Φ : Frame) (d l : Nat) (Tm : Ty) :
    Ty → ReqVal → List Source → Prop where
  | wrong {T : Ty} {rv : ReqVal} (h : ¬ Shape c d l T rv) :
      SuppliedSources c M Φ d l Tm T rv [⟨c.subject Φ, .shape Tm⟩]
  | bool {b : Bool} : SuppliedSources c M Φ d l Tm (.elem .boolean) (.bool b) []
  | num {q : ℚ} (h : Fits q) : SuppliedSources c M Φ d l Tm (.elem .number) (.num q) []
  | text {s : List Nat} (h : Shape c d l (.elem .text) (.text s)) :
      SuppliedSources c M Φ d l Tm (.elem .text) (.text s) []
  | amount {M' : Meas} {n : ℚ} {fs : List (Key × Nat × Nat × Int)} {os osS : List Outcome}
      {rj : List Place}
      (hs : Shape c d l (.elem (.measure M')) (.amount n fs))
      (hj : PathsReadW c M (c.raise Φ (.shape Tm)) (fs.map (·.1)) os rj)
      (h : Gets M (sizePlaces (fs.map fun f => (f.2.1, f.2.2.1)) os) osS) :
      SuppliedSources c M Φ d l Tm (.elem (.measure M')) (.amount n fs)
        (strictSources (os ++ osS) (fun vs => suppliedOut c Φ (fs.map fun f => (f.2.1, f.2.2.1)) n
          (fs.map fun f => f.2.2.2) (c.prog.factorsDim fs) (vs.drop fs.length)))
  | ratio {n : ℚ} {u : RatioUnit}
      (hs : Shape c d l (.elem (.measure .ratio)) (.ratio n u)) :
      SuppliedSources c M Φ d l Tm (.elem (.measure .ratio)) (.ratio n u)
        ((primOut c Φ .mul [.num n, .num u.size]).toList.flatMap Outcome.sources)
  | range {r : RangeOf} {a b : ReqVal} {La Lb : List Source}
      (hs : Shape c d l (.elem (.range r)) (.range a b))
      (ha : SuppliedSources c M Φ d l Tm (.elem r.elem) a La)
      (hb : SuppliedSources c M Φ d l Tm (.elem r.elem) b Lb) :
      SuppliedSources c M Φ d l Tm (.elem (.range r)) (.range a b) (La ++ Lb)
  | list {e : Elem} {items : List ReqVal} {L : List Source}
      (hs : Shape c d l (.list e) (.list items))
      (h : SuppliedItems c M Φ d l Tm e items L) :
      SuppliedSources c M Φ d l Tm (.list e) (.list items) L
  | rows {e : Elem} {n : Nat} (hs : Shape c d l (.list e) (.rows n)) :
      SuppliedSources c M Φ d l Tm (.list e) (.rows n) []

/-- The sources of the items of a supplied list, in order. -/
inductive SuppliedItems (c : Ctx) (M : Memo) (Φ : Frame) (d l : Nat) (Tm : Ty) :
    Elem → List ReqVal → List Source → Prop where
  | nil {e : Elem} : SuppliedItems c M Φ d l Tm e [] []
  | cons {e : Elem} {x : ReqVal} {rest : List ReqVal} {Lx Lr : List Source}
      (h : SuppliedSources c M Φ d l Tm (.elem e) x Lx)
      (hr : SuppliedItems c M Φ d l Tm e rest Lr) :
      SuppliedItems c M Φ d l Tm e (x :: rest) (Lx ++ Lr)

end

/-- The sources of a violation (theorem 4), for the entry `e` at position `i`, `M` the
outcomes before it, `sel` the sources that its rule selects:

- **reads or fails:** a source of the violation is among those of the places the rule read, or fails
  at the place (`Fails`);
- **passed on:** every source of the violation that does not fail at the place is among `sel`, and
  the ones that do not fail come in the order of `sel`;
- **exactly:** when no source fails at the place, the sources are exactly `sel`, but for `and`, `or`,
  `any` and `all` that another operand decides, which are a value;
- **supplied:** for a `given` that a request supplies, the sources that its parts contribute, in the
  order in which they are read (`SuppliedSources`), exist and are one list `L`, and the sources of the violation are
  exactly those of "all needed" on `L` without its repeats;
- **found:** every source of a place first appears at a place of its trace: a place that holds it,
  that fails on it, and none of whose reads holds it;
- **present:** a source with the requirement `present` names a `given` without a fallback that
  nothing supplies and that no argument binds. -/
def Provenance (c : Ctx) (es : List Entry) : Prop :=
  ∀ i e, es[i]? = some e →
    let M := Memo.ofEntries (es.take i)
    let sel := e.place.expr.Selects (ReadSources M e.reads)
    (∀ s ∈ e.outcome.sources, (∃ r ∈ e.reads, ∃ o, M r = some o ∧ s ∈ o.sources) ∨
      Fails c M e s) ∧
    (∀ s ∈ e.outcome.sources, s ∈ sel ∨ Fails c M e s) ∧
    (e.outcome.sources.filter fun s => decide (¬ Fails c M e s)).Sublist sel ∧
    ((∀ s ∈ e.outcome.sources, ¬ Fails c M e s) →
      (e.outcome.NoValue ∨ e.place.expr.Absorbing = none) → e.outcome.sources = sel) ∧
    (∀ Φ l fb rv D m, e.place = ⟨Φ, .given l fb⟩ → Φ.instance.argument l = none →
      c.req (Φ.instance.path ++ [.label l]) = some rv →
      c.prog.definitions[Φ.instance.definition]? = some D → D.member l = some m →
      (∃ L, SuppliedSources c M Φ Φ.instance.definition l m.ty m.ty rv L) ∧
      ∀ L, SuppliedSources c M Φ Φ.instance.definition l m.ty m.ty rv L →
        e.outcome.sources = Sources.needed (Sources.dedup L)) ∧
    (∀ s ∈ e.outcome.sources, ∃ e' ∈ es, Reached es e.place e'.place ∧ s ∈ e'.outcome.sources ∧
      Fails c (Memo.ofEntries es) e' s ∧
      ∀ r ∈ e'.reads, ∀ o, Memo.ofEntries es r = some o → s ∉ o.sources) ∧
    (∀ s ∈ e.outcome.sources, s.requirement = .present → ∃ e' ∈ es, Reached es e.place e'.place ∧
      ∃ Φ l, e'.place = ⟨Φ, .given l none⟩ ∧ Φ.instance.argument l = none ∧
        c.req (Φ.instance.path ++ [.label l]) = none ∧ s.subject = c.subject Φ)


/-! ## The sources of an outcome (theorem 4) -/

/-- The sources of every violation of an answer are all final or all `present`. -/
def SourcesPure (es : List Entry) : Prop :=
  ∀ e ∈ es, (∀ s ∈ e.outcome.sources, s.IsFinal = true) ∨ ∀ s ∈ e.outcome.sources, s.IsFinal = false

/-- The sources of the outcome of an entry have no duplicates, and those that do not fail at the place
come in the order of first read: they are a sub-list, in order, of the sources of the places the rule
read, each once, as first read (`ReadSources`). -/
def SourcesTidy (c : Ctx) (es : List Entry) : Prop :=
  ∀ i e, es[i]? = some e →
    let M := Memo.ofEntries (es.take i)
    e.outcome.sources.Nodup ∧
    (e.outcome.sources.filter fun s => decide (¬ Fails c M e s)).Sublist (ReadSources M e.reads)

/-- A violation that a rule raises has one source: when the outcome of an entry has no value and
no source of it is held by a place the rule read, it has exactly one source. This holds for every
expression but `unique` and `index`, which raise one source for each key range that contains no value
and each pair of conflicting keys, and a `given` that a request supplies, which raises the
sources that its parts contribute. -/
def RaisedOnce (c : Ctx) (es : List Entry) : Prop :=
  ∀ i e, es[i]? = some e →
    let M := Memo.ofEntries (es.take i)
    e.outcome.NoValue →
    (∀ s ∈ e.outcome.sources, ∀ r ∈ e.reads, ∀ o, M r = some o → s ∉ o.sources) →
    (∀ l, e.place.expr ≠ .unique l) → (∀ l, e.place.expr ≠ .index l) →
    (∀ l fb, e.place.expr = .given l fb → e.place.frame.instance.argument l = none →
      c.req (e.place.frame.instance.path ++ [.label l]) = none) →
    e.outcome.sources.length = 1

/-! ## A final violation is final (theorem 10) -/

/-- If the rule of a place reads a violation with a final source, the place is a violation that holds
that source, with the exceptions for `and`, `or`, `any` and `all`: when an operand read decides it, the
place is that value, and otherwise it is a violation with a `present` source, the sources of which are
those that `junction` gives: the sources of the places read that may settle it (`Sources.mayYet`). -/
def FinalIsFinal (es : List Entry) : Prop :=
  ∀ i e, es[i]? = some e →
    let M := Memo.ofEntries (es.take i)
    ∀ r ∈ e.reads, ∀ o, M r = some o → ∀ s ∈ o.sources, s.IsFinal = true →
      s ∈ e.outcome.sources ∨
        ∃ b, e.place.expr.Absorbing = some b ∧
          (((∃ r' ∈ e.reads, M r' = some (.val (.bool b))) ∧ e.outcome = .val (.bool b)) ∨
            ((∀ r' ∈ e.reads, M r' ≠ some (.val (.bool b))) ∧
              (∃ s' ∈ e.outcome.sources, s'.IsFinal = false) ∧
                e.outcome.sources = Sources.mayYet (ReadSources M e.reads)))

/-! ## Stability (theorem 7) -/

/-- The key is of a member that has no fallback. -/
def Evidence.KeyOfNoFallback (ev : Evidence) (P : Program) (k : Key) : Prop :=
  ∃ (p : Key) (l d : Nat) (D : Definition) (m : MemberDecl), k = p ++ [.label l] ∧
    ev.site p = some d ∧ P.definitions[d]? = some D ∧ D.member l = some m ∧
    m.expr = .given l none

/-- A request `c'` extends `c`: it keeps all of `c` and adds only keys of members without a fallback. -/
def Extends (c c' : Ctx) : Prop :=
  c'.prog = c.prog ∧ c'.δ = c.δ ∧ c'.ann = c.ann ∧
    (∀ k v, c.req k = some v → c'.req k = some v) ∧
    ∀ k, c.req k = none → c'.req k ≠ none → c.evidence.KeyOfNoFallback c.prog k

/-- Under extension a value stays the same value, and the final sources of a violation stay among
those of the new one. It is stated for the answers for the swept places of an accepted request and of
its extension, the places that evaluation reaches (12, theorem 7). -/
def Stability (c c' : Ctx) (A : Annotations) (L : Limits) (es es' : List Entry) : Prop :=
  Setup c A L → Setup c' A L → SweepLaw c (c.prog.bound A L.rows) es →
    SweepLaw c' (c'.prog.bound A L.rows) es' → Extends c c' → ∀ e ∈ es, ∀ e' ∈ es',
    e.place = e'.place →
      (∀ v, e.outcome = .val v → e'.outcome = .val v) ∧
      (∀ s ∈ e.outcome.sources, s.IsFinal = true → s ∈ e'.outcome.sources)

/-! ## The answer exists (theorem 2) -/

/-- For every accepted request there is an answer for the swept places, with at most as many entries
as the bound, each of them swept or read by a later one. -/
def AnswerExists (c : Ctx) (A : Annotations) (L : Limits) : Prop :=
  Setup c A L → ∃ es, SweepLaw c (c.prog.bound A L.rows) es

/-! ## List keys (theorem 9) -/

/-- Every key of a keyed table matches some values, and no values match the keys of two of its rows;
an `index` that gives a value holds the rows of every element, in order, each with the key that the
values of the members of the key of its instance are; a `lookup` that gives a value gives the
instance of the row whose key matches the values of its keys, all of which have a scalar. -/
def ListKeys (P : Program) (es : List Entry) : Prop :=
  ∀ i e, es[i]? = some e →
    let M := Memo.ofEntries (es.take i)
    (∀ rows, e.outcome = .val (.keyed rows) → Distinct rows ∧ ∀ r ∈ rows, ∀ p ∈ r.2, ¬ EmptyPart p) ∧
    (∀ Φ l rows, e.place = ⟨Φ, .index l⟩ → e.outcome = .val (.keyed rows) →
      ∃ v ts, M ⟨Φ, l⟩ = some (.val v) ∧ v.asList? = some ts ∧ ts.length = rows.length ∧
        ∀ p ∈ ts.zip rows, ∃ rs ps, Forces M p.1 rs (.val (.inst p.2.1)) ∧
          keyPlaces P p.2.1 = some ps ∧ Gets M ps (p.2.2.map Outcome.val)) ∧
    (∀ Φ t ks j, e.place = ⟨Φ, .lookup t ks⟩ → e.outcome = .val (.inst j) →
      ∃ (rows : List (Instance × List Value)) (key : List Value) (vs : List Value),
        M ⟨Φ, t⟩ = some (.val (.keyed rows)) ∧ (j, key) ∈ rows ∧
        Gets M (ks.map fun k => ⟨Φ, k⟩) (vs.map Outcome.val) ∧
        ∃ scs, vs.mapM scOf = some scs ∧ List.Forall₂ partMatches key scs)

end Lemma.Ir
