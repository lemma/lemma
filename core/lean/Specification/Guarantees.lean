module
public import Specification.Analysis

/-! The guarantees of `CORE.md` 12 that are about what an evaluation reads, in mathematics of their
own. The files `Proofs/Meaning*` have a theorem for each of them. -/

@[expose] public section

namespace Lemma.Meaning

variable (P : Program) (σ : Request)

/-! ## The sites of an evaluation (7.13, 10.1, 10.4) -/

/-- The sites that a value holds: the elements of a list that are terms, and the fields of an
instance. -/
inductive Holds : Value → Site → Prop
  | element {ls Φ t} : Thunk.term Φ t ∈ ls → Holds (.list ls) (.term Φ t)
  | item {ls v s} : Thunk.ready v ∈ ls → Holds v s → Holds (.list ls) s
  | parameter {i D x p} : P.definitionOf i = some D → D.parameters[x]? = some p →
      Holds (.instance i) (.parameter i x)
  | result {i D q} : P.definitionOf i = some D → q ∈ D.results →
      Holds (.instance i) (.term i.frame q.body)

/-- 10.4: the swept sites: the results of the root, and what the value of a swept site holds. -/
inductive Swept : Site → Prop
  | root {D q} : P.definitions[P.root]? = some D → q ∈ D.results →
      Swept (.term (Instance.root P.root).frame q.body)
  | holds {s v s'} : Swept s → Derives P σ s (.value v) → Holds P v s' → Swept s'

/-- A site with its outcome and what it reads, all of it derived. -/
def Reads (s : Site) (o : Outcome) (rs : List Read) : Prop :=
  Rule P σ s o rs ∧ ∀ r ∈ rs, Derives P σ r.site r.outcome

/-- 10.1: the demanded sites of a site: itself, and those of what it reads. -/
inductive Demanded : Site → Site → Prop
  | self {s} : Demanded s s
  | read {s o rs r t} : Reads P σ s o rs → r ∈ rs → Demanded r.site t → Demanded s t

/-- A site that is demanded for a swept site. -/
def Reached (s : Site) : Prop := ∃ t, Swept P σ t ∧ Demanded P σ t s

/-- The key of the request value of a parameter. -/
def keyOf (i : Instance) (p : Parameter) : Key := i.path ++ [.label p.label]

/-! ## 5. Provenance -/

/-- 8: the causes with which an operator vetoes. -/
def causes : Operator → List Cause
  | .add | .subtract | .multiply => [.beyondExact]
  | .divide | .modulo => [.divisionByZero, .beyondExact]
  | .round | .floor | .ceiling => [.stepNotPositive, .beyondExact]
  | .less | .atMost | .greater | .atLeast | .range | .member => [.noOrdering]
  | .top => [.countNotWhole]
  | .entry => [.emptyKey]
  | .lookup => [.noOrdering, .noMatch]
  | .sqrt | .sin | .cos | .tan | .asin | .acos | .atan | .log | .exp | .power =>
    [.beyondExact, .outsideDomain, .divisionByZero, .notDecided]
  | .shiftDuration => [.notMicroseconds, .dateOutOfRange]
  | .shiftCalendar => [.notMonths, .dateOutOfRange]
  | .calendarYear | .calendarMonth | .calendarWeek => [.dateOutOfRange]
  | _ => []

/-- 3.2: the sites of vetoes. -/
inductive Source : Site → Cause → Prop
  | stated {Φ m} : Source (.term Φ (.veto m)) (.program m)
  /-- A predicate refuses what is no request value. -/
  | refuted {i x D p c} : P.definitionOf i = some D → D.parameters[x]? = some p →
      c ∈ p.predicates → i.argument x ≠ none ∨ σ (keyOf i p) = none →
      Source (.parameter i x) (.program c.message)
  | primitive {Φ op es m} : m ∈ causes op → Source (.term Φ (.primitive op es)) m
  | keep {Φ op es j m} : m ∈ causes op → Source (.term Φ (.keep op es j)) m
  | fresh {Φ op es F ω m} : m ∈ causes op → Source (.term Φ (.fresh op es F ω)) m
  | quantity {Φ n F u ω m} : m ∈ [Cause.beyondExact, .scaleNotPositive] →
      Source (.term Φ (.quantity n F u ω)) m
  | magnitude {Φ e F u m} : m ∈ [Cause.beyondExact, .scaleNotPositive] →
      Source (.term Φ (.magnitude e F u)) m
  | given {i x D p m} : P.definitionOf i = some D → D.parameters[x]? = some p →
      σ (keyOf i p) ≠ none → m ∈ [Cause.beyondExact, .scaleNotPositive, .noOrdering] →
      Source (.given i x) m
  | sorted {Φ d e b} : Source (.term Φ (.each (.sort d) e b)) .noOrdering
  | unmatched {Φ e b} : Source (.term Φ (.each .find e b)) .noMatch
  | sum {Φ k e b} : Source (.term Φ (.each (.sum k) e b)) .beyondExact
  | product {Φ k e b m} : m ∈ [Cause.beyondExact, .listEmpty] →
      Source (.term Φ (.each (.product k) e b)) m
  | total {Φ F ω e b} : Source (.term Φ (.total F ω e b)) .beyondExact
  | unique {Φ e b} : Source (.term Φ (.each .unique e b)) .noOrdering
  | index {Φ e b m} : m ∈ [Cause.noOrdering, .duplicateKey] →
      Source (.term Φ (.each .index e b)) m
  | end {Φ last e} : Source (.term Φ (.end last e)) .listEmpty

/-- A veto is that of a demanded site that is a source of it, and that reads no veto. -/
def VetoSource : Prop := ∀ s m, Derives P σ s (.veto m) →
  ∃ t rs, Demanded P σ s t ∧ Reads P σ t (.veto m) rs ∧ Source P σ t m ∧
    ∀ x ∈ rs, ¬ x.outcome.IsVeto

/-- 3.2: the sites of keys that are waited for, with what is wrong there. Nothing binds their
parameter. -/
inductive Awaits : Site → Key → Lack → Prop
  /-- Nothing is given, and the parameter is required. -/
  | missing {i x D p} : P.definitionOf i = some D → D.parameters[x]? = some p →
      i.argument x = none → σ (keyOf i p) = none → p.default = none → p.list = false →
      Awaits (.given i x) (keyOf i p) .missing
  /-- What is given has not the shape of the parameter. -/
  | shape {i x D p} : P.definitionOf i = some D → D.parameters[x]? = some p →
      i.argument x = none → σ (keyOf i p) = some .invalid → Awaits (.given i x) (keyOf i p) .shape
  /-- A predicate is false for the value that is given. -/
  | refused {i x D p c v} : P.definitionOf i = some D → D.parameters[x]? = some p →
      i.argument x = none → σ (keyOf i p) ≠ none → Derives P σ (.given i x) (.value v) →
      c ∈ p.predicates →
      Derives P σ (.term (.mk i [.ready v]) c.condition) (.value (.boolean false)) →
      Awaits (.parameter i x) (keyOf i p) (.refused c.message)

/-- What is waited for is some keys, and each has a demanded site that waits for it. -/
def WaitsSource : Prop := ∀ s N, (∀ i x, s ≠ .given i x) → Derives P σ s (.waits N) →
  N.Nonempty ∧ ∀ k l, (k, l) ∈ N → ∃ t, Demanded P σ s t ∧ Awaits P σ t k l

/-! ## 6. Stability -/

/-- A request has more data than another one: they have one instant, and where they differ, every
parameter that reads the key under the other one waits for it. Then the key was not given, or what it
was given was invalid or refused. A parameter with a default or of a list type does not wait for a key
that is not given. -/
structure More (σ' : Request) : Prop where
  instant : σ'.instant = σ.instant
  awaited : ∀ i x D p, Reached P σ (.parameter i x) → P.definitionOf i = some D →
    D.parameters[x]? = some p → i.argument x = none → σ' (keyOf i p) ≠ σ (keyOf i p) →
    ∀ o, Derives P σ (.parameter i x) o → ∃ N l, o = .waits N ∧ (keyOf i p, l) ∈ N

/-- If the site is the place of a request value, both requests give the same at its key. -/
def SameGiven (σ' : Request) (s : Site) : Prop := ∀ i x D p, s = .given i x →
  P.definitionOf i = some D → D.parameters[x]? = some p → σ' (keyOf i p) = σ (keyOf i p)

/-- More data never changes what is determined: a value stays the same value, and a veto stays a
veto. Of the place of a request value this is said where its key is the same: a value there may be
refused, and corrected. -/
def Stability : Prop := ∀ σ', More P σ σ' → ∀ s o o', Reached P σ s → SameGiven P σ σ' s →
  Derives P σ s o → Derives P σ' s o' →
    (∀ v, o = .value v → o' = .value v) ∧ (o.IsVeto → o'.IsVeto)

/-! ## 7. Explanations -/

/-- The outcome of a site, and what it reads, are determined by the outcomes of what it reads. -/
def Explained : Prop := ∀ (β : Site → Outcome) s o o' rs rs', Rule P σ s o rs → Rule P σ s o' rs' →
  (∀ r ∈ rs, r.outcome = β r.site) → (∀ r ∈ rs', r.outcome = β r.site) → o' = o ∧ rs' = rs

end Lemma.Meaning
