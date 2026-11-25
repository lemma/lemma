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
  | holds {s a v s'} : Swept s → Derives P σ s a → a.outcome = .value v → Holds P v s' → Swept s'

/-- A site with its analysis and what it reads, all of it derived. -/
def Reads (s : Site) (a : Analysis) (rs : List Read) : Prop :=
  Rule P σ s a rs ∧ ∀ r ∈ rs, Derives P σ r.site r.analysis

/-- 10.2: the analyzed sites of a site. -/
inductive Analyzed : Site → Site → Prop
  | self {s} : Analyzed s s
  | read {s a rs r t} : Reads P σ s a rs → r ∈ rs → Analyzed r.site t → Analyzed s t

/-- 10.1: the demanded sites of a site. -/
inductive Demanded : Site → Site → Prop
  | self {s} : Demanded s s
  | read {s a rs r t} : Reads P σ s a rs → r ∈ rs → r.demanded → Demanded r.site t → Demanded s t

/-- A site that is analyzed for a swept site. -/
def Reached (s : Site) : Prop := ∃ t, Swept P σ t ∧ Analyzed P σ t s

/-- The key of the request value of a parameter. -/
def keyOf (i : Instance) (p : Parameter) : Key := i.path ++ [.label p.label]

/-! ## 5. Veto provenance -/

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

/-- 3.2: the sites of the reasons other than `missing`. -/
inductive Source : Site → Reason → Prop
  | user {Φ m} : Source (.term Φ (.veto .user m)) (.user m)
  | stated {Φ m} : Source (.term Φ (.veto .computation m)) (.computation (.program m))
  | invalidData {i x D p c} : P.definitionOf i = some D → D.parameters[x]? = some p →
      c ∈ p.predicates → i.argument x = none → σ (keyOf i p) ≠ none →
      Source (.parameter i x) (.invalidData (keyOf i p) c.message)
  | refuted {i x D p c} : P.definitionOf i = some D → D.parameters[x]? = some p →
      c ∈ p.predicates → i.argument x ≠ none ∨ σ (keyOf i p) = none →
      Source (.parameter i x) (.computation (.program c.message))
  | primitive {Φ op es m} : m ∈ causes op → Source (.term Φ (.primitive op es)) (.computation m)
  | keep {Φ op es j m} : m ∈ causes op → Source (.term Φ (.keep op es j)) (.computation m)
  | fresh {Φ op es F ω m} : m ∈ causes op → Source (.term Φ (.fresh op es F ω)) (.computation m)
  | quantity {Φ n F u ω m} : m ∈ [Cause.beyondExact, .scaleNotPositive] →
      Source (.term Φ (.quantity n F u ω)) (.computation m)
  | magnitude {Φ e F u m} : m ∈ [Cause.beyondExact, .scaleNotPositive] →
      Source (.term Φ (.magnitude e F u)) (.computation m)
  | given {i x D p m} : P.definitionOf i = some D → D.parameters[x]? = some p →
      σ (keyOf i p) ≠ none → m ∈ [Cause.beyondExact, .scaleNotPositive, .noOrdering] →
      Source (.given i x) (.computation m)
  | sorted {Φ d e b} : Source (.term Φ (.each (.sort d) e b)) (.computation .noOrdering)
  | unmatched {Φ e b} : Source (.term Φ (.each .find e b)) (.computation .noMatch)
  | sum {Φ k e b} : Source (.term Φ (.each (.sum k) e b)) (.computation .beyondExact)
  | product {Φ k e b m} : m ∈ [Cause.beyondExact, .listEmpty] →
      Source (.term Φ (.each (.product k) e b)) (.computation m)
  | total {Φ F ω e b} : Source (.term Φ (.total F ω e b)) (.computation .beyondExact)
  | unique {Φ e b} : Source (.term Φ (.each .unique e b)) (.computation .noOrdering)
  | index {Φ e b m} : m ∈ [Cause.noOrdering, .duplicateKey] →
      Source (.term Φ (.each .index e b)) (.computation m)
  | end {Φ last e} : Source (.term Φ (.end last e)) (.computation .listEmpty)

/-- A veto with a reason other than `missing` is that of a demanded site that is a source of its
reason, and that demands no site with that veto. -/
def VetoSource : Prop := ∀ s a r, Derives P σ s a → a.outcome = .veto r → r.Hard →
  ∃ t b rs, Demanded P σ s t ∧ Reads P σ t b rs ∧ b.outcome = .veto r ∧ Source P σ t r ∧
    ∀ x ∈ rs, x.demanded → x.analysis.outcome ≠ .veto r

/-- The keys of a veto for missing data are some, and each is of a demanded request value that is not
given, of a parameter that is required and that nothing binds. -/
def MissingSource : Prop := ∀ s a K, Derives P σ s a → (∀ i x, s ≠ .given i x) →
  a.outcome = .veto (.missing K) → K.Nonempty ∧ ∀ k ∈ K, ∃ i x D p, Demanded P σ s (.given i x) ∧
    P.definitionOf i = some D ∧ D.parameters[x]? = some p ∧ k = keyOf i p ∧ σ k = none ∧
    i.argument x = none ∧ p.default = none ∧ p.list = false

/-! ## 6. Stability, and the open and asked keys -/

/-- Every open key is of a required parameter that nothing binds and that the request does not
give. -/
def OpenRequired : Prop := ∀ s a, Derives P σ s a → (∀ i x, s ≠ .given i x) →
  ∀ k ∈ a.opened, ∃ i x D p, Analyzed P σ s (.given i x) ∧ P.definitionOf i = some D ∧
    D.parameters[x]? = some p ∧ k = keyOf i p ∧ σ k = none ∧ i.argument x = none ∧
    p.default = none ∧ p.list = false

/-- A request gives what another one gives, and more for required parameters only. -/
structure Extends (σ' : Request) : Prop where
  instant : σ'.instant = σ.instant
  same : ∀ k g, σ k = some g → σ' k = some g
  required : ∀ i x D p, Reached P σ (.parameter i x) → P.definitionOf i = some D →
    D.parameters[x]? = some p → σ (keyOf i p) = none → σ' (keyOf i p) ≠ none →
    p.default = none ∧ p.list = false

/-- More data changes no outcome without open keys, and turns no veto without asked keys into a
value. -/
def Stability : Prop := ∀ σ', Extends P σ σ' → ∀ s a a', Reached P σ s → Derives P σ s a →
  Derives P σ' s a' →
    (a.opened = ∅ → a'.outcome = a.outcome ∧ a'.opened = ∅) ∧
    ((∃ r, a.outcome = .veto r) → a.asked = ∅ → ∃ r, a'.outcome = .veto r)

/-! ## 7. Explanations -/

open Classical in
/-- The outcome of a site, and the sites it demands, are determined by the outcomes of those. -/
def Explained : Prop := ∀ (β : Site → Outcome) s a a' rs rs', Rule P σ s a rs → Rule P σ s a' rs' →
  (∀ r ∈ rs, r.demanded → r.analysis.outcome = β r.site) →
  (∀ r ∈ rs', r.analysis.outcome = β r.site) →
  a'.outcome = a.outcome ∧ (rs'.filter (·.demanded)).map (·.site) =
    (rs.filter (·.demanded)).map (·.site)

end Lemma.Meaning
