import LemmaVerified.Rules

/-! Change points (`CORE.md` 10.4) as statements. -/

open Aeneas Aeneas.Std Result

namespace Lemma.Rules

open answers programs planning

/-! ## The swept places -/

/-- The entry at an index has the place, and is swept. -/
def SweptAt (answer : Answer) (pl : Place) : Prop :=
  ∃ n ∈ answer.outlets.val, (answer.entries.val[n.val]?).map (·.place) = some pl

/-- The places that a value holds: the elements of a list that are places, and the fields of an
instance. -/
inductive Holds (p : Program) (frames : List Frame) : Val → Place → Prop
  | element {es pl} : Thunk.place pl ∈ es → Holds p frames (.list es) pl
  | item {es v pl} : Thunk.ready v ∈ es → Holds p frames v pl → Holds p frames (.list es) pl
  | field {w definition f} : definitionAt p frames w = some definition → f ∈ fields definition →
      Holds p frames (.instance w) ⟨w, f.2.2⟩

/-- A swept place: of a result of the root definition, or held by the value of an entry swept
before it. -/
def SweptBy (p : Program) (answer : Answer) (k : Nat) (pl : Place) : Prop :=
  (∃ d, p.definitions.val[p.root.val]? = some d ∧ ∃ o ∈ d.outlets.val,
    pl = (⟨2#usize, o.body⟩ : Place)) ∨
  ∃ (j : Nat) (n : Usize) (e : Entry) (v : Val), j < k ∧ answer.outlets.val[j]? = some n ∧
    answer.entries.val[n.val]? = some e ∧ out e.analysis.outcome = .value v ∧
    Holds p answer.frames.val v pl

/-- 10.4: the swept places of an answer, of which the results are the swept entries. -/
structure IsSwept (p : Program) (answer : Answer) : Prop where
  nodup : answer.outlets.val.Nodup
  roots : ∀ d, p.definitions.val[p.root.val]? = some d → ∀ o ∈ d.outlets.val,
    SweptAt answer ⟨2#usize, o.body⟩
  holds : ∀ n ∈ answer.outlets.val, ∀ e v pl, answer.entries.val[n.val]? = some e →
    out e.analysis.outcome = .value v → Holds p answer.frames.val v pl → SweptAt answer pl
  made : ∀ (k : Nat) (n : Usize), answer.outlets.val[k]? = some n → ∃ e,
    answer.entries.val[n.val]? = some e ∧ SweptBy p answer k e.place

/-- 10.4: an answer for the swept places. -/
def IsSweep (p : Program) (request : Request) (answer : Answer) : Prop :=
  (∃ outlets, IsAnswer p request { answer with outlets := outlets }) ∧ IsSwept p answer

/-! ## How entries depend on the instant -/

/-- How an entry depends on the request's instant: not at all, by being it, or by steps. -/
inductive Dep where
  | independent
  | clock
  | steps
deriving DecidableEq

/-- The dependences of the entries that are read. -/
def readDeps (ds : List Dep) (reads : List Read) : List Dep :=
  reads.map fun r => (ds[r.entry.val]?).getD .independent

/-- 10.4: a boundary occurrence, by the dependences of its operands. -/
def IsBoundary (op : Operator) (rs : List Dep) : Prop :=
  (Comparison op ∧ (rs = [.clock, .independent] ∨ rs = [.independent, .clock])) ∨
  (op = .Member ∧ rs = [.clock, .independent])

/-- The dependence of an entry by what it reads; none when it is continuous. -/
def passed (rs : List Dep) : Option Dep :=
  if .clock ∈ rs then none else if .steps ∈ rs then some .steps else some .independent

open Classical in
/-- 10.4: how an entry depends on the instant; none when it is continuous. -/
noncomputable def entryDep (p : Program) (ds : List Dep) (e : Entry) : Option Dep :=
  let rs := readDeps ds e.reads.val
  match (p.terms.val[e.place.term.val]?).map (·.term) with
  | some Term.Instant => some .clock
  | some (Term.Implicit _) => if .clock ∈ rs then some .clock else passed rs
  | some (Term.Primitive op _) => if IsBoundary op rs then some .steps else passed rs
  | _ => passed rs

/-- 10.4: the dependences of entries, none of which is continuous. -/
def AreDeps (p : Program) (entries : List Entry) (ds : List Dep) : Prop :=
  ds.length = entries.length ∧ ∀ (i : Nat) e, entries[i]? = some e → entryDep p ds e = ds[i]?

/-- No swept entry is the instant. -/
def NoClock (answer : Answer) (ds : List Dep) : Prop :=
  ∀ n ∈ answer.outlets.val, ds[n.val]? ≠ some .clock

/-! ## Boundaries -/

/-- The outcome of the entry that a read is of. -/
noncomputable def readOut (entries : List Entry) (reads : List Read) (k : Nat) : Option Out := do
  let r ← reads[k]?
  let e ← entries[r.entry.val]?
  some (out e.analysis.outcome)

/-- 10.4: the instants at which a comparison with a date changes, the request's instant being its
first operand or its second. -/
def Changes (op : Operator) (first : Bool) (d n : Int) : Prop :=
  match op with
  | .Less => n = if first then d else d + 1
  | .AtLeast => n = if first then d else d + 1
  | .Greater => n = if first then d + 1 else d
  | .AtMost => n = if first then d + 1 else d
  | .Is => n = d ∨ n = d + 1
  | _ => False

/-- 10.4: a boundary of an entry, as an instant. -/
def EntryBoundary (p : Program) (entries : List Entry) (ds : List Dep) (e : Entry) (n : Int) :
    Prop :=
  ∃ node op es, p.terms.val[e.place.term.val]? = some node ∧ node.term = .Primitive op es ∧
  let rs := readDeps ds e.reads.val
  (Comparison op ∧ rs = [.clock, .independent] ∧ ∃ d,
    readOut entries e.reads.val 1 = some (.value (.date d)) ∧
    Changes op true (Proofs.Calendar.instant d) n) ∨
  (Comparison op ∧ rs = [.independent, .clock] ∧ ∃ d,
    readOut entries e.reads.val 0 = some (.value (.date d)) ∧
    Changes op false (Proofs.Calendar.instant d) n) ∨
  (op = .Member ∧ rs = [.clock, .independent] ∧ ∃ a b,
    readOut entries e.reads.val 1 = some (.value (.range (.date a) (.date b))) ∧
    (n = Proofs.Calendar.instant a ∨ n = Proofs.Calendar.instant b))

/-- 10.4: a boundary, as an instant. -/
def Boundary (p : Program) (entries : List Entry) (ds : List Dep) (n : Int) : Prop :=
  ∃ e ∈ entries, EntryBoundary p entries ds e n

/-- 10.4: the boundary that is next after an instant, in its offset. -/
def IsNext (p : Program) (entries : List Entry) (ds : List Dep) (s : calendar.Date) :
    Option calendar.Date → Prop
  | some d => Boundary p entries ds (Proofs.Calendar.instant d) ∧
      ShiftedBy s (Proofs.Calendar.instant d - Proofs.Calendar.instant s) d ∧
      Proofs.Calendar.instant s < Proofs.Calendar.instant d ∧
      ∀ n, Boundary p entries ds n → Proofs.Calendar.instant s < n →
        Proofs.Calendar.instant d ≤ n
  | none => ∀ n, Boundary p entries ds n → Proofs.Calendar.instant s < n →
      ¬ ∃ d, ShiftedBy s (n - Proofs.Calendar.instant s) d

/-- A request at another instant. -/
def atInstant (request : Request) (s : calendar.Date) : Request := { request with instant := s }

/-- 12, theorem 8: between two change points, nothing changes but the instant itself. -/
def NothingChanges : Prop := ∀ (p : Program) (request : Request) (answer : Answer) (ds : List Dep)
    (next : Option calendar.Date) (s : calendar.Date),
  (∀ site, failing p site = none) → Proofs.Calendar.ValidDate request.instant →
  IsSweep p request answer → AreDeps p answer.entries.val ds → NoClock answer ds →
  IsNext p answer.entries.val ds request.instant next →
  Proofs.Calendar.ValidDate s → offsetOf s = offsetOf request.instant →
  Proofs.Calendar.instant request.instant ≤ Proofs.Calendar.instant s →
  (∀ d, next = some d → Proofs.Calendar.instant s < Proofs.Calendar.instant d) →
  ∃ answer', IsSweep p (atInstant request s) answer' ∧ answer'.frames = answer.frames ∧
    answer'.outlets = answer.outlets ∧
    answer'.entries.val.length = answer.entries.val.length ∧
    ∀ (i : Nat) e e', answer.entries.val[i]? = some e → answer'.entries.val[i]? = some e' →
      e'.place = e.place ∧ e'.reads = e.reads ∧ (ds[i]? ≠ some .clock → e'.analysis = e.analysis)

end Lemma.Rules
