module
public import Proofs.Query.HostSpaceChecked
public import Proofs.Query.HostSpaceGraph
public import Proofs.Query.HostSpaceMeasure

/-! A refusal names a call that the host answered with `false`.

The statements of the checked calls hold for every machine whose decisions the host follows. The
machine `asked` keeps the decision of the machine where the host refuses a growth at a state that
calls of the host reach, and grants everything else. A host that meets the vector contracts for a
machine meets them for `asked`. So a statement that names a refusal of `asked` names a call of
`grow` that the host answers with `false` (`refused_call`), and no statement between the contracts
and the public calls changes.

`Reached` holds for every sequence of calls of the host from the initial state, as `StackHistory`
does. The run is one of these sequences. The statement does not say which one. -/

@[expose] public section

open Aeneas Aeneas.Std Result WP Lemma.Proofs Lemma.Link

namespace Lemma.Ir.Execution

open PlanRoom Lemma.eval

variable {M : Type}

/-- At the state `s` the host refuses a growth of `bytes`: it reports a capacity and an element
size for a vector, it is asked for more elements than that capacity, the size is below half of the
address space, and `grow` answers `false`. -/
def Denies (host : storage.Storage M) (m : Machine) (s : M) (bytes : Nat) : Prop :=
  ∃ (T : Type) (v : alloc.vec.Vec T) (cap stride count : Usize) (next : M),
    host.layout false s v = ok ((cap,stride),v) ∧ cap.val < count.val ∧
    count.val * stride.val = bytes ∧ bytes < 2 ^ (m.bits - 1) ∧
    host.grow s v count = ok (false,next,v)

/-- The states and histories that calls of the host reach from `start` after `prior`: a check of an
index that the word holds, or a growth above the reported capacity that the host granted. -/
inductive Reached (host : storage.Storage M) (m : Machine) (start : M) (prior : List Event) :
    M → List Event → Prop where
  | start : Reached host m start prior start prior
  | index {s history n} : Reached host m start prior s history → n < 2 ^ m.bits →
      Reached host m start prior s (history ++ [.index n])
  | grow {s next history} {T : Type} {v : alloc.vec.Vec T} {cap stride count : Usize} :
      Reached host m start prior s history →
      host.layout false s v = ok ((cap,stride),v) → cap.val < count.val →
      count.val * stride.val < 2 ^ (m.bits - 1) →
      host.grow s v count = ok (true,next,v) →
      Reached host m start prior next (history ++ [.allocate (count.val * stride.val)])

theorem Reached.extends {host : storage.Storage M} {m : Machine} {start s : M}
    {prior history : List Event} (reached : Reached host m start prior s history) :
    prior <+: history := by
  induction reached with
  | start => exact List.prefix_refl _
  | index _ _ ih => exact ih.trans (List.prefix_append _ _)
  | grow _ _ _ _ _ ih => exact ih.trans (List.prefix_append _ _)

/-- The live states of the caller that calls of the host reach. -/
def askedLive (host : storage.Storage M) (m : Machine) (live : M → List Event → Prop)
    (start : M) (prior : List Event) (s : M) (history : List Event) : Prop :=
  live s history ∧ Reached host m start prior s history

open Classical in
/-- The machine that decides as `m` where the host refuses a growth at a reached live state, and
grants every other request. -/
noncomputable def asked (host : storage.Storage M) (m : Machine) (live : M → List Event → Prop)
    (start : M) (prior : List Event) : Machine :=
  { m with grants := fun history bytes =>
      if ∃ s, askedLive host m live start prior s history ∧ Denies host m s bytes
      then m.grants history bytes else true }

variable {host : storage.Storage M} {m : Machine} {live : M → List Event → Prop} {start : M}
    {prior : List Event}

@[simp] theorem asked_bits : (asked host m live start prior).bits = m.bits := rfl

theorem asked_grants {history : List Event} {bytes : Nat} (yes : m.grants history bytes = true) :
    (asked host m live start prior).grants history bytes = true := by
  simp only [asked]
  split
  · exact yes
  · rfl

/-- A request that `asked` refuses is a call that the host refuses, and that `m` refuses. -/
theorem asked_refuses {history : List Event} {bytes : Nat}
    (no : (asked host m live start prior).grants history bytes = false) :
    m.grants history bytes = false ∧
      ∃ s, askedLive host m live start prior s history ∧ Denies host m s bytes := by
  simp only [asked] at no
  split at no
  · next call => exact ⟨no,call⟩
  · exact absurd no (by decide)

theorem asked_passed {history : List Event} (paid : Passed m history) :
    Passed (asked host m live start prior) history := by
  intro before event after split
  have met := paid before event after split
  cases event with
  | input | index | release => exact met
  | allocate n =>
    simp only [Event.check] at met ⊢
    by_cases small : n < 2 ^ (m.bits - 1)
    · by_cases yes : m.grants before n = true
      · simp [small,asked_grants yes]
      · simp [small,yes] at met
    · simp [small] at met

/-- A refusal, named by the call: calls of the host reach the live state `s` with the history
`before`, whose events the machine all met, and at `s` the host answers a growth of `bytes` with
`false`. -/
def RefusedCall (host : storage.Storage M) (m : Machine) (live : M → List Event → Prop)
    (start : M) (prior : List Event) (reason : storage.Stop) : Prop :=
  reason = .Refused ∧ ∃ s before bytes, Reached host m start prior s before ∧ live s before ∧
    Passed m before ∧ Denies host m s bytes ∧ m.grants before bytes = false

/-- A refusal of the machine `asked` is a refused call of the host. -/
theorem refused_call (passes : ∀ {s xs}, live s xs → Passed m xs) {from' : List Event}
    {reason : storage.Stop}
    (stop : Lemma.Machine.TotalRefused (asked host m live start prior) from' reason) :
    RefusedCall host m live start prior reason := by
  obtain ⟨kind,before,bytes,_,_,_,no⟩ := stop
  obtain ⟨denied,s,⟨here,reached⟩,call⟩ := asked_refuses no
  exact ⟨kind,s,before,bytes,reached,here,passes here,call,denied⟩

/-! The contracts of the host, for the machine `asked`. -/

variable {T : Type} {stride : Usize}

theorem AtCapacity.asked {s : M} {history : List Event} {v : alloc.vec.Vec T} {n i : Nat}
    (at_ : AtCapacity n host m live stride s history v i)
    (here : askedLive host m live start prior s history) :
    AtCapacity n host (Execution.asked host m live start prior)
      (askedLive host m live start prior) stride s history v i := by
  refine ⟨at_.observed,?_⟩
  intro count eq above room
  obtain ⟨cap,size,layout⟩ := at_.observed
  obtain ⟨next,call,resume⟩ := at_.grow count eq above room
  have over : cap.val < count.val := by omega
  cases decision : m.grants history (count.val * stride.val) with
  | true =>
    rw [decision] at call
    rw [asked_grants decision]
    exact ⟨next,call,fun _ => ⟨resume decision,.grow here.2 layout over room call⟩⟩
  | false =>
    rw [decision] at call
    have no : (Execution.asked host m live start prior).grants history
        (count.val * stride.val) = false := by
      simp only [Execution.asked]
      rw [ite_eq_left ⟨s,here,T,v,cap,stride,count,next,layout,over,rfl,room,call⟩]
      exact decision
    rw [no]
    exact ⟨next,call,fun yes => absurd yes (by decide)⟩

theorem QueryVector.asked (v : QueryVector T host m live stride) :
    QueryVector T host (Execution.asked host m live start prior)
      (askedLive host m live start prior) stride := by
  constructor
  intro s history here dst
  obtain ⟨n,enough,zero,atN⟩ := v.observe here.1 dst
  exact ⟨n,enough,zero,fun index => (atN index).asked here⟩

theorem SameLayout.asked {v : alloc.vec.Vec T} (same : SameLayout host live v) :
    SameLayout host (askedLive host m live start prior) v :=
  fun a b => same a.1 b.1

theorem IndexLive.asked (indices : IndexLive m live) :
    IndexLive (Execution.asked host m live start prior) (askedLive host m live start prior) :=
  fun here small => ⟨indices here.1 small,.index here.2 small⟩

theorem HeapVectors.asked {cell word : Usize} (v : HeapVectors host m live cell word) :
    HeapVectors host (Execution.asked host m live start prior)
      (askedLive host m live start prior) cell word :=
  ⟨v.cellSize,v.wordSize,v.cells.asked,v.words.asked,fun h => SameLayout.asked (v.cellLayout h),
    fun h => SameLayout.asked (v.slotLayout h)⟩

variable {s : InferenceLayout} {a : StrictAbi s} {t : TableAbi} {abi : DependencyAbi}
    {g : GraphAbi}

theorem InferenceVectors.asked (v : InferenceVectors host m live s) :
    InferenceVectors host (Execution.asked host m live start prior)
      (askedLive host m live start prior) s :=
  ⟨v.copyWord,v.dimensions.imp fun _ h => ⟨h.1,h.2.asked⟩,v.keys.imp fun _ h => ⟨h.1,h.2.asked⟩,
    v.binders.imp fun _ h => ⟨h.1,h.2.asked⟩,v.rows.asked,v.names.asked,v.terms.asked,
    v.ranking.asked⟩

theorem StrictVectors.asked (v : StrictVectors host m live a) :
    StrictVectors host (Execution.asked host m live start prior)
      (askedLive host m live start prior) a :=
  { v.toInferenceVectors.asked with
    width := v.width, heapStorage := v.heapStorage.asked, pairs := v.pairs.asked
    wide := v.wide.asked, words := v.words.asked, entries := v.entries.asked
    steps := v.steps.asked, facts := v.facts.asked, places := v.places.asked
    values := v.values.asked, known := v.known.asked, found := v.found.asked
    args := v.args.asked, enclosing := v.enclosing.asked, exponents := v.exponents.asked
    rationals := v.rationals.asked, idHeaders := v.idHeaders.asked
    argHeaders := v.argHeaders.asked, wordHeaders := v.wordHeaders.asked
    dimHeaders := v.dimHeaders.asked, enclosingHeaders := v.enclosingHeaders.asked }

theorem TableVectors.asked {v : StrictVectors host m live a} (tables : TableVectors v.strict t) :
    TableVectors (v.asked (start := start) (prior := prior)).strict t :=
  ⟨tables.items.asked,tables.rows.asked,tables.rowHeaders.asked,tables.words.asked,
    tables.groups.asked,tables.links.asked,tables.flags.asked,tables.pairs.asked,
    tables.indexes.asked⟩

theorem ForwardLayout.asked {v : StrictVectors host m live a} (layout : ForwardLayout v.strict) :
    ForwardLayout (v.asked (start := start) (prior := prior)).strict := by
  intro s history here
  obtain ⟨g,schedule⟩ := layout here.1
  exact ⟨g,fun t v active => schedule t v active.1⟩

theorem DependencyVectors.asked {b : DependencyMachine host m live}
    {b' : DependencyMachine host (Execution.asked host m live start prior)
      (askedLive host m live start prior)} (q : DependencyVectors b abi)
    (place : b'.strict.place = b.strict.place) : DependencyVectors b' abi :=
  ⟨place ▸ q.places.asked,q.flags.asked,q.records.asked,q.headers.asked,q.reached.asked,
    q.pairs.asked,q.ways.asked,q.walks.asked,q.factors.asked,q.reps.asked,q.entries.asked,
    q.candidates.asked,q.keys.asked,q.links.asked⟩

theorem GraphVectors.asked {b : DependencyMachine host m live}
    {b' : DependencyMachine host (Execution.asked host m live start prior)
      (askedLive host m live start prior)} (q : GraphVectors b g)
    (word : b'.strict.word = b.strict.word) (entry : b'.strict.entry = b.strict.entry)
    (header : b'.strict.header = b.strict.header) : GraphVectors b' g :=
  ⟨by rw [word,entry]; exact q.entrySize,entry ▸ q.keys.asked,q.givens.asked,q.sets.asked,
    q.edges.asked,q.pats.asked,header ▸ q.headers.asked,q.numbers.asked,q.output.asked,
    header ▸ q.siteHeaders.asked,q.siteRows.asked,q.stack.asked⟩

theorem MeasureVectors.asked {b : DependencyMachine host m live}
    {b' : DependencyMachine host (Execution.asked host m live start prior)
      (askedLive host m live start prior)} (q : MeasureVectors b g s)
    (word : b'.strict.word = b.strict.word)
    (header : b'.strict.header = b.strict.header) : MeasureVectors b' g s :=
  { q.toInferenceVectors.asked with
    word := q.word.trans word.symm, pair := q.pair, row := q.row.trans header.symm
    words := word ▸ q.words.asked, headers := header ▸ q.headers.asked
    coefficients := q.coefficients.imp fun _ h => ⟨h.1,h.2.asked⟩
    pivots := q.pivots.imp fun _ h => ⟨h.1,h.2.asked⟩ }

end Lemma.Ir.Execution
