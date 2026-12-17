module
public import Proofs.Steps.ExactNumericKeys
public import Proofs.Heap.ExactOrder
public import Proofs.Heap.ExactHash
public import Proofs.Primitives.ExactComparison
public import Proofs.Primitives.NumericOrder
public import Proofs.Math.RadicalDifference
public import Proofs.Math.LinkRadicalOrder
public import Proofs.Math.LinkRadicalRound
public import Proofs.Math.AlgebraicValue
public import Proofs.Math.ExactKeys
public import Proofs.Math.ExactComparison
public import Proofs.Primitives.RadicalRound
public import Proofs.Math.QuadraticSign
public import Proofs.Math.BiquadraticSign
public import Proofs.Math.RadicalOrder
public import Proofs.Heap.RootScale
public import Proofs.Heap.UnitScale
public import Proofs.Math.UnitScale
public import Proofs.Heap.ExactRoot
public import Proofs.Heap.ExactOperand
public import Proofs.Heap.RootOperand
public import Proofs.ExactEvaluation
public import Proofs.LogarithmRead
public import Proofs.Heap.NumericRecord
public import Proofs.Heap.NumericDecisions
public import Proofs.Heap.NumericCache
public import Proofs.Heap.NumericWork
public import Proofs.Math.NumericBounds
public import Proofs.Heap.RootArithmetic
public import Proofs.Primitives.ApplyRoot
public import Proofs.Math.Biquadratic
public import Proofs.Math.QuadraticBasis
public import Proofs.Math.Quadratic
public import Proofs.Apply.Rule
public import Proofs.Apply.UnitRule
public import Proofs.Determinism
public import Proofs.Encode.Exists
public import Proofs.Encode.IntakeTop
public import Proofs.Encode.New
public import Proofs.F1.StepPrim
public import Proofs.Machine.Bytes
public import Proofs.Machine.RootExplain
public import Proofs.Machine.Response
public import Proofs.Machine.BytesCalls
public import Proofs.Machine.BytesStep
public import Proofs.Machine.BytesPrepared
public import Proofs.Machine.BytesStarts
public import Proofs.Machine.BytesEntry
public import Proofs.Machine.BytesSizes
public import Proofs.Machine.BytesQuery
public import Proofs.Bytes.Supply
public import Proofs.Bytes.RequestRoom
public import Proofs.Bytes.RequestLedger
public import Proofs.Room.RequestEntryBase
public import Proofs.Query.SearchRangeLoop
public import Proofs.Query.SearchRangeIsolated
public import Proofs.Query.SearchRangePlaced
public import Proofs.Query.SearchRangePlacedStep
public import Proofs.Query.SearchRangeCapacity
public import Proofs.Machine.MustRetained
public import Proofs.Room.RequestReads
public import Proofs.Room.RequestReadTable
public import Proofs.Room.IsolatedHeap
public import Proofs.Room.RequestFolds
public import Proofs.Query.RoomLedgerRequestGivenRun
public import Proofs.Query.RoomLedgerRequestPlaces
public import Proofs.Query.RoomLedgerRequestRuns
public import Proofs.Query.RoomLedgerRequestMemo
public import Proofs.Query.RoomLedgerRequestRoutes
public import Proofs.Query.RoomLedgerRequestSlots
public import Proofs.Query.RoomLedgerRequestAggregate
public import Proofs.Query.RoomLedgerRequestWorld
public import Proofs.Encode.SearchCount
public import Proofs.Machine.Explain
public import Proofs.Machine.ExplainBudget
public import Proofs.Math.LinkApproximate
public import Proofs.Math.RationalAccess
public import Proofs.Plan.Decisions
public import Proofs.Room.Decide
public import Proofs.Room.QueryRequest
public import Proofs.Plan.WidthBinders
public import Proofs.Room.SuppliedSteps
public import Proofs.Room.ReadMax
public import Proofs.Room.GstBound
public import Proofs.Room.RouteObjs
public import Proofs.Room.GivenRelObjs
public import Proofs.Room.GivenRelCover
public import Proofs.Steps.CursorFinal
public import Proofs.Steps.GivenFinal
public import Proofs.Steps.GrowGiven
public import Proofs.Steps.GrowGivenFinal
public import Proofs.Steps.GrowUnit
public import Proofs.Steps.GrowLists
public import Proofs.Steps.GrowTop
public import Proofs.Steps.GrowMap
public import Proofs.Steps.GrowEnd
public import Proofs.Steps.GrowQuant
public import Proofs.Steps.GrowElementwise
public import Proofs.Steps.GrowFold
public import Proofs.Steps.GrowFind
public import Proofs.Steps.GrowKeyed
public import Proofs.Steps.GrowLookup
public import Proofs.Steps.GrowJunction
public import Proofs.Steps.GrowPhase
public import Proofs.Steps.GrowStrict
public import Proofs.Steps.ListsAProofs
public import Proofs.Steps.ListsBProofs
public import Proofs.Steps.ListsCProofs
public import Proofs.Steps.PureProofs
public import Proofs.Steps.StepChoose
public import Proofs.Steps.StepJunction
public import Proofs.Steps.StepKeyedFinal
public import Proofs.Steps.StepLookup
public import Proofs.Steps.StepStrict
public import Proofs.Steps.StepViolate
public import Proofs.StepRefinesAll
public import Proofs.Bound
public import Proofs.Query.QueryRefines
public import Proofs.Explains
public import Proofs.FramesSited
public import Proofs.ListKeys
public import Proofs.PrimitiveDefined
public import Proofs.PrimitiveSound
public import Proofs.PrimitiveSoundAll
public import Proofs.ProvenanceTheorem
public import Proofs.RangeOrder
public import Proofs.RankFinal
public import Proofs.Reasons.AssembleCapacity
public import Proofs.Reports.FailsComplete
public import Proofs.Reports.ReportsCompleteOf
public import Proofs.Reports.ReportsPrimary
public import Proofs.SourcesStated
public import Proofs.SourcesStatedRaised
public import Proofs.TypeSound.LengthSound
public import Proofs.TypeSound.Main5
public import Proofs.Units
public import Proofs.Math.UnitProduct
public import Proofs.Math.UnitAmounts
public import Proofs.Steps.SizeFactor
public import Proofs.Math.UnitProductType
public import Proofs.F1.ScaleProduct
public import Proofs.F1.ScalePower
public import Proofs.F1.ScaleFactors
public import Proofs.F1.ExactAmount
public import Proofs.F1.AnswerScale
public import Proofs.Units2
public import Proofs.TotalExists
public import Proofs.SweepInTotal
public import Proofs.StabilityTotal
public import Proofs.QueryTheorems
public import Proofs.QueryEmptyCex
public import Proofs.QueryGraphs
public import Proofs.QueryGraphsWithPaths
public import Proofs.QueryGraphsPlan
public import Proofs.QueryIrrelevance
public import Proofs.QueryUnavoidable
public import Proofs.QueryOptionalRows
public import Proofs.ExecutionWord
public import Proofs.StructuralAnswers
public import Proofs.ListFallback
public import Proofs.InputMember
public import Proofs.InputLists
public import Proofs.Plan.ListDecision
public import Proofs.ExecutionStacks
public import Proofs.ExecutionRoots
public import Proofs.ExecutionRestart
public import Proofs.IntakeFinite
public import Proofs.Plan.FiniteExecution
public import Proofs.ConcreteDemand
public import Proofs.MandatoryWitness
public import Proofs.RecursiveKnown
public import Proofs.Query.RoomLedgerTail
public import Proofs.Query.RoomLedgerAStep
public import Proofs.Query.RoomLedgerCompute
public import Proofs.Query.RoomLedgerEnsureAt
public import Proofs.Query.RoomLedgerWalk
public import Proofs.Query.RoomLedgerWalkUniv
public import Proofs.Query.RoomLedgerWalkGlob
public import Proofs.Query.RoomLedgerWalkGlobSizes
public import Proofs.Query.RoomLedgerWalkGlobCover
public import Proofs.Query.RoomLedgerWalkChildren
public import Proofs.Query.RoomLedgerWalkApp
public import Proofs.Query.RoomLedgerWalkStep
public import Proofs.Query.RoomLedgerWalkGlobCount
public import Proofs.Query.RoomLedgerWalkGlobApps
public import Proofs.Query.RoomLedgerWalkGlobMembers
public import Proofs.Query.RoomLedgerWalkGlobChildren
public import Proofs.Query.RoomLedgerWalkGlobChild
public import Proofs.Query.RoomLedgerWalkGlobSteps
public import Proofs.Query.RoomLedgerWalkGlobBound
public import Proofs.Query.RoomLedgerWalkGlobTour
public import Proofs.Query.RoomLedgerWalkGlobReads
public import Proofs.Query.RoomLedgerWalkGlobRetry
public import Proofs.Query.RoomLedgerWalkGlobEdges
public import Proofs.Query.RoomLedgerWalkGlobChoice
public import Proofs.Query.RoomLedgerWalkGlobKids
public import Proofs.Query.RoomCountCntFin
public import Proofs.Query.RoomCountCntLen
public import Proofs.Query.RoomCountCntMc
public import Proofs.Query.RoomCountCntArg
public import Proofs.Query.RoomCountCntFamRec
public import Proofs.Query.RoomCountCntOccW
public import Proofs.Query.RoomCountCntReach
public import Proofs.Query.RoomCountCntFamRen
public import Proofs.Query.RoomCountCntRunFams
public import Proofs.Query.RoomLedgerMatCanon
public import Proofs.Query.RoomCountCntPos
public import Proofs.Query.RoomCountCntReads
public import Proofs.Query.RoomCountCntReadBounds
public import Proofs.Query.RoomCountCntWeights
public import Proofs.Query.RoomCountCntEdges
public import Proofs.Query.RoomCountCntMustNodes
public import Proofs.Query.RoomCountRenKb
public import Proofs.Query.RoomCountRenCount
public import Proofs.Query.RoomCountReqObjs
public import Proofs.Query.RoomCountWalkObj
public import Proofs.Query.RustSearchOneWit
public import Proofs.Query.RustSearchReadPlace
public import Proofs.Steps.GrowApply
public import Proofs.Query.RustAStepDoneFam
public import Proofs.Query.RustAStepFormHeld
public import Proofs.Query.QueryAStepOther
public import Proofs.Query.QueryAStepCover
public import Proofs.Query.QueryAStepCover1
public import Proofs.Query.QueryAStepCover2
public import Proofs.Query.QueryAStepCover3
public import Proofs.Query.QueryAStepCover4
public import Proofs.Query.RoomCountRenObjs
public import Proofs.Query.RoomCountRenRegion
public import Proofs.Query.RoomCountCloseTerms
public import Proofs.Query.RoomCountCloseRoom
public import Proofs.Query.RoomLedgerCloseRoom
public import Proofs.Query.RoomCountMustRoom
public import Proofs.Query.RoomCountMustRoomL
public import Proofs.Query.RoomCountRenOwn
public import Proofs.Query.RoomCountCloseMeets
public import Proofs.Query.RoomCountMustCanon
public import Proofs.Query.RoomCountUnivT
public import Proofs.Query.RoomCountEntRoots
public import Proofs.Query.RoomCountEntClose
public import Proofs.Query.RoomCountRenGlob
public import Proofs.Query.RoomCountRenGlobSwap
public import Proofs.Query.RoomCountRenGlobSwapRun
public import Proofs.Query.RoomCountRenOwnM
public import Proofs.Steps.GrowAll
public import Proofs.Query.RoomCountCntMustSplitRun
public import Proofs.Query.RoomCountCntMustSplitPosition
public import Proofs.Query.RoomCountCntMustSplitForce
public import Proofs.Query.RoomCountCntMustSplitCarrier

/-! The theorems of the core. The final theorem, theorem 0, is `answering`: the functions of the Rust
meet `Answering` by the refinements of every function, including `query` and `must`. The
others are proven of the Lean semantics, and `Proofs/Axioms.lean` prints the axioms of each:

| # | Theorem | Lean |
|---|---|---|
| 0 | Answering: `plan`, `intake`, `eval`, `sweep`, `total` and `explain` always answer, as the laws say; `explain` for every place of the request; `query` and `must` give exactly their sets of keys | `answering`, `Answering.explain_swept`, `Answering.explain_placed`, `Answering.query_exact`, `Answering.must_exact`, `Lemma.Link.sweepInTotal` |
| 0 | The reports of `plan`: a program is planned exactly when it has none, each is reported once, and the secondary flag is exact | `failsComplete`, `reportsExact`, `reportsComplete_of`, `reportsPrimary`, `Lemma.Link.reports_capacity` |
| 1 | Type soundness, and the length of every well-typed frame | `typeSoundness`, `lengthSoundness` |
| 2 | The answer exists, within the bound, for the swept places and for every place of the request | `answerExists_final`, `totalExists_final`, `answerWithinBound` |
| 3 | Determinism | `determinism`, `explainAgrees`, `explainOutcomes` |
| 4 | Provenance | `provenance`, `sourcesTidy`, `raisedOnce` |
| 5 | Explanation faithfulness | `explains` |
| 6 | Units | `amountsOfOneMeasure`, `stepsOfOneMeasure`, `dimensionsAdd`, `unitProducts`, `suppliedProducts`, `amountOverUnit`, `unitSizes`, `tablesLinked`, `derivedTablesLinked`, `amountsOfTheirMeasure`, `rangesOfOneMeasure`, `membersOfOneMeasure`, `sumsOfOneMeasure`, `sortsOfOneMeasure`, `keyedOfOneMeasure`, `lookupsOfOneMeasure`, `suppliedAmounts`, `suppliedSizes` |
| 7 | Stability, also of the places that evaluation does not reach; a violation whose sources are all final is kept as it is | `stability`, `stabilityTotal`, `stabilityTotalExact`, `framesSited` |
| | Range order | `rangeOrder` |
| 8 | Exact arithmetic is exact; an approximate function gives the result of `approximate` | `primitiveSound`, `primitiveSoundAll`, `exactArithmetic`, `approximateIsDefined`, `primitiveFlat`, `primitiveRequirements`, `primitiveRanges`, `orderingIsTotalPreorder`, `arithmeticDefined`, `roundingDefined`, `comparisonsDefined`, `simpleOperatorsDefined`, `approximateDefined`, `roundedIsNearest`, `precisionFailsOnlyNearHalves` |
| | Reading the exact stored fraction and rebuilding the original rational | `rationals_parts_ok`, `rationals_parts_roundtrip` |
| 9 | List keys | `listKeys`, `listKeys_eval` |
| 10 | A final violation is final | `finalIsFinal` |
| 11 | Empty request, available targets, coverage under widening and the exact missing keys. Least accepted predecessors give the static unions of needed and reach | `Answering.empty_request`, `Answering.empty_query`, `Answering.empty_unchanged`, `EmptyQuery.widens_iff`, `EmptyQuery.bounds`, `EmptyQuery.missed_iff`, `EmptyQuery.newly_known`, `EmptyQuery.reads`, `EmptyQuery.all_requests`, `EmptyQuery.static_union` |
| 11 | Querying a partial request: what it needs covers every present source; under extension it needs nothing new and knows only keys of its reach it lacked; keys outside what it needs and knows do not change the outcome; it needs nothing exactly when the outcome has no present source; a `must` key left unsupplied gives no value | `covering`, `shrinking`, `irrelevance`, `done`, `unavoidable` |
-/

@[expose] public section

open Lemma.Link Lemma.Ir

namespace Lemma.Proofs

/-- Functions that meet `Answering` give the explanation of every swept place: a swept place has an
entry in the answer of `sweep` (`SweepLaw`). -/
theorem Answering.explain_swept {F : Functions} (h : Answering F) {c : Ctx} {A : Annotations}
    {L : Limits} {π : Place} (hδ : c.δ = F.precision) (hc : c.Representable) (hS : Setup c A L)
    (hπ : Swept c (Memo.ofEntries (F.sweep c A L)) π) :
    ExplainLaw c π (F.explain c A L π) ∧ Entries.Agree (F.explain c A L π) (F.sweep c A L) ∧
      Entries.Agree (F.explain c A L π) (F.eval c A L) :=
  h.2.2.2.2.2.2.1 c A L π hδ hc hS ((h.2.2.2.2.1 c A L hδ hc hS).2.1 π hπ)

/-- Functions that meet `Answering` give the explanation of every place of the request, also of one
that evaluation does not reach: a place of the request has an entry in the answer of `total`
(`TotalLaw`). -/
theorem Answering.explain_placed {F : Functions} (h : Answering F) {c : Ctx} {A : Annotations}
    {L : Limits} {π : Place} (hδ : c.δ = F.precision) (hc : c.Representable) (hS : Setup c A L)
    (hπ : Placed c (Memo.ofEntries (F.total c A L)) π) :
    ExplainLaw c π (F.explain c A L π) ∧ Entries.Agree (F.explain c A L π) (F.total c A L) ∧
      Entries.Agree (F.explain c A L π) (F.sweep c A L) ∧
      Entries.Agree (F.explain c A L π) (F.eval c A L) :=
  h.2.2.2.2.2.2.2.2.2.1 c A L π hδ hc hS ((h.2.2.2.2.2.2.2.1 c A L hδ hc hS).2.1 π hπ)

/-- Functions that meet `Answering` give, for every place that has an entry in the answer of `total`,
two key graphs that spell exactly the keys that the answer for the place may still need and those it
knows. -/
theorem Answering.query_exact {F : Functions} (h : Answering F) {c : Ctx} {A : Annotations}
    {L : Limits} {π : Place} (hδ : c.δ = F.precision) (hc : c.Representable)
    (hL : L.Representable) (hS : Setup c A L) (hπ : HasEntry (F.total c A L) π) :
    (∀ k, Needed c A L π k ↔ (F.query c A L π).1.Spells k) ∧
    (∀ k, Known c A L π k ↔ (F.query c A L π).2.Spells k) :=
  h.2.2.2.2.2.2.2.2.2.2.1 c A L π hδ hc hL hS hπ

/-- Empty needs no premise on the request being discarded. Every root member is available.
Other targets are exactly the places of this total, including their frames. -/
theorem Answering.empty_request {F : Functions} (h : Answering F) {c : Ctx} {L : Limits}
    (hδ : c.δ = F.precision) (hp : c.prog.Representable)
    (ha : Annotations.Representable c.prog c.ann) (hl : L.Representable)
    (plan : Planned c.prog c.ann L) :
    let es := F.total c.empty c.ann L
    c.empty.Representable ∧ Setup c.empty c.ann L ∧ F.intake c.empty L = true ∧
    TotalLaw c.empty (c.prog.bound c.ann L.rows) es ∧
    (∀ π, c.RootPlace π → HasEntry es π) ∧
    (∀ π, HasEntry es π ↔ Placed c.empty (Memo.ofEntries es) π) := by
  have hc : c.empty.Representable := QueryTop.representable_none_of hp ha
  have hs := EmptyQuery.setup (c := c) plan rfl
  have ht := h.2.2.2.2.2.2.2.1 c.empty c.ann L hδ hc hs
  refine ⟨hc, hs, (h.2.2.1 c.empty L hc hl plan).mpr hs.intake, ht,
    (fun π hr => ht.2.1 π (.root hr)), fun π => ⟨?_, ht.2.1 π⟩⟩
  rintro ⟨e, he, rfl⟩
  exact ht.2.2.2 e he

/-- Compare the two pairs of graphs at the same place. Under widening the empty
needed graph covers every later need and every present source. An extra known key
is supplied and reached, but need never have been pending. -/
theorem Answering.empty_query {F : Functions} (h : Answering F) {c : Ctx} {A : Annotations}
    {L : Limits} {π : Place} (hδ : c.δ = F.precision) (hc : c.Representable)
    (hl : L.Representable) (hs : Setup c A L) (hw : Widens c.empty c)
    (h0 : HasEntry (F.total c.empty A L) π) (hπ : HasEntry (F.total c A L) π) :
    let g := F.query c.empty A L π
    let q := F.query c A L π
    (∀ k, q.1.Spells k → g.1.Spells k) ∧
    (∀ k, q.2.Spells k ↔ Reach c A L π k ∧ (g.2.Spells k ∨ c.req k ≠ none)) ∧
    (∀ k, q.1.Spells k ∨ q.2.Spells k → Reach c.empty A L π k) ∧
    (∀ e ∈ F.total c A L, e.place = π → ∀ s ∈ e.outcome.sources, s.requirement = .present →
      ∃ k, s.keyOf = some k ∧ g.1.Spells k) := by
  have hs0 := EmptyQuery.setup hs.planned hs.ann
  have hg := Answering.query_exact (c := c.empty) h hδ (QueryTop.representable_none hc) hl hs0 h0
  have hq := Answering.query_exact h hδ hc hl hs hπ
  have hb := EmptyQuery.bounds hs hw π
  refine ⟨fun k hk => (hg.1 k).mp ((hb k).1 ((hq.1 k).mpr hk)), ?_, ?_, ?_⟩
  · intro k
    rw [← hq.2 k, ← hg.2 k]
    exact (hb k).2.2.1
  · rintro k (hn | hk)
    · exact (hb k).2.1 (EmptyQuery.needed_reach ((hq.1 k).mpr hn))
    · exact (hb k).2.1 ((hq.2 k).mpr hk).1
  · intro e he heq s hmem hr
    have ht := h.2.2.2.2.2.2.2.1 c A L hδ hc hs
    obtain ⟨k, hk, hn⟩ := covering _ _ _ _ _ hs0 hs ht hw.1 e he s hmem hr
    rw [heq] at hn
    exact ⟨k, hk, (hg.1 k).mp hn⟩

/-- Without any widening hypothesis, the two graphs at empty still suffice to
certify an unchanged outcome when the request supplies none of their keys. -/
theorem Answering.empty_unchanged {F : Functions} (h : Answering F) {c : Ctx} {A : Annotations}
    {L : Limits} {e₀ e : Entry} (hδ : c.δ = F.precision) (hc : c.Representable)
    (hl : L.Representable) (hs : Setup c A L) (he₀ : e₀ ∈ F.total c.empty A L)
    (he : e ∈ F.total c A L) (hp : e₀.place = e.place)
    (agree : ∀ k, (F.query c.empty A L e₀.place).1.Spells k ∨
      (F.query c.empty A L e₀.place).2.Spells k → c.req k = none) :
    e.outcome = e₀.outcome := by
  have hs0 := EmptyQuery.setup hs.planned hs.ann
  have hc0 : c.empty.Representable := QueryTop.representable_none hc
  have ht := h.2.2.2.2.2.2.2.1
  have hg := Answering.query_exact (c := c.empty) h hδ hc0 hl hs0 ⟨e₀, he₀, rfl⟩
  exact irrelevance _ _ _ _ _ _ hs0 hs (ht c.empty A L hδ hc0 hs0) (ht _ _ _ hδ hc hs)
    rfl rfl rfl e₀ he₀ e he hp fun k hk => agree k (hk.imp (hg.1 k).mp (hg.2 k).mp)

/-- Functions that meet `Answering` give, for every place that has an entry in the answer of `total`,
every key, and then every key is one without which the place never has a value, or exactly the keys
that are. -/
theorem Answering.must_exact {F : Functions} (h : Answering F) {c : Ctx} {A : Annotations}
    {L : Limits} {π : Place} (hδ : c.δ = F.precision) (hc : c.Representable)
    (hL : L.Representable) (hS : Setup c A L) (hπ : HasEntry (F.total c A L) π) :
    match F.must c A L π with
    | .all => ∀ k, Must c A L π k
    | .keys ks => ∀ k, Must c A L π k ↔ k ∈ ks :=
  h.2.2.2.2.2.2.2.2.2.2.2 c A L π hδ hc hL hS hπ

/-- A witness omitting a row excludes every key below it from the actual
returned list. In particular the result cannot be the all-keys alternative. -/
theorem Answering.optional_row {F : Functions} (h : Answering F) {c w : Ctx}
    {A : Annotations} {L : Limits} {e : Entry} {v : Value}
    (hd : c.δ = F.precision) (hc : c.Representable) (hl : L.Representable)
    (hs : Setup c A L) (hw : Setup w A L) (hr : w.Representable)
    (hp : w.prog = c.prog) (hdw : w.δ = c.δ)
    (he : e ∈ F.total w A L) (hv : e.outcome = .val v)
    (hπ : HasEntry (F.total c A L) e.place)
    (q : Key) (l j : Nat)
    (absent : ∀ n, w.req (q ++ [.label l]) = some (.rows n) → j > n) :
    ∃ ks, F.must c A L e.place = .keys ks ∧
      ∀ rest : Key, q ++ [.label l, .position j] ++ rest ∉ ks := by
  have ht := h.2.2.2.2.2.2.2.1 w A L (hdw.trans hd) hr hw
  have exclude := Lemma.Ir.optional_row hw ht hp hdw (hw.ann.trans hs.ann.symm)
    he hv q l j absent
  have precise := Answering.must_exact h hd hc hl hs hπ
  cases hkeys : F.must c A L e.place with
  | all =>
    rw [hkeys] at precise
    exact (exclude [] (precise _)).elim
  | keys ks =>
    rw [hkeys] at precise
    exact ⟨ks, rfl, fun rest key => exclude rest ((precise _).mpr key)⟩

/-- The runtime's checked root evaluator returns an evaluation or a stack
storage failure justified by the host's observed capacity and grants. -/
theorem checkedRoots {M : Type} {host : eval.storage.Storage M}
    {machine : Execution.Machine} {initial : M}
    (physical : Execution.StackHost host machine initial)
    (width : machine.bits = Aeneas.Std.Usize.numBits) :
    Lemma.Machine.CheckedRoots host machine initial :=
  Lemma.Machine.checked_roots stepRefines stepCursor_proof determinism physical width

/-- A root answer can explain its reads directly when replay leaves room for a later total run. -/
theorem rootExplain : Lemma.Machine.RootExplain :=
  Lemma.Machine.root_explain stepRefines stepCursor_proof determinism

/-- The runtime can replay a successful checked memo directly when the
replay bound leaves room for a later total traversal. -/
theorem checkedRootExplain {M : Type} {host : eval.storage.Storage M}
    {machine : Execution.Machine} {initial : M}
    (physical : Execution.StackHost host machine initial)
    (width : machine.bits = Aeneas.Std.Usize.numBits) :
    Lemma.Machine.RootExplainFor (Lemma.Machine.CheckedRootRun host initial) :=
  Lemma.Machine.checked_explain stepRefines determinism (checkedRoots physical width)

/-- The Rust functions answer every representable request as the laws specify.
The query and must refinements derive their ledgers from the admitted plan
and the law of the total answer. -/
theorem answering : Answering rustFunctions :=
  have hm := Lemma.Machine.machine_of_step stepRefines
    stepCursor_proof Encode.newRefines determinism
  answering_of_refines Encode.newRefines (planRefines RoomDecide.room_proof) Encode.intakeRefines
    hm.1 hm.2.1 hm.2.2.1 hm.2.2.2
    (QueryTop.queryRefines stepRefines stepCursor_proof determinism)
    (QueryTop.mustRefines stepRefines stepCursor_proof determinism)
    Encode.encodeExists faithful_δRust determinism sweepInTotal

/-- The order on dependencies suffices to construct all three finite answers.
The sets of entries are nested, including their outcomes and ordered reads. -/
theorem finite_answers {c : Ctx} {A : Annotations} (h : StructuralSetup c A) :
    ∃ roots sweep total, Execution.Evaluation c roots ∧ Execution.Sweep c sweep ∧
      Execution.Total c total ∧ roots ⊆ sweep ∧ sweep ⊆ total := by
  obtain ⟨roots, hr⟩ := h.evaluate
  obtain ⟨sweep, hs⟩ := h.sweep
  obtain ⟨total, ht⟩ := h.total
  exact ⟨roots, sweep, total, hr, hs, ht, hr.in_sweep hs, hs.in_total ht⟩

open Aeneas Aeneas.Std Result in
/-- Finite answers for requests passing the extracted validation loop, including
programs whose only reports concern step or length budgets. This is existence
in the semantics, independent of capacity for a particular execution. -/
theorem finite_answers_of_reports {d : PlanData}
    {ctx : eval.context.Ctx} {heap : eval.heap.Heap} {c : Ctx} {L : Limits}
    (rep : PlanRep d c.prog c.ann L) (hp : c.prog.Representable)
    (ha : Annotations.Representable c.prog c.ann) (hl : L.Representable)
    {rs : alloc.vec.Vec plan.reports.Report}
    (call : plan.reports d.program d.annotations d.limits = ok rs)
    (onlyBounds : ∀ r ∈ rs.val, r.rejection = .Steps ∨ r.rejection = .Lengths)
    (hrep : CtxRep ctx heap c) (hwf : WfCtx ctx heap) :
    ∃ b total, eval.intake.intake_loop ctx.program ctx.annotations ctx.tables
      ctx.request.values ctx.request.entries ctx.request.first heap ctx.request.entries
      true 0#u128 0#usize = ok (heap,b,total) ∧
      (b = true ↔ c.FiniteIntake) ∧
      (b = true → ∃ roots sweep allEntries, Execution.Evaluation c roots ∧
        Execution.Sweep c sweep ∧ Execution.Total c allEntries ∧
        roots ⊆ sweep ∧ sweep ⊆ allEntries) := by
  obtain ⟨shape, scope, rank, typed⟩ := structural_of_reports
    (reports_proof RoomDecide.room_proof) rep hp ha hl call onlyBounds
  obtain ⟨b, total, result, valid, -⟩ := Encode.finite_intake_loop hrep hwf shape scope
  exact ⟨b, total, result, valid, fun h =>
    finite_answers (A := c.ann) ⟨shape, scope, rank, typed, rfl, valid.mp h⟩⟩

theorem finite_evaluation {c : Ctx} {A : Annotations} {L : Limits} (hs : Setup c A L) :
    ∃ es, Execution.Evaluation c es :=
  hs.structural.evaluate

/-- The evaluator returns precisely the entries of any root evaluation,
including their ordered reads. -/
theorem evaluation_entries {c : Ctx} {A : Annotations} {L : Limits}
    (hd : c.δ = rustFunctions.precision) (hc : c.Representable) (hs : Setup c A L)
    {es : List Entry} (h : Execution.Evaluation c es) :
    ∀ e, e ∈ rustFunctions.eval c A L ↔ e ∈ es :=
  (Execution.evalLaw_iff.mp (answering.2.2.2.1 c A L hd hc hs)).1.unique h

open Aeneas Aeneas.Std Result in
theorem admitted_setup {d : PlanData} {ctx : eval.context.Ctx}
    {heap after : eval.heap.Heap} {c : Ctx} {L : Limits}
    (planRep : PlanRep d c.prog c.ann L) (limits : L.Representable)
    (planned : plan.plan d.program d.annotations d.limits = ok (.Ok ()))
    (lists : plan.input_lists.missing_list_fallback d.program d.annotations = ok none)
    (rep : CtxRep ctx heap c) (wf : WfCtx ctx heap)
    (hc : c.Representable)
    (intake : eval.intake ctx heap d.limits.rows = ok (true,after)) :
    ListsNeverMissing c.prog c.ann ∧ after = heap ∧ Setup c c.ann L := by
  obtain ⟨r,call,post⟩ := planRefines RoomDecide.room_proof d c.prog c.ann L
    planRep hc.1 hc.2.1 limits
  rw [planned] at call
  obtain rfl := Result.ok_injective call
  have valid : Planned c.prog c.ann L := post.1
  obtain ⟨decision,run,iff,-⟩ := list_admission planRep hc.1 hc.2.1 limits planned
  rw [lists] at run
  obtain ⟨b,accepted,legal⟩ := Encode.intake_preserves rep wf planRep.2.2.2.2.2.2.1 valid
  rw [intake,ok.injEq,Prod.mk.injEq] at accepted
  obtain ⟨rfl,rfl⟩ := accepted
  have setup : Setup c c.ann L := ⟨valid,rfl,legal.mp rfl⟩
  exact ⟨iff.mp (Result.ok_injective run).symm,rfl,setup⟩

open Aeneas Aeneas.Std Result WP in
/-- The actual checked call after planner admission and intake. A successful
run needs no assumption about grants for any other allocation history. -/
theorem admitted_runtime {d : PlanData} {ctx : eval.context.Ctx}
    {heap after : eval.heap.Heap} {c : Ctx} {L : Limits}
    (planRep : PlanRep d c.prog c.ann L) (limits : L.Representable)
    (planned : plan.plan d.program d.annotations d.limits = ok (.Ok ()))
    (lists : plan.input_lists.missing_list_fallback d.program d.annotations = ok none)
    (rep : CtxRep ctx heap c) (wf : WfCtx ctx heap) (init : InitialHeap heap)
    (hc : c.Representable) (hd : c.δ = δRust)
    (intake : eval.intake ctx heap d.limits.rows = ok (true,after))
    {M : Type} {host : eval.storage.Storage M} {machine : Execution.Machine} {initial : M}
    (physical : Execution.StackHost host machine initial) (width : machine.bits = Usize.numBits) :
    ListsNeverMissing c.prog c.ann ∧ after = heap ∧
    eval.try_eval_with_roots host ctx after initial ⦃ r => match r.1 with
      | .Err reason => Execution.StackStop host machine initial (2^30) reason
      | .Ok (memo,roots) => ∃ es ps,
        HeapExtends heap r.2 ∧ MemoRep c ctx.program.exprs.nodes.val r.2 memo es ∧
        Execution.Evaluation c es ∧
        (∀ e, e ∈ rustFunctions.eval c c.ann L ↔ e ∈ es) ∧
        (∀ e ∈ es, Execution.Success c e.place c ↔ ∃ v, e.outcome = .val v) ∧
        List.Forall₂ (PlaceRep ctx.program.exprs.nodes.val r.2) roots.val ps ∧
        ∀ π, c.RootPlace π ↔ π ∈ ps ⦄ := by
  obtain ⟨safe,rfl,setup⟩ := admitted_setup planRep limits planned lists rep wf hc intake
  refine ⟨safe,rfl,spec_mono (checkedRoots physical width rep wf init hc hd setup) ?_⟩
  rintro ⟨result,h⟩ post
  cases result with
  | Err reason => exact post
  | Ok pair =>
    obtain ⟨memo,roots⟩ := pair
    obtain ⟨es,ps,-,ext,env,law,places,root⟩ := post
    have evaluation := (Execution.evalLaw_iff.mp law).1
    exact ⟨es,ps,ext,env.2.2.2.2.2.1,evaluation,evaluation_entries hd hc setup evaluation,
      fun _ found => evaluation.success_at setup.structural rfl rfl rfl found,places,root⟩

open Aeneas Aeneas.Std Result WP in
/-- A stop from the native root evaluator after admission needs a refused
allocation at a full work stack. The witness includes the successful prefix. -/
theorem admitted_root_stop {d : PlanData} {ctx : eval.context.Ctx}
    {heap after : eval.heap.Heap} {c : Ctx} {L : Limits}
    (planRep : PlanRep d c.prog c.ann L) (limits : L.Representable)
    (planned : plan.plan d.program d.annotations d.limits = ok (.Ok ()))
    (lists : plan.input_lists.missing_list_fallback d.program d.annotations = ok none)
    (rep : CtxRep ctx heap c) (wf : WfCtx ctx heap) (init : InitialHeap heap)
    (hc : c.Representable) (hd : c.δ = δRust)
    (intake : eval.intake ctx heap d.limits.rows = ok (true,after))
    {M : Type} {host : eval.storage.Storage M} {machine : Execution.Machine} {initial : M}
    (physical : Execution.StackHost host machine initial) (width : machine.bits = Usize.numBits)
    (native : machine.bits = 64)
    (stride : ∀ {state stack events} {b : Execution.Buffer},
      Execution.StackHistory host machine initial state stack events →
      b.At host state stack.items stack.top machine events → b.stride.val = 24)
    {reason : eval.storage.Stop} {stopped : eval.heap.Heap}
    (failure : eval.try_eval_with_roots host ctx after initial = ok (.Err reason,stopped)) :
    reason = .Refused ∧ ∃ state stack events, ∃ b : Execution.Buffer,
      Execution.StackHistory host machine initial state stack events ∧
      b.At host state stack.items stack.top machine events ∧
      stack.top.val < 2 ^ 30 ∧ b.capacity.val < stack.top.val+1 ∧
      machine.grants (events ++ [.index (stack.top.val+1)]) ((stack.top.val+1) * 24) = false := by
  obtain ⟨r,call,post⟩ := spec_imp_exists
    (admitted_runtime planRep limits planned lists rep wf init hc hd intake physical width).2.2
  rw [failure] at call
  obtain rfl := Result.ok_injective call
  exact Execution.StackStop.native post native stride

open Aeneas Aeneas.Std Result WP in
/-- Planning, list admission and intake suffice for the checked runtime call.
With stack space, every value, violation and ordered read agrees with evaluation. -/
theorem admitted_roots {d : PlanData} {ctx : eval.context.Ctx}
    {heap after : eval.heap.Heap} {c : Ctx} {L : Limits}
    (planRep : PlanRep d c.prog c.ann L) (limits : L.Representable)
    (planned : plan.plan d.program d.annotations d.limits = ok (.Ok ()))
    (lists : plan.input_lists.missing_list_fallback d.program d.annotations = ok none)
    (rep : CtxRep ctx heap c) (wf : WfCtx ctx heap) (init : InitialHeap heap)
    (hc : c.Representable) (hd : c.δ = δRust)
    (intake : eval.intake ctx heap d.limits.rows = ok (true,after))
    {M : Type} {host : eval.storage.Storage M} {machine : Execution.Machine} {initial : M}
    (physical : Execution.StackHost host machine initial) (width : machine.bits = Usize.numBits)
    (room : Execution.StackRoom host machine initial (2^30)) :
    ListsNeverMissing c.prog c.ann ∧ after = heap ∧
    ∃ memo roots h es ps,
      eval.try_eval_with_roots host ctx after initial = ok (.Ok (memo,roots),h) ∧
      MemoRep c ctx.program.exprs.nodes.val h memo es ∧
      (∀ e, e ∈ rustFunctions.eval c c.ann L ↔ e ∈ es) ∧
      (∀ e ∈ es, Execution.Success c e.place c ↔ ∃ v, e.outcome = .val v) ∧
      List.Forall₂ (PlaceRep ctx.program.exprs.nodes.val h) roots.val ps ∧
      ∀ π, c.RootPlace π ↔ π ∈ ps := by
  obtain ⟨safe,unchanged,checked⟩ :=
    admitted_runtime planRep limits planned lists rep wf init hc hd intake physical width
  obtain ⟨⟨result,h⟩,call,post⟩ := spec_imp_exists checked
  cases result with
  | Err reason => exact (room.no_stop reason post).elim
  | Ok pair =>
    obtain ⟨memo,roots⟩ := pair
    obtain ⟨es,ps,-,env,_,entries,success,places,root⟩ := post
    exact ⟨safe,unchanged,memo,roots,h,es,ps,call,env,entries,success,places,root⟩

theorem sweep_entries {c : Ctx} {A : Annotations} {L : Limits}
    (hd : c.δ = rustFunctions.precision) (hc : c.Representable) (hs : Setup c A L)
    {es : List Entry} (h : Execution.Sweep c es) :
    ∀ e, e ∈ rustFunctions.sweep c A L ↔ e ∈ es :=
  (Execution.sweepLaw_iff.mp (answering.2.2.2.2.1 c A L hd hc hs)).1.unique h

theorem total_entries {c : Ctx} {A : Annotations} {L : Limits}
    (hd : c.δ = rustFunctions.precision) (hc : c.Representable) (hs : Setup c A L)
    {es : List Entry} (h : Execution.Total c es) :
    ∀ e, e ∈ rustFunctions.total c A L ↔ e ∈ es :=
  (Execution.totalLaw_iff.mp (answering.2.2.2.2.2.2.2.1 c A L hd hc hs)).1.unique h

open Aeneas Aeneas.Std Result in
/-- A runtime that restarts from the admitted request and computes the total
memo retains every ordinary entry, including each dependency list in order. -/
theorem admitted_total {d : PlanData} {ctx : eval.context.Ctx}
    {heap after : eval.heap.Heap} {c : Ctx} {L : Limits}
    (planRep : PlanRep d c.prog c.ann L) (limits : L.Representable)
    (planned : plan.plan d.program d.annotations d.limits = ok (.Ok ()))
    (lists : plan.input_lists.missing_list_fallback d.program d.annotations = ok none)
    (rep : CtxRep ctx heap c) (wf : WfCtx ctx heap) (init : InitialHeap heap)
    (hc : c.Representable) (hd : c.δ = δRust)
    (intake : eval.intake ctx heap d.limits.rows = ok (true,after)) :
    ∃ memo h es, eval.total ctx after = ok (memo,h) ∧
      MemoRep c ctx.program.exprs.nodes.val h memo es ∧
      (∀ e, e ∈ rustFunctions.total c c.ann L ↔ e ∈ es) ∧
      (∀ roots, Execution.Evaluation c roots → roots ⊆ es) := by
  obtain ⟨-,rfl,setup⟩ := admitted_setup planRep limits planned lists rep wf hc intake
  obtain ⟨memo,h,run,-,⟨es,mem⟩,law⟩ :=
    Lemma.Machine.total_proof stepRefines stepCursor_proof determinism ctx after c L rep wf init hc hd setup
  have total := (Execution.totalLaw_iff.mp (law es mem)).1
  obtain ⟨fs,sweep⟩ := setup.structural.sweep
  exact ⟨memo,h,es,run,mem,total_entries hd hc setup total,
    fun _ roots => List.Subset.trans (roots.in_sweep sweep) (sweep.in_total total)⟩

open Aeneas Aeneas.Std Result WP in
/-- A restart after a successful checked run rebuilds the admitted heap from
its path prefix. The new memo retains the actual first run's entries, even if
the later computation allocates different cell indices. -/
theorem admitted_restart {d : PlanData} {ctx : eval.context.Ctx}
    {heap after : eval.heap.Heap} {c : Ctx} {L : Limits}
    (planRep : PlanRep d c.prog c.ann L) (limits : L.Representable)
    (planned : plan.plan d.program d.annotations d.limits = ok (.Ok ()))
    (lists : plan.input_lists.missing_list_fallback d.program d.annotations = ok none)
    (rep : CtxRep ctx heap c) (wf : WfCtx ctx heap) (init : InitialHeap heap)
    (hc : c.Representable) (hd : c.δ = δRust)
    (intake : eval.intake ctx heap d.limits.rows = ok (true,after))
    {M : Type} {host : eval.storage.Storage M} {machine : Execution.Machine} {initial : M}
    (physical : Execution.StackHost host machine initial) (width : machine.bits = Usize.numBits)
    (paths : Execution.RequestPaths heap)
    {memo : eval.outcome.Memo} {roots} {finished : eval.heap.Heap}
    (call : eval.try_eval_with_roots host ctx after initial = ok (.Ok (memo,roots),finished)) :
    Execution.requestHeap finished heap.cells.val.length = ok heap ∧
    ∃ total dst es all, eval.total ctx heap = ok (total,dst) ∧
      MemoRep c ctx.program.exprs.nodes.val finished memo es ∧
      MemoRep c ctx.program.exprs.nodes.val dst total all ∧
      (∀ e, e ∈ rustFunctions.eval c c.ann L ↔ e ∈ es) ∧
      (∀ e, e ∈ rustFunctions.total c c.ann L ↔ e ∈ all) ∧ es ⊆ all := by
  obtain ⟨-,same,checked⟩ :=
    admitted_runtime planRep limits planned lists rep wf init hc hd intake physical width
  rw [call,spec_ok] at checked
  obtain ⟨es,_,ext,first,evaluation,entries,_⟩ := checked
  obtain ⟨total,dst,all,run,second,answers,includes⟩ :=
    admitted_total planRep limits planned lists rep wf init hc hd intake
  rw [same] at run
  exact ⟨paths.restore ext,total,dst,es,all,run,first,second,entries,answers,includes es evaluation⟩

open Aeneas Aeneas.Std Result in
/-- Each dependency call starts at the completed memo. The root may be an
ID retained from the ordinary evaluation before that memo was built. -/
def RootDependencies (ctx : eval.context.Ctx) (c : Ctx) (L : Limits)
    (heap : eval.heap.Heap) (memo : eval.outcome.Memo) : Prop :=
  ∀ (place : eval.outcome.Place) (π : Place) (rl : plan.reports.Limits),
    PlaceRep ctx.program.exprs.nodes.val heap place π → c.RootPlace π → LimitsRep rl L →
    (∃ gn gk next, eval.query ctx heap memo place rl.rows = ok ((gn,gk),next) ∧
      (∀ k, Needed c c.ann L π k ↔ (decodeGraph gn).Spells k) ∧
      (∀ k, Known c c.ann L π k ↔ (decodeGraph gk).Spells k) ∧
      QueryTop.GraphSizes c c.ann L π (decodeGraph gn) (decodeGraph gk) ∧
      Lemma.Machine.QueryBuffers ctx heap place rl.rows gn gk next) ∧
    (∃ mk next, eval.must ctx heap memo place rl.rows = ok (mk,next) ∧
      Lemma.Machine.MustBuffers (QueryTop.mustCtx ctx) heap place rl.rows mk next ∧
      match mk with
      | .All => ∀ k, Must c c.ann L π k
      | .Keys ks =>
        (∃ xs, List.Forall₂ (fun i k => PathRep next i.val k) ks.val xs) ∧
        ∀ xs, List.Forall₂ (fun i k => PathRep next i.val k) ks.val xs →
          ∀ k, Must c c.ann L π k ↔ k ∈ xs)

open Aeneas Aeneas.Std Result in
/-- Completing the same response preserves its original root IDs, memo and
ordered reads, including those of a root whose result is a violation. -/
def CompletesResponse (ctx : eval.context.Ctx) (c : Ctx) (L : Limits)
    (start : eval.heap.Heap) (memo : eval.outcome.Memo) (es : List Entry)
    (roots : List eval.outcome.Place) (ps : List Place) : Prop :=
  ∃ total dst all, eval.total ctx start = ok (total,dst) ∧ HeapExtends start dst ∧
    MemoRep c ctx.program.exprs.nodes.val dst memo es ∧
    List.Forall₂ (PlaceRep ctx.program.exprs.nodes.val dst) roots ps ∧
    MemoRep c ctx.program.exprs.nodes.val dst total all ∧
    (∀ e, e ∈ rustFunctions.total c c.ann L ↔ e ∈ all) ∧ es ⊆ all ∧
    Lemma.Machine.RootLookup ctx dst c roots total all ∧ RootDependencies ctx c L dst total

open Aeneas Aeneas.Std Result WP in
/-- Both ways of upgrading the checked root memo in place, directly and
after explaining a root with sufficient replay room. -/
theorem admitted_completion {d : PlanData} {ctx : eval.context.Ctx}
    {heap after : eval.heap.Heap} {c : Ctx} {L : Limits}
    (planRep : PlanRep d c.prog c.ann L) (limits : L.Representable)
    (planned : plan.plan d.program d.annotations d.limits = ok (.Ok ()))
    (lists : plan.input_lists.missing_list_fallback d.program d.annotations = ok none)
    (rep : CtxRep ctx heap c) (wf : WfCtx ctx heap) (init : InitialHeap heap)
    (hc : c.Representable) (hd : c.δ = δRust)
    (intake : eval.intake ctx heap d.limits.rows = ok (true,after))
    {M : Type} {host : eval.storage.Storage M} {machine : Execution.Machine} {initial : M}
    (physical : Execution.StackHost host machine initial) (width : machine.bits = Usize.numBits)
    {memo : eval.outcome.Memo} {roots} {finished : eval.heap.Heap}
    (call : eval.try_eval_with_roots host ctx after initial = ok (.Ok (memo,roots),finished)) :
    ∃ es ps, (∀ e, e ∈ rustFunctions.eval c c.ann L ↔ e ∈ es) ∧
      List.Forall₂ (PlaceRep ctx.program.exprs.nodes.val finished) roots.val ps ∧
      (∀ π, c.RootPlace π ↔ π ∈ ps) ∧
      Lemma.Machine.RootLookup ctx finished c roots.val memo es ∧
      (finished.cells.val.length ≤ 2 ^ 40 →
        CompletesResponse ctx c L finished memo es roots.val ps) ∧
      (∀ place π, PlaceRep ctx.program.exprs.nodes.val finished place π → c.RootPlace π →
        finished.cells.val.length + (16 + 4 * longest + 2 ^ 29) * memo.entries.val.length ≤ 2 ^ 40 →
        ∃ xs replay entries, eval.explain ctx finished memo place = ok (xs,replay) ∧
          List.Forall₂ (ExplainedRep ctx.program.exprs.nodes.val replay) xs.val entries ∧
          ExplainLaw c π entries ∧ CompletesResponse ctx c L replay memo es roots.val ps) := by
  obtain ⟨-,same,setup⟩ := admitted_setup planRep limits planned lists rep wf hc intake
  subst after
  have check := checkedRoots physical width rep wf init hc hd setup
  rw [call,spec_ok] at check
  obtain ⟨es,ps,order,-,env,law,places,rootsOk⟩ := check
  have evaluation := (Execution.evalLaw_iff.mp law).1
  have first := env.2.2.2.2.2.1
  have complete : ∀ start, HeapExtends finished start →
      WfHeap ctx.program.exprs.nodes.val start → InitialHeap start →
      CompletesResponse ctx c L start memo es roots.val ps := by
    intro start ext valid small
    have ctxRep := Lemma.Machine.ctxRep_mono ext env.2.1 env.1
    have well := Lemma.Machine.wfCtx_mono ext valid env.2.1
    obtain ⟨total,dst,all,run,grow,last,answer⟩ :=
      Lemma.Machine.total_extends stepRefines stepCursor_proof determinism
        ctxRep well small hc hd setup
    have combined := HeapSpec.heapExtends_trans ext grow
    have result := (Execution.totalLaw_iff.mp answer).1
    obtain ⟨fs,sweep⟩ := setup.structural.sweep
    have includes := List.Subset.trans (evaluation.in_sweep sweep) (sweep.in_total result)
    refine ⟨total,dst,all,run,grow,HeapSpec.heapExtends_memo combined first,
      places.imp (fun _ _ h => HeapSpec.heapExtends_place combined h),
      last.2.2.2.2.2.1,total_entries hd hc setup result,
      includes,Lemma.Machine.root_lookup last.1 last.2.1 order
        (Lists.placesMono combined places) last.2.2.2.2.2.1 ?_,?_⟩
    · intro π root
      obtain ⟨e,found,here⟩ := law.2.1 π root
      exact ⟨e,includes found,here⟩
    intro place π rl atPlace root rows
    obtain ⟨e,found,here⟩ := law.2.1 π root
    have entry : HasEntry all π := ⟨e,includes found,here⟩
    exact ⟨QueryTop.queryWithBytes stepRefines stepCursor_proof determinism
      ctx start dst c L rl total all place π ctxRep well small hc hd setup rows limits run
      last.2.1.2.2.1 last.2.2.2.2.2.1 atPlace entry,
      QueryTop.mustWithBytes stepRefines stepCursor_proof determinism
      ctx start dst c L rl total all place π ctxRep well small hc hd setup rows limits run
      last.2.1.2.2.1 last.2.2.2.2.2.1 atPlace entry⟩
  refine ⟨es,ps,evaluation_entries hd hc setup evaluation,places,rootsOk,
    Lemma.Machine.root_lookup env.1 env.2.1 order places first law.2.1,?_,?_⟩
  · intro room
    exact complete finished (HeapSpec.heapExtends_refl _) env.2.1.2.2.1
      ⟨room,env.2.2.2.2.2.2.2.2.1⟩
  · intro place π atPlace root room
    obtain ⟨-,xs,replay,read,valid,small,-,ext,⟨entries,decoded⟩,explains⟩ :=
      checkedRootExplain physical width ctx heap finished c L memo es place π rep wf init hc hd
        setup ⟨roots,call⟩ first atPlace (law.2.1 π root) room
    exact ⟨xs,replay,entries,read,decoded,explains entries decoded,complete replay ext valid small⟩


/-- Every key reported by the implementation occurs in every successful
input for the same place. The witnesses can be chosen independently of
the key being tested. -/
theorem mandatory_inputs {c : Ctx} {A : Annotations} {L : Limits} {π : Place}
    (hd : c.δ = rustFunctions.precision) (hc : c.Representable) (hl : L.Representable)
    (hs : Setup c A L) (hp : HasEntry (rustFunctions.total c A L) π) :
    ∃ ws : Finset Ctx, (∀ w ∈ ws, SuccessfulInput c A L π w) ∧
      (∀ k, RequiredInput (SuccessfulInput c A L π) k ↔ ∀ w ∈ ws, w.req k ≠ none) ∧
      (match rustFunctions.must c A L π with
      | .all => ∀ k, RequiredInput (SuccessfulInput c A L π) k
      | .keys ks => ∀ k ∈ ks, RequiredInput (SuccessfulInput c A L π) k) := by
  obtain ⟨ws,ok,eq⟩ := RequiredInput.witnesses (success := SuccessfulInput c A L π)
    (fun _ hw => hw.intake)
  refine ⟨ws,ok,eq,?_⟩
  have hm := Answering.must_exact answering hd hc hl hs hp
  cases h : rustFunctions.must c A L π with
  | all =>
    rw [h] at hm
    exact fun k => (hm k).required
  | keys ks =>
    rw [h] at hm
    exact fun k hk => ((hm k).mpr hk).required
/-- For the same program and place, the existing result admits a finite
certificate of all losses caused by widening the request family. Each loss
has a successful input whose supplied weight exceeds the former allowance. -/
theorem mandatory_preservation {c : Ctx} {A : Annotations} {L : Limits} {π : Place}
    (hd : c.δ = rustFunctions.precision) (hc : c.Representable) (hl : L.Representable)
    (hs : Setup c A L) (hp : HasEntry (rustFunctions.total c A L) π) :
    let r := rustFunctions.must c A L π
    ∃ samples : List (List Key),
      (∀ ks ∈ samples, ∃ w, Execution.Success c π w ∧ ∀ k, k ∈ ks ↔ w.req k ≠ none) ∧
      (∀ k, (samples.foldl MustKeys.intersect r).requires k ↔
        r.requires k ∧ RequiredInput (Execution.Success c π) k) ∧
      ∀ k, r.requires k → ¬ (samples.foldl MustKeys.intersect r).requires k →
        ∃ w, ∃ h : Execution.Success c π w, w.req k = none ∧
          L.rows < h.1.finite.toFinset.sum (fun key => ((w.req key).map ReqVal.weight).getD 0) := by
  intro r
  obtain ⟨samples,legal,complete⟩ := r.witnesses (Execution.Success c π) (fun _ hw => hw.1)
  refine ⟨samples,legal,complete,?_⟩
  intro k old lost
  have required : Must c A L π k := by
    have exactKeys := Answering.must_exact answering hd hc hl hs hp
    unfold r at old
    cases eq : rustFunctions.must c A L π with
    | all => rw [eq] at exactKeys; exact exactKeys k
    | keys ks =>
      rw [eq] at exactKeys old
      exact (exactKeys k).mpr old
  have missed : ¬ RequiredInput (Execution.Success c π) k :=
    fun h => lost ((complete k).mpr ⟨old,h⟩)
  unfold RequiredInput at missed
  push Not at missed
  obtain ⟨w,ok,absent⟩ := missed
  exact ⟨w,ok,absent,ok.overweight hs required absent⟩


/-- A list with a fallback is never requested by the needed graph.
The known graph spells its key precisely when the query reaches it. -/
theorem list_dependencies {c : Ctx} {A : Annotations} {L : Limits}
    (hd : c.δ = rustFunctions.precision) (hc : c.Representable) (hl : L.Representable)
    (hs : Setup c A L) (lists : ListsNeverMissing c.prog c.ann)
    {e : Entry} (he : e ∈ rustFunctions.total c A L)
    {k : Key} (key : c.evidence.ListInput c.prog k) :
    ¬ (rustFunctions.query c A L e.place).1.Spells k ∧
      ((rustFunctions.query c A L e.place).2.Spells k ↔ Reach c A L e.place k) := by
  have ht := answering.2.2.2.2.2.2.2.1 c A L hd hc hs
  have exactKeys := Answering.query_exact answering hd hc hl hs (π := e.place) ⟨e,he,rfl⟩
  exact ⟨fun h => lists.not_needed hs ht he key ((exactKeys.1 k).mpr h),
    (exactKeys.2 k).symm.trans (lists.known key)⟩

/-- On every legal input key the actual needed graph uses the exact
row path of the pending read. -/
theorem needed_at_key {c : Ctx} {A : Annotations} {L : Limits}
    (hd : c.δ = rustFunctions.precision) (hc : c.Representable) (hl : L.Representable)
    (hs : Setup c A L) (lists : ListsNeverMissing c.prog c.ann)
    {e : Entry} (he : e ∈ rustFunctions.total c A L)
    {k : Key} (key : c.evidence.KeyOf c.prog k) :
    (rustFunctions.query c A L e.place).1.Spells k ↔
      ∃ Φ l, Pending (c.widening A L) e.place ⟨Φ, .given l none⟩ ∧
        Φ.instance.argument l = none ∧ Φ.keyOf l = k ∧ c.req k = none := by
  have ht := answering.2.2.2.2.2.2.2.1 c A L hd hc hs
  have exactKeys := Answering.query_exact answering hd hc hl hs (π := e.place) ⟨e,he,rfl⟩
  exact (exactKeys.1 k).symm.trans (lists.needed_at_site hs ht he key)

/-- For X = √d + a and Y = √d, the root (X − a) × Y returns exactly d.
Explaining that root preserves both the result and the reads of the evaluator. -/
theorem exact_reconstruction {c : Ctx} {A : Annotations} {L : Limits}
    (hδ : c.δ = rustFunctions.precision) (hc : c.Representable) (hS : Setup c A L)
    {Φ : Frame} {d a : ℚ} (size : Fits d) (off : Fits a)
    (hd : 0 ≤ d) (room : ∀ r : ℚ, (r : ℝ) = Real.sqrt d → Fits r ∧ Fits (r + a))
    {D mx my lx ly}
    (defn : c.prog.definitions[Φ.instance.definition]? = some D)
    (memberX : D.member lx = some mx) (memberY : D.member ly = some my)
    {x : Expr} (input : ExactEvaluation.Input c Φ.instance d x)
    (bodyX : mx.expr = .prim .add [.prim .sqrt [x],.number a])
    (bodyY : my.expr = .prim .sqrt [x])
    (root : c.RootPlace ⟨Φ, .prim .mul [.prim .sub [.name lx,.number a],.name ly]⟩) :
    let π : Place := ⟨Φ,.prim .mul [.prim .sub [.name lx,.number a],.name ly]⟩
    ∃ e ∈ rustFunctions.eval c A L, e.place = π ∧ e.outcome = .val (.num d) ∧
      e.reads = [⟨Φ,.prim .sub [.name lx,.number a]⟩,⟨Φ,.name ly⟩] ∧
      ∃ e' ∈ rustFunctions.explain c A L π, e'.place = π ∧
        e'.outcome = e.outcome ∧ e'.reads = e.reads := by
  intro π
  have eval := answering.2.2.2.1 c A L hδ hc hS
  have ret := ExactEvaluation.reconstruction eval.1 size off hd room defn memberX memberY
    bodyX bodyY (input.read eval.1 size lx) (input.read eval.1 size ly)
  obtain ⟨e,mem,pos⟩ := eval.2.1 π root
  have hM : Memo.ofEntries (rustFunctions.eval c A L) π = some e.outcome := by
    rw [← pos]
    exact Memo.ofEntries_of_mem eval.1.1 mem
  obtain ⟨ex,_,agree⟩ := Answering.explain_swept answering hδ hc hS (π := π) (.root root)
  obtain ⟨e',mem',pos'⟩ := ex.2.1
  exact ⟨e,mem,pos,ret _ hM,ExactEvaluation.operands eval.1 mem pos,
    e',mem',pos',agree e' mem' e mem (pos'.trans pos.symm)⟩

/-- Exact graphs for arbitrary accepted requests, including supplied paths in the size bound. -/
theorem key_graphs_with_paths (P : Program) (A : Annotations) : KeyGraphsWithPaths P A :=
  PatternGraph.keyGraphsWithPaths P A

/-- For the graphs returned on an entry of total, count the two terminal
closures, shared suffixes, distinct walks and direct key chains. -/
theorem query_graph_sizes {c : Ctx} {A : Annotations} {L : Limits} {π : Place}
    (hδ : c.δ = rustFunctions.precision) (hc : c.Representable) (hl : L.Representable)
    (hs : Setup c A L) (he : HasEntry (rustFunctions.total c A L) π) :
    let g := rustFunctions.query c A L π
    QueryTop.GraphSizes c A L π g.1 g.2 := by
  classical
  obtain rfl := hs.ann
  obtain ⟨d, ctx, hd, hr, rep, wf, init⟩ := ctx_ready Encode.newRefines Encode.encodeExists hc
  have limits : ∃ rl, LimitsRep rl L := Encode.encodeExists.2.2 L hl
  have enc : encodeLimits L = some limits.choose := by
    unfold encodeLimits
    rw [dite_eq_left limits]
  obtain ⟨memo, heap, run, hw, hex, -⟩ :=
    Lemma.Machine.total_proof stepRefines stepCursor_proof determinism ctx d.heap c L rep wf init hc hδ hs
  have mem := decodeMemo_spec hex
  rw [← rustAnswer_eq hd hr run] at mem
  obtain ⟨e, inTotal, eq⟩ := id he
  obtain ⟨x, hx, rel⟩ := forall₂_exists_left mem.1 inTotal
  have place : ∃ x ∈ memo.entries.val, PlaceRep ctx.program.exprs.nodes.val heap x.place π :=
    ⟨x, hx, eq ▸ rel.1⟩
  obtain ⟨gn, gk, out, query, -, -, sizes⟩ :=
    QueryTop.queryRefinesSized stepRefines stepCursor_proof determinism ctx d.heap heap c L
      limits.choose memo (rustAnswer eval.total c) place.choose.place π rep wf init hc hδ hs
      limits.choose_spec hl run hw mem place.choose_spec.2 he
  change QueryTop.GraphSizes c c.ann L π (rustQuery c L π).1 (rustQuery c L π).2
  unfold rustQuery
  rw [hd, enc]
  simp only
  rw [hr]
  simp only
  rw [okOpt_eq_some.mpr run]
  simp only
  rw [dite_eq_left place, okOpt_eq_some.mpr query]
  exact sizes

/-- For the closure obtained at the public query, one finite graph covers
every consultation depth. At each key within the admitted depth its
membership agrees with the graph returned by Rust. -/
theorem recursive_known {c : Ctx} {A : Annotations} {L : Limits} {π : Place}
    (hd : c.δ = rustFunctions.precision) (hc : c.Representable) (hl : L.Representable)
    (hs : Setup c A L) (hp : HasEntry (rustFunctions.total c A L) π) :
    ∃ cl g, Closure.ClosedSem (c.widening A L) cl π .reaches ∧
      (∀ k, KeyGraph.Spells g k ↔ ∃ J, Closure.KnownSpells c J cl k) ∧
      (∀ k, Key.rows k ≤ L.rows → (g.Spells k ↔ (rustFunctions.query c A L π).2.Spells k)) := by
  obtain rfl := hs.ann
  obtain ⟨_,cl,_,_,closed,_⟩ := query_graph_sizes hd hc hl hs hp
  have shape := hs.planned.haccepted.hshaped
  have legal := finiteIntake_iff.mpr ⟨_,hs.intake⟩
  refine ⟨cl,_,closed,Closure.RecursiveSites.known_spells shape legal cl,?_⟩
  have ans := (Answering.query_exact answering hd hc hl hs hp).2
  obtain ⟨e,he,rfl⟩ := hp
  have ht := answering.2.2.2.2.2.2.2.1 c c.ann L hd hc hs
  intro k depth
  exact (Closure.RecursiveSites.agrees shape legal cl depth).trans
    ((Closure.closed_known hs ht he closed k).symm.trans (ans k))

/-- The actual Rust graphs satisfy the supplied-path estimate. Representability
is needed for the Rust call. Neither the factor nor the path cost uses its ceilings. -/
theorem query_graph_weight_with_paths {c : Ctx} {A : Annotations} {L : Limits} {π : Place}
    (hδ : c.δ = rustFunctions.precision) (hc : c.Representable) (hl : L.Representable)
    (hs : Setup c A L) (he : HasEntry (rustFunctions.total c A L) π) :
    let g := rustFunctions.query c A L π
    g.1.size + g.2.size ≤ QueryTop.pathFactor c.prog A * queryWeight c A L (rustFunctions.total c A L) +
      4 * suppliedPathWeight c L :=
  (query_graph_sizes hδ hc hl hs he).weightWithPaths hs he

/-- A factor depending on the program and annotations alone at public
Rust calls. It uses both the request-path and row representability ceilings.
For the charge on the particular input see query_graph_sizes. -/
theorem query_graph_weight {c : Ctx} {A : Annotations} {L : Limits} {π : Place}
    (hδ : c.δ = rustFunctions.precision) (hc : c.Representable) (hl : L.Representable)
    (hs : Setup c A L) (he : HasEntry (rustFunctions.total c A L) π) :
    let g := rustFunctions.query c A L π
    g.1.size + g.2.size ≤ QueryTop.graphFactor c.prog A nameLimit *
      queryWeight c A L (rustFunctions.total c A L) := by
  obtain ⟨ps, len, sub⟩ := hc.2.2.2.2.2.1
  exact (query_graph_sizes hδ hc hl hs he).weight hs hl he ⟨ps, len.le, sub⟩

/-- Each execution has capacity to record one checked numeric result per
completed entry, including every prefix of the returned memo. -/
theorem numericCapacity : NumericStorage.Capacity eval.eval ∧
    NumericStorage.Capacity eval.sweep ∧ NumericStorage.Capacity eval.total :=
  NumericStorage.capacity stepRefines stepCursor_proof determinism

/-- The heaps and memos that `eval`, `sweep` and `total` of the Rust return, and the heap that
`explain` returns after `total`, fit in the bytes of a Rust `Vec` (`HeapBytes`): within `longest`,
no vector that the room of the heap counts passes `isize::MAX` bytes as it grows. So does every
vector of every state of the loops of the machine that their specs bound: of `eval` and `sweep`
(`RunStatesBytes`), of `total` (`TotalStatesBytes`), each at every call that the code makes: the
runs of the machine, the loops of `placed_from`, the scans of values and `swept_by_value`; and of
`explain` (`ExplainStatesBytes`), the explanation it builds included; and of `step` at every call on
a heap that fits (`StepStatesBytes`): the chains of earlier cells and the vectors of `unique` and
`index`; and of `intern_sizes` and `Prepared::new` for a program within the caps of the planner
(`PreparedBytes`). -/
theorem heapBytes : EvalBytes ∧ SweepBytes ∧ TotalBytes ∧ ExplainBytes ∧
    Lemma.Machine.RunStatesBytes ∧ Lemma.Machine.TotalStatesBytes ∧
    Lemma.Machine.ExplainStatesBytes ∧ Lemma.Machine.StepStatesBytes ∧
    Lemma.Machine.PreparedBytes :=
  ⟨(Lemma.Machine.bytes_of_step stepRefines stepCursor_proof determinism).1,
    (Lemma.Machine.bytes_of_step stepRefines stepCursor_proof determinism).2.1,
    (Lemma.Machine.bytes_of_step stepRefines stepCursor_proof determinism).2.2,
    Lemma.Machine.explain_bytes stepRefines stepCursor_proof determinism,
    Lemma.Machine.runStatesBytes determinism, Lemma.Machine.totalStatesBytes determinism,
    Lemma.Machine.explainStatesBytes stepRefines stepCursor_proof determinism,
    Lemma.Machine.stepStatesBytes, Lemma.Machine.preparedBytes⟩

/-- The returned heap and closures, generated close bodies in Pending and
Reaches with their ordered global calls, retries, discarded member rows,
retained memo and private indexes, child batches and their partial appends,
forced pairs, record copies, span tests, the canonicalization calls and
the storage contract for ordinary and wildcard key walks including merges,
the Needed, Reach and Known builder histories,
the site, row and unit buffers of every consultation in both passes (including
wide dimensions, both outcomes of the span test, the HNF loop histories
and temporary magnitude allocations), pruning
scratch, the retained Reach graph and its spelling flags, and both
returned graphs. QueryBuffers gives per-vector byte bounds under the VecFits
growth model. GraphSizes gives the logical output bound. -/
theorem queryBytes : QueryTop.QueryWithBytes :=
  QueryTop.queryWithBytes stepRefines stepCursor_proof determinism

/-- The returned heap, world and key set of the accepting machine. -/
theorem mustBytes : QueryTop.MustWithBytes :=
  QueryTop.mustWithBytes stepRefines stepCursor_proof determinism

/-- The total memo and the buffers of the entry loops in both worlds,
including keyed scans, charged searches and the steps at their live nodes. -/
theorem queryStateBytes : Lemma.Machine.EntryBytes ∧ Lemma.Machine.DepthBuffers ∧
    Lemma.Machine.RehashBytes :=
  ⟨Lemma.Machine.entryBytes_of_step stepRefines stepCursor_proof determinism,
    Lemma.Machine.depthBuffers, Lemma.Machine.rehashBytes⟩

end Lemma.Proofs
