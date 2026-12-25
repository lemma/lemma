module
public import Proofs.Veto.QueryScheduleGraph
public import Proofs.Bounds.StorageLimit
public import Proofs.Bounds.ConditionStorage
public import Proofs.Query.HostSpaceExplain
public import Proofs.Query.HostSpaceHistory
public import Proofs.Query.ConditionCollect
public import Proofs.Query.ConditionSolved
public import Proofs.Query.ConditionCandidates
public import Proofs.Admission.Bridge
public import Proofs.Apply.Rule
public import Proofs.Apply.UnitRule
public import Proofs.Determinism
public import Proofs.Encode.Exists
public import Proofs.Encode.IntakeTop
public import Proofs.Encode.New
public import Proofs.F1.StepPrim
public import Proofs.Math.LinkApproximate
public import Proofs.Math.RationalAccess
public import Proofs.Plan.Decisions
public import Proofs.Steps.CursorFinal
public import Proofs.Steps.GivenFinal
public import Proofs.Steps.ListsAProofs
public import Proofs.Steps.ListsBStep
public import Proofs.Steps.ListsAPure
public import Proofs.Steps.ListsCQuantRule
public import Proofs.Steps.PureProofs
public import Proofs.Steps.StepChoose
public import Proofs.Steps.StepJunction
public import Proofs.Steps.StepKeyedFinal
public import Proofs.Steps.StepLookup
public import Proofs.Steps.StepStrict
public import Proofs.Steps.StepViolate
public import Proofs.StepRefinesAll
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
public import Proofs.Math.UnitAmounts
public import Proofs.Units2
public import Proofs.TotalExists
public import Proofs.PlacedLaw
public import Proofs.StabilityTotal
public import Proofs.QueryTheorems
public import Proofs.StrictCoverage
public import Proofs.QueryEmptyCex
public import Proofs.QueryIrrelevance
public import Proofs.ExecutionWord
public import Proofs.StructuralAnswers
public import Proofs.ListFallback
public import Proofs.InputMember
public import Proofs.ExecutionStacks
public import Proofs.ExecutionRestart
public import Specification.Link.Answering
public import Proofs.Machine.Explain
public import Proofs.StructuralSetup
public import Proofs.FiniteEvaluation
public import Proofs.FiniteAnswers
public import Proofs.Machine.Work
public import Proofs.Machine.EvaluationSpace
public import Proofs.Bounds.ProgramSpace
public import Proofs.Bounds.CheckedGrants
public import Proofs.Bounds.WideStorageRun
public import Proofs.Bounds.WideStorageGraph
public import Proofs.Veto.ScalarPublicQuery
public import Proofs.Veto.PublicRegressions
public import Proofs.Veto.PublicProbes
public import Proofs.Veto.ProviderChain
public import Proofs.QueryEmpty
public import Proofs.QueryOptionalRows
public import Proofs.QueryUnavoidable
public import Proofs.ExecutionSchedule
public import Proofs.Query.Contracts
public import Proofs.Query.RequiredWork
public import Proofs.Query.PendingResult
public import Proofs.Query.StableWideQueryCost
public import Proofs.Query.PendingComplete
public import Proofs.Query.RequiredAfterTotal
public import Proofs.Query.GraphChainHost
public import Proofs.Query.GraphPruneHost
public import Proofs.Query.OpenGraphHost
public import Proofs.Query.GraphFollowHost
public import Proofs.Query.KnownEntriesHost
public import Proofs.Query.RowKeysHost
public import Proofs.Query.ChosenKeysHost
public import Proofs.Query.SuppliedRowsHost
public import Proofs.Query.ConsultHost
public import Proofs.Query.GivensHost
public import Proofs.Query.SiteEntryHost
public import Proofs.Query.KnownGraphHost
public import Proofs.Query.PublicQueryHost
public import Proofs.Query.DependencySpace
public import Proofs.Query.QueryWork
public import Proofs.ListsRefines
public import Proofs.Plan.Room64
public import Proofs.Plan.Room
public import Proofs.ConcreteDemand
public import Proofs.Veto.PublicDemand
public import Proofs.Veto.ScalarNested
public import Proofs.Veto.ScalarBoundaryCalls
public import Proofs.Veto.ScalarRestrictionGuarantees
public import Proofs.Query.PublicLaws
public import Proofs.VetoTrace
public import Proofs.VetoWitnesses
public import Proofs.Query.IndependentChoice
public import Proofs.Query.ViableInspection
public import Proofs.Query.InspectionRequired
public import Proofs.Query.DecisionMerge
public import Proofs.Query.DecisionUnion
public import Proofs.Query.DecisionInputs
public import Proofs.Query.LookupPositions
public import Proofs.Query.GatherReads
public import Proofs.Query.LookupBudget
public import Proofs.Query.FoldOperandWrites
public import Proofs.Query.ProjectChecked
public import Proofs.Query.DistinctWrites
public import Proofs.Query.ChoiceWrites
public import Proofs.Query.SearchResumeWrites
public import Proofs.Query.SearchStart
public import Proofs.Query.SearchDone
public import Proofs.Query.SearchWitness
public import Proofs.Query.SearchCheckedStep
public import Proofs.Query.SearchChecked
public import Proofs.Query.WitnessWrites
public import Proofs.Query.DecisionJoin
public import Proofs.Query.SearchGatherWrites
public import Proofs.Query.JunctionChecked
public import Proofs.Query.AndOrChecked
public import Proofs.Query.RowFrameWrites
public import Proofs.Query.QuantifierChecked
public import Proofs.Query.FindChecked
public import Proofs.Query.BodyOrder
public import Proofs.Query.BodyReads
public import Proofs.Query.BodyBudget
public import Proofs.Query.BodyAllowance
public import Proofs.Query.DispatchChecked
public import Proofs.Query.PlaceWrites
public import Proofs.Query.WorldRecordReads
public import Proofs.Query.RetryChecked
public import Proofs.Query.RuleStepChecked
public import Proofs.Query.RuleInputs
public import Proofs.Query.CollectionWrites
public import Proofs.Query.FollowChecked
public import Proofs.Query.WalkMatches
public import Proofs.Query.WalkRowLoop
public import Proofs.Query.WalkAppChecked
public import Proofs.Query.WalkSegment
public import Proofs.Query.WalkLoopChecked
public import Proofs.Query.WalkChecked
public import Proofs.Query.UnitSizeChecked
public import Proofs.Query.UnitChecked
public import Proofs.Query.UnitLoopChecked
public import Proofs.Query.WayPlaceWrites
public import Proofs.Query.FamilyChecked
public import Proofs.Query.PushLoop
public import Proofs.Query.OpenChecked
public import Proofs.Query.AdvanceChecked
public import Proofs.Query.WorldStart
public import Proofs.Query.ReturnChecked
public import Proofs.Query.EnsureChecked
public import Proofs.Query.NamedByChecked
public import Proofs.Query.UnsettledChecked
public import Proofs.Query.ElementsChecked
public import Proofs.Query.GivenRowsChecked
public import Proofs.Query.FallbackChecked
public import Proofs.Query.SupplyRulesChecked
public import Proofs.Query.GivenRulesChecked
public import Proofs.Query.ElementRulesChecked
public import Proofs.Query.PickRulesChecked
public import Proofs.Query.BodyRulesChecked
public import Proofs.Query.KeyRulesChecked
public import Proofs.Query.PassElementsChecked
public import Proofs.Query.MemberElementsChecked
public import Proofs.Query.PickedElementsChecked
public import Proofs.Query.EndVisitChecked
public import Proofs.Query.FindVisitChecked
public import Proofs.Query.LateTraversalChecked
public import Proofs.Query.AllElementsChecked
public import Proofs.Query.FinishRulesChecked
public import Proofs.Query.RecordAfterStep
public import Proofs.Query.ComputeBudgetChecked
public import Proofs.Query.VisitBudget
public import Proofs.Query.GlobalIndexChecked
public import Proofs.Query.GlobalCopiesChecked
public import Proofs.Query.GlobalCacheChecked
public import Proofs.Query.GlobalCallChecked
public import Proofs.Query.ClosureQueue
public import Proofs.Query.ClosureRecord
public import Proofs.Query.ClosureSupply
public import Proofs.Query.GlobalStartChecked
public import Proofs.Query.GlobalPlacesChecked
public import Proofs.Query.UnitDimensions
public import Proofs.Query.UnitColumns
public import Proofs.Query.UnitVectorsChecked
public import Proofs.Query.SpanUnits
public import Proofs.Query.GlobalOwnChecked
public import Proofs.Query.GlobalEdgesChecked
public import Proofs.Query.StableReceivers
public import Proofs.Query.StableDemand
public import Proofs.Query.StableRowStop
public import Proofs.Query.StablePeak
public import Proofs.RecursiveRowBindings
public import Proofs.RecursiveRowDescent
public import Proofs.Query.SelectedDemand
public import Proofs.Query.StableWideIrrelevance
public import Proofs.Query.StableRuns
public import Proofs.Query.StableBounds
public import Proofs.Query.KeyBudget
public import Proofs.Query.ForcedWrites
public import Proofs.Query.EndBudget
public import Proofs.Query.GuardedRegressions
public import Proofs.Query.InspectionExact
public import Proofs.ListRestorationKeys
public import Proofs.ListRestorationTotals
public import Proofs.Query.DecisionMeet
public import Proofs.Query.LookupWrites
public import Proofs.Query.PatternRounds
public import Proofs.Query.PathRounds
public import Proofs.Query.PatternSelect
public import Proofs.Query.ConditionDecision
public import Proofs.Query.PatternCount
public import Proofs.Query.DecisionSchedule
public import Proofs.Steps.PureCollections

/-! The theorems of the core. The final theorem, theorem 0, is `answering`: the functions of the
Rust meet `Answering`, by the refinements of every function. No size is a limit: a run stops only
when the work of its call asks more indices than the machine has.

`Proofs/Axioms.lean` reports the axioms of the public theorems.

| # | Theorem | Lean |
|---|---|---|
| 0 | Answering: `plan`, the list check, `intake`, `eval`, `sweep`, `total`, `explain`, `query` and `required` meet their contracts | `answering`, from `listsRefines`, `queryRefines`, `answersExist` and the refinements of the other functions |
| 0 | What functions that meet `Answering` give | `Answering.eval_law`, `Answering.sweep_law`, `Answering.total_law`, `Answering.evaluation_entries`, `Answering.sweep_entries`, `Answering.total_entries`, `Answering.explain_placed`, `Answering.explain_swept`, `Answering.query_exact`, `Answering.required_exact`, `Answering.mandatory_inputs`, `Answering.optional_row`, `Answering.list_dependencies`, `Answering.open_at_key` |
| 0 | The calls that the runtime makes after admission (`Proofs/Runtime.lean`) | `checkedRoots`, `admitted_setup`, `admitted_runtime`, `admitted_total`, `admitted_completion`; without a premise on a size `Lemma.Unbounded.total_ends`, `Lemma.Unbounded.tryTotal_ends`, `Lemma.Unbounded.admitted_runtime`, `Lemma.Unbounded.admitted_explain`, `Lemma.Unbounded.try_query_ends`, `Lemma.Unbounded.try_required_ends`, `Lemma.Unbounded.try_query_refused_call`, `Lemma.Unbounded.try_required_refused_call` (`Proofs/Unbounded`) |
| 0 | Structural validation returns for every program and every annotations: it accepts exactly the valid artifacts, or stops for the machine (`Proofs/Admission/Verdict.lean`) | `Admission.validation_returns`, `Admission.validation_accepts`, `Admission.validation_refused`; on 64 bits without a premise on a count `Admission.validation_returns_wide` |
| 0 | A checked call gives its result or stops at a call that the host answers with `false` (`Proofs/Asked/Answer.lean`) | `StrictVectors.answer_or_refused`, `StrictVectors.answers_or_refused`, `AnswersOrRefused.completes`, `StrictVectors.total_refused_call` |
| 1 | Type soundness, of the entries of an answer and of every well-typed frame | `typeSoundness`, `frameSoundness` |
| 2 | The answer exists, for the roots, the swept places and every place of the request | `answerExists_final`, `totalExists_final`, `finite_answers`, `finite_evaluation` |
| 3 | Determinism | `determinism`, `explainAgrees`, `explainOutcomes` |
| 4 | Provenance | `provenance`, `sourcesTidy`, `raisedOnce` |
| 5 | Explanation faithfulness | `explains` |
| 6 | Units | `amountsOfOneMeasure`, `stepsOfOneMeasure`, `dimensionsAdd`, `unitProducts`, `suppliedProducts`, `amountOverUnit`, `unitSizes`, `tablesLinked`, `derivedTablesLinked`, `amountsOfTheirMeasure`, `rangesOfOneMeasure`, `membersOfOneMeasure`, `sumsOfOneMeasure`, `sortsOfOneMeasure`, `keyedOfOneMeasure`, `lookupsOfOneMeasure`, `suppliedAmounts`, `suppliedSizes` |
| 7 | Stability | `stability`, `stabilityTotal`, `stabilityTotalExact`, `framesSited` |
| | Range order | `rangeOrder` |
| 8 | Exact arithmetic is exact; an approximate function gives the result of `approximate` | `primitiveSound`, `primitiveSoundAll`, `exactArithmetic`, `approximateIsDefined`, `primitiveFlat`, `primitiveRequirements`, `primitiveRanges`, `orderingIsTotalPreorder`, `arithmeticDefined`, `roundingDefined`, `comparisonsDefined`, `simpleOperatorsDefined`, `approximateDefined`, `roundedIsNearest`, `precisionFailsOnlyNearHalves` |
| 9 | List keys | `listKeys`, `listKeys_eval` |
| 10 | A final violation is final | `finalIsFinal` |
| 11 | The empty request | `Answering.empty_request`, `Answering.empty_query`, `Answering.empty_unchanged`, `EmptyQuery.widens_iff`, `EmptyQuery.bounds`, `EmptyQuery.missed_iff`, `EmptyQuery.reads`, `EmptyQuery.all_requests`, `EmptyQuery.static_union` |
| 11 | Querying a partial request | `covering`, `shrinking`, `irrelevance`, `done`, `unavoidable` |
-/

@[expose] public section

open Lemma.Link Lemma.Ir

namespace Lemma.Link

theorem planRefines : PlanRefines := planRefines_of roomRefines

theorem Encode.newRefines : NewRefines := Encode.newRefines_of roomRefines

end Lemma.Link

namespace Lemma.Proofs

/-! ## Theorem 0 -/

/-- The work of the calls of the Rust: of `intake`, the larger of planning and request work; of a call that makes an
answer, `machineWork`; of `query` and `required`, the work of the answer of `total`, in whose heap they run,
with `queryCost` and `requiredCost`, which count what the two add in the places, the instances and the runs of
the worlds that they follow. -/
noncomputable def rustWorks : Works :=
  ⟨planWork, fun c => max c.requestWork (planWork c.prog c.ann), Lemma.Machine.machineWork,
    fun c _ π => Lemma.Link.QueryContract.totalWork c + Lemma.Size.queryCost c π,
    fun c _ π => Lemma.Link.QueryContract.totalWork c + Lemma.Size.requiredCost c π⟩

/-- On 64 bits the room check for preparation cannot exclude any request
or answer that fits the index budget for its own work. -/
theorem preparation_room64 {c : Ctx} (hc : c.Representable) (es : List Entry) :
    (64 * rustWorks.request c < 2 ^ 64 ↔ 64 * c.requestWork < 2 ^ 64) ∧
    (64 * rustWorks.answer c es < 2 ^ 64 ↔ 64 * Lemma.Machine.answerWork c es < 2 ^ 64) := by
  have room := planWork_room64 hc.1 hc.2.1
  simp only [rustWorks, Lemma.Machine.machineWork]
  constructor <;> omega

/-- When the list check returns, it is true exactly when no list is missing. -/
theorem listsRefines : ListsRefines := listsRefines_of roomRefines

/-- `query` of the Rust returns the graphs of `Open` and `Known`, or stops for the indices: from
the contracts of the functions it calls (`Proofs/Query/Contracts.lean`). -/
theorem queryCorrect : QueryCorrect := Lemma.Link.QueryContract.queryCorrect_holds

/-- The Rust `required` returns the keys of `Required` in ascending order (`Key.Before`), or stops for the indices: from the contracts of
the functions it calls (`Proofs/Query/Contracts.lean`). -/
theorem requiredCorrect : RequiredCorrect := Lemma.Link.QueryContract.requiredCorrect_holds

/-- `query` of the Rust does not stop when the machine has the indices of `queryCost`. -/
theorem queryWork : QueryWork fun c _ π => Lemma.Size.queryCost c π := Lemma.Size.queryWork_holds

/-- `required` of the Rust does not stop when the machine has the indices of `requiredCost`. -/
theorem requiredWork : RequiredWork fun c _ π => Lemma.Size.requiredCost c π := Lemma.Size.requiredWork_holds

/-- `query` and `required` of the Rust return what `Open`, `Known` and `Required` say, or stop for
their work. -/
theorem queryRefines : QueryRefines rustWorks ∧ RequiredRefines rustWorks :=
  ⟨Lemma.Link.QueryContract.queryRefines_of (fun _ _ => le_rfl) queryCorrect queryWork,
    Lemma.Link.QueryContract.requiredRefines_of (fun _ _ => le_rfl) requiredCorrect requiredWork⟩

/-- Every request of a plan has an answer of each law. -/
theorem answersExist : AnswersExist := fun _ _ _ hs =>
  ⟨hs.structural.evaluate, hs.structural.sweep, hs.structural.total⟩

/-- The machine of the Rust meets the laws of `eval`, `sweep`, `total` and `explain`, for the work
`machineWork`. -/
theorem machineOfStep : MachineOfStep rustWorks :=
  Lemma.Machine.machine_of_step (fun _ _ => rfl)

/-- Theorem 0: the functions of the Rust meet `Answering`. -/
theorem answering : Answering (rustFunctions rustWorks) rustWorks := by
  have h := machineOfStep stepRefines stepCursor_proof Encode.newRefines determinism
  exact answering_of_refines Encode.newRefines planRefines listsRefines
    Encode.intakeRefines h.1 h.2.1 h.2.2.1 h.2.2.2 queryRefines.1 queryRefines.2 Encode.encodeExists
    (fun _ _ => rfl) (fun _ => rfl) (by
      intro c es
      change max c.requestWork (planWork c.prog c.ann) ≤ Lemma.Machine.machineWork c es
      exact max_le (Lemma.Machine.requestWork_le c es) (Nat.le_max_left _ _)) faithful_δRust
    determinism answersExist

/-- All programs and annotations of the data format have room for planning
and the list check on a 64-bit target. -/
theorem plan_returns64 (bits : System.Platform.numBits = 64)
    {P : Program} {A : Annotations} (hp : P.Representable) (ha : Annotations.Representable P A) :
    (∃ result, (rustFunctions rustWorks).plan P A = .returned result) ∧
    (Accepted P A → ∃ found, (rustFunctions rustWorks).lists P A = .returned found) :=
  answering.plan_returns64 (by
    change Aeneas.Std.Usize.numBits = 64
    simp [Aeneas.Std.Usize.numBits, bits]) rfl hp ha

/-! ## What functions that meet `Answering` give -/

/-- A run that meets a contract meets the contract of a weaker law. -/
theorem meets_mono {α : Type} {run : Execution.Run α} {m : Execution.Machine}
    {events : List Execution.Event} {P Q : α → Prop} (h : run.Meets m events P)
    (hq : ∀ a, P a → Q a) : run.Meets m events Q :=
  ⟨h.safe, fun a ha => hq a (h.sound a ha), h.stopped, h.completes⟩

/-- The request that supplies nothing is representable when the program and its annotations
are. -/
theorem representable_empty {c : Ctx} (hp : c.prog.Representable)
    (ha : Annotations.Representable c.prog c.ann) : c.empty.Representable := by
  exact ⟨hp, ha, ⟨[], by simp [Ctx.empty]⟩, by simp [Ctx.empty]⟩

section Functions

variable {F : Functions} {W : Works} {c : Ctx} {A : Annotations} {π : Place}

/-- What `eval` returns is an answer of its law. -/
theorem Answering.eval_law (h : Answering F W) (hδ : c.δ = F.precision) (hc : c.Representable)
    (hS : Setup c A) {es : List Entry} (he : F.eval c A = .returned es) : EvalLaw c es := by
  obtain ⟨_, _, hm⟩ := (h.2.2.2.2.1 c A hδ hc hS).1
  exact hm.sound es he

/-- What `sweep` returns is an answer of its law. -/
theorem Answering.sweep_law (h : Answering F W) (hδ : c.δ = F.precision) (hc : c.Representable)
    (hS : Setup c A) {ss : List Entry} (hs : F.sweep c A = .returned ss) : SweepLaw c ss := by
  obtain ⟨_, _, hm⟩ := (h.2.2.2.2.1 c A hδ hc hS).2.1
  exact hm.sound ss hs

/-- What `total` returns is an answer of its law. -/
theorem Answering.total_law (h : Answering F W) (hδ : c.δ = F.precision) (hc : c.Representable)
    (hS : Setup c A) {ts : List Entry} (ht : F.total c A = .returned ts) : TotalLaw c ts := by
  obtain ⟨_, _, hm⟩ := (h.2.2.2.2.1 c A hδ hc hS).2.2.1
  exact hm.sound ts ht

/-- `eval` returns precisely the entries of any answer of its law, with their reads. -/
theorem Answering.evaluation_entries (h : Answering F W) (hδ : c.δ = F.precision)
    (hc : c.Representable) (hS : Setup c A) {rs es : List Entry}
    (hr : F.eval c A = .returned rs) (hl : EvalLaw c es) : ∀ e, e ∈ rs ↔ e ∈ es :=
  (Answering.eval_law h hδ hc hS hr).unique hl

/-- `sweep` returns precisely the entries of any answer of its law, with their reads. -/
theorem Answering.sweep_entries (h : Answering F W) (hδ : c.δ = F.precision)
    (hc : c.Representable) (hS : Setup c A) {rs es : List Entry}
    (hr : F.sweep c A = .returned rs) (hl : SweepLaw c es) : ∀ e, e ∈ rs ↔ e ∈ es :=
  (Answering.sweep_law h hδ hc hS hr).unique hl

/-- `total` returns precisely the entries of any answer of its law, with their reads. -/
theorem Answering.total_entries (h : Answering F W) (hδ : c.δ = F.precision)
    (hc : c.Representable) (hS : Setup c A) {rs es : List Entry}
    (hr : F.total c A = .returned rs) (hl : TotalLaw c es) : ∀ e, e ∈ rs ↔ e ∈ es :=
  (Answering.total_law h hδ hc hS hr).unique hl

/-- The explanation of every place of the request, also of one that evaluation does not reach: it
meets its contract for the work of the answer of `total`, and its entries are in the order in
which that answer holds them. -/
theorem Answering.explain_placed (h : Answering F W) (hδ : c.δ = F.precision)
    (hc : c.Representable) (hS : Setup c A) {ts : List Entry}
    (ht : F.total c A = .returned ts) (hπ : Placed c (Memo.ofEntries ts) π) :
    (F.explain c A π).Meets F.machine (Execution.demand (W.answer c ts))
      (fun xs => ExplainLaw c π xs ∧ Entries.Agree xs ts ∧ xs.Sublist ts) :=
  (h.2.2.2.2.2 c A ts π hδ hc hS ht ((Answering.total_law h hδ hc hS ht).2.1 π hπ)).1

/-- The explanation of every swept place: it meets its contract for the work of the answer of
`total`, holds its entries in the order in which that answer holds them, and gives each of its
places the outcome and the reads that `total`, `sweep` and `eval` give it. -/
theorem Answering.explain_swept (h : Answering F W) (hδ : c.δ = F.precision)
    (hc : c.Representable) (hS : Setup c A) {ss ts : List Entry}
    (hs : F.sweep c A = .returned ss) (ht : F.total c A = .returned ts)
    (hπ : Swept c (Memo.ofEntries ss) π) :
    (F.explain c A π).Meets F.machine (Execution.demand (W.answer c ts))
      (fun xs => ExplainLaw c π xs ∧ Entries.Agree xs ts ∧ xs.Sublist ts ∧ Entries.Agree xs ss ∧
        ∀ es, F.eval c A = .returned es → Entries.Agree xs es) := by
  have ls := Answering.sweep_law h hδ hc hS hs
  have lt := Answering.total_law h hδ hc hS ht
  have st := ls.in_total lt
  obtain ⟨e, he, rfl⟩ := ls.2.1 π hπ
  have ex := (h.2.2.2.2.2 c A ts e.place hδ hc hS ht ⟨e, st he, rfl⟩).1
  refine meets_mono ex fun xs hxa => ⟨hxa.1, hxa.2.1, hxa.2.2,
    fun x hx s hs => hxa.2.1 x hx s (st hs),
    fun es hes x hx r hr =>
      hxa.2.1 x hx r (st ((Answering.eval_law h hδ hc hS hes).in_sweep ls hr))⟩

/-- `query`, for a place that has an entry in the answer of `total`, meets its contract: two key
graphs that spell exactly `Open` and `Known`. Against the semantic set the bounds are
`SemanticOpen ⊆ Open ⊆ SourceDemand` (`Answering.dependency_bounds`). -/
theorem Answering.query_exact (h : Answering F W) (hδ : c.δ = F.precision)
    (hc : c.Representable) (hS : Setup c A) {ts : List Entry}
    (ht : F.total c A = .returned ts) (hπ : HasEntry ts π) :
    (F.query c A π).Meets F.machine (Execution.demand (W.query c A π)) (fun g =>
      (∀ k, Open c A π k ↔ g.1.Spells k) ∧ (∀ k, Known c A π k ↔ g.2.Spells k)) :=
  (h.2.2.2.2.2 c A ts π hδ hc hS ht hπ).2.1

/-- A returned set spells exactly `Required` at the requested place.
Every reported key is necessary. Completeness against semantic necessity
requires a separate proof for the expression fragment. -/
theorem Answering.required_exact (h : Answering F W) (hδ : c.δ = F.precision)
    (hc : c.Representable) (hS : Setup c A) {ts : List Entry}
    (ht : F.total c A = .returned ts) (hπ : HasEntry ts π) :
    (F.required c A π).Meets F.machine (Execution.demand (W.required c A π)) (fun mk =>
      match mk with
      | .all => ∀ k, Required c A π k
      | .keys ks => ks.Pairwise Key.Before ∧ ∀ k, Required c A π k ↔ k ∈ ks) :=
  (h.2.2.2.2.2 c A ts π hδ hc hS ht hπ).2.2

/-- The empty request needs no premise on the request that is discarded: it is representable and a
request of the plan, `intake` takes it (when preparation fits, by `intake_empty`), and what `total` returns for it has an entry for every root
member and exactly for the places of the request. -/
theorem Answering.empty_request (h : Answering F W) (hδ : c.δ = F.precision)
    (hp : c.prog.Representable) (ha : Annotations.Representable c.prog c.ann)
    (plan : Planned c.prog c.ann) :
    c.empty.Representable ∧ Setup c.empty c.ann ∧
    (F.intake c.empty).Meets F.machine (Execution.demand (W.request c.empty)) (fun b => b = true) ∧
    ∀ es, F.total c.empty c.ann = .returned es → TotalLaw c.empty es ∧
      (∀ π, c.RootPlace π → HasEntry es π) ∧
      (∀ π, HasEntry es π ↔ Placed c.empty (Memo.ofEntries es) π) := by
  have hc := representable_empty hp ha
  have hs : Setup c.empty c.ann := EmptyQuery.setup plan rfl
  refine ⟨hc, hs, meets_mono (h.2.2.2.1 c.empty hc plan) fun b hb => hb.mpr hs.intake, ?_⟩
  intro es hes
  have lt := Answering.total_law (c := c.empty) h hδ hc hs hes
  refine ⟨lt, fun π hr => lt.2.1 π (.root hr), fun π => ⟨?_, lt.2.1 π⟩⟩
  rintro ⟨e, he, rfl⟩
  exact lt.2.2 e he

/-- `intake` takes the empty request as soon as the program has room for preparation. -/
theorem intake_empty (h : Answering (rustFunctions rustWorks) rustWorks) (hδ : c.δ = δRust)
    (hp : c.prog.Representable) (ha : Annotations.Representable c.prog c.ann)
    (plan : Planned c.prog c.ann) (room : 64 * planWork c.prog c.ann < wordLimit) :
    (rustFunctions rustWorks).intake c.empty = .returned true := by
  have hm := (Answering.empty_request h hδ hp ha plan).2.2.1
  have fits : 64 * rustWorks.request c.empty < 2 ^ rustMachine.bits := by
    change 64 * max c.empty.requestWork (planWork c.prog c.ann) < 2 ^ Aeneas.Std.Usize.numBits
    rw [requestWork_empty, ← wordLimit_bits]
    have large : 64 < wordLimit := by
      unfold wordLimit
      rcases System.Platform.numBits_eq with hb | hb <;> rw [hb] <;> norm_num
    omega
  obtain ⟨b, hb⟩ := hm.completes (by simp [Execution.InputFits, Execution.demand])
    ⟨⟨fun n hn => by
      obtain rfl : n = _ := by simpa [Execution.demand] using hn
      exact fits, by simp [Execution.demand]⟩, fun prior n rest he => by
      rcases prior with _ | ⟨a, _ | ⟨b, l⟩⟩ <;> simp [Execution.demand] at he⟩
  rw [hb, hm.sound b hb]

/-- On 64 bits preparation always fits, including for an empty request. -/
theorem intake_empty64 (bits : System.Platform.numBits = 64) (hδ : c.δ = δRust)
    (hp : c.prog.Representable) (ha : Annotations.Representable c.prog c.ann)
    (plan : Planned c.prog c.ann) :
    (rustFunctions rustWorks).intake c.empty = .returned true :=
  intake_empty answering hδ hp ha plan (by
    unfold wordLimit
    rw [bits]
    exact planWork_room64 hp ha)

/-- The two pairs of graphs at the same place. Under widening the open graph of the empty
request covers later relevant inputs. Explanation inputs cover every missing source. A newly known key is supplied
and reached. -/
theorem Answering.empty_query (h : Answering F W) (hδ : c.δ = F.precision)
    (hc : c.Representable) (hs : Setup c A) (hw : Widens c.empty c)
    {t₀ ts : List Entry} {g q : KeyGraph × KeyGraph}
    (h₀ : F.total c.empty A = .returned t₀) (ht : F.total c A = .returned ts)
    (e₀ : HasEntry t₀ π) (eπ : HasEntry ts π)
    (hg : F.query c.empty A π = .returned g) (hq : F.query c A π = .returned q) :
    (∀ k, q.1.Spells k → g.1.Spells k) ∧
    (∀ k, q.2.Spells k ↔ Reach c A π k ∧ (g.2.Spells k ∨ c.req k ≠ none)) ∧
    (∀ k, q.1.Spells k ∨ q.2.Spells k → Reach c.empty A π k) ∧
    (∀ k, SemanticOpen c A π k → g.1.Spells k) ∧
    (∀ e ∈ ts, e.place = π → ∀ s ∈ e.outcome.sources, s.requirement = .present →
      ∃ k, s.keyOf = some k ∧ SourceDemand c.empty A π k) := by
  have hs0 := EmptyQuery.setup hs.planned hs.ann
  have hc0 := representable_empty hc.1 hc.2.1
  have hg := (Answering.query_exact (c := c.empty) h hδ hc0 hs0 h₀ e₀).sound g hg
  have hq := (Answering.query_exact h hδ hc hs ht eπ).sound q hq
  have hb := EmptyQuery.bounds hs hw π
  refine ⟨fun k hk => (hg.1 k).mp (GuardedDemand.shrinks hs0 hs hw.1 ((hq.1 k).mpr hk)), ?_, ?_,
    fun k hk => (hg.1 k).mp (GuardedDemand.cover hs0 (hk.shrinks hw.1)), ?_⟩
  · intro k
    rw [← hq.2 k, ← hg.2 k]
    exact (hb k).2.2.1
  · rintro k (hn | hk)
    · have hN := ((hq.1 k).mpr hn).source
      obtain ⟨-, -, -, -, -, -, hrs⟩ := id hN
      exact (hb k).2.1 hrs (EmptyQuery.demand_reach hN)
    · have hK := (hq.2 k).mpr hk
      exact (hb k).2.1 (EmptyQuery.hasValue_rowsSited hs hK.2) hK.1
  · intro e he heq s hmem hr
    have lt := Answering.total_law h hδ hc hs ht
    obtain ⟨k, hk, hn⟩ := source_coverage _ _ _ _ hs0 hs lt hw.1 e he s hmem hr
    rw [heq] at hn
    exact ⟨k, hk, hn⟩

/-- Without any widening, the two graphs of the empty request certify the same value or absence of a value when
the request supplies none of their keys. -/
theorem Answering.empty_unchanged (h : Answering F W) (hδ : c.δ = F.precision)
    (hc : c.Representable) (hs : Setup c A) {t₀ ts : List Entry} {e₀ e : Entry}
    {g : KeyGraph × KeyGraph}
    (h₀ : F.total c.empty A = .returned t₀) (ht : F.total c A = .returned ts)
    (he₀ : e₀ ∈ t₀) (he : e ∈ ts) (hp : e₀.place = e.place)
    (hg : F.query c.empty A e₀.place = .returned g)
    (agree : ∀ k, g.1.Spells k ∨ g.2.Spells k → c.req k = none) :
    e.outcome.value? = e₀.outcome.value? := by
  have hs0 := EmptyQuery.setup hs.planned hs.ann
  have hc0 := representable_empty hc.1 hc.2.1
  have hg := (Answering.query_exact (c := c.empty) h hδ hc0 hs0 h₀ ⟨e₀, he₀, rfl⟩).sound g hg
  exact GuardedDemand.irrelevance (guards := Set.univ) hs0 hs (Answering.total_law (c := c.empty) h hδ hc0 hs0 h₀)
    (Answering.total_law h hδ hc hs ht) rfl rfl rfl he₀ he hp
    fun k hk => agree k (hk.imp (hg.1 k).mp (hg.2 k).mp)

/-- A request that gives a place a value and omits a row excludes every key below that row from
what `required` returns. In particular `required` does not return every key. -/
theorem Answering.optional_row (h : Answering F W) {w : Ctx} {e : Entry} {v : Value}
    (hd : c.δ = F.precision) (hc : c.Representable) (hs : Setup c A) (hw : Setup w A)
    (hr : w.Representable) (hp : w.prog = c.prog) (hdw : w.δ = c.δ)
    {tw ts : List Entry} (htw : F.total w A = .returned tw) (ht : F.total c A = .returned ts)
    (he : e ∈ tw) (hv : e.outcome = .val v) (hπ : HasEntry ts e.place)
    (q : Key) (l j : Nat)
    (absent : ∀ n, w.req (q ++ [.label l]) = some (.rows n) → j > n)
    {mk : RequiredKeys} (hm : F.required c A e.place = .returned mk) :
    ∃ ks, mk = .keys ks ∧ ∀ rest : Key, q ++ [.label l, .position j] ++ rest ∉ ks := by
  have hk := (Answering.required_exact h hd hc hs ht hπ).sound mk hm
  have htw' := Answering.total_law h (hdw.trans hd) hr hw htw
  have notRequired (rest : Key) :
      ¬ Required c A e.place (q ++ [.label l, .position j] ++ rest) := by
    intro mandatory
    have supplied := mandatory.required hs w
      ⟨hw,hp,hdw,hw.ann.trans hs.ann.symm,tw,htw',e,he,rfl,v,hv⟩
    obtain ⟨n,hn,_,hj⟩ := hw.intake.made _ supplied q l j rest rfl
    exact Nat.not_lt_of_ge hj (absent n hn)
  cases mk with
  | all => exact absurd (hk (q ++ [.label l, .position j] ++ [])) (notRequired [])
  | keys ks => exact ⟨ks, rfl, fun rest hmem => notRequired rest ((hk.2 _).mpr hmem)⟩

/-- Every key that `required` returns is supplied in every request that gives the place a value. Finitely
many such requests tell which keys those are, whatever `required` returns. -/
theorem Answering.mandatory_inputs (h : Answering F W) (hd : c.δ = F.precision)
    (hc : c.Representable) (hs : Setup c A) {ts : List Entry}
    (ht : F.total c A = .returned ts) (hπ : HasEntry ts π)
    {mk : RequiredKeys} (hm : F.required c A π = .returned mk) :
    ∃ ws : Finset Ctx, (∀ w ∈ ws, SuccessfulInput c A π w) ∧
      (∀ k, RequiredInput (SuccessfulInput c A π) k ↔ ∀ w ∈ ws, w.req k ≠ none) ∧
      (match mk with
      | .all => ∀ k, RequiredInput (SuccessfulInput c A π) k
      | .keys ks => ∀ k ∈ ks, RequiredInput (SuccessfulInput c A π) k) := by
  obtain ⟨ws, ok, eq⟩ := RequiredInput.witnesses (success := SuccessfulInput c A π)
    (fun _ hw => hw.intake)
  refine ⟨ws, ok, eq, ?_⟩
  have hk := (Answering.required_exact h hd hc hs ht hπ).sound mk hm
  cases mk with
  | all => exact fun k => (hk k).required hs
  | keys ks => exact fun k hmem => ((hk.2 k).mpr hmem).required hs

/-- When no list is missing, the open graph never asks for the key of a list, and the known
graph spells it precisely when the query reaches it. -/
theorem Answering.list_dependencies (h : Answering F W) (hd : c.δ = F.precision)
    (hc : c.Representable) (hs : Setup c A) (lists : ListsNeverMissing c.prog c.ann)
    {ts : List Entry} (ht : F.total c A = .returned ts) {e : Entry} (he : e ∈ ts)
    {k : Key} (key : c.evidence.ListInput c.prog k)
    {g : KeyGraph × KeyGraph} (hg : F.query c A e.place = .returned g) :
    ¬ g.1.Spells k ∧ (g.2.Spells k ↔ Reach c A e.place k) := by
  have exactKeys := (Answering.query_exact h hd hc hs ht ⟨e, he, rfl⟩).sound g hg
  have law := Answering.total_law h hd hc hs ht
  exact ⟨fun spelled => lists.not_open hs law he key ((exactKeys.1 k).mpr spelled).source,
    (exactKeys.2 k).symm.trans (lists.known key)⟩

/-- Every relevant key is returned. Every returned legal key comes from a pending
unsupplied input at that exact site. -/
theorem Answering.open_at_key (h : Answering F W) (hd : c.δ = F.precision)
    (hc : c.Representable) (hs : Setup c A)
    {ts : List Entry} (ht : F.total c A = .returned ts) {e : Entry} (he : e ∈ ts)
    {k : Key} (key : c.evidence.KeyOf c.prog k)
    {g : KeyGraph × KeyGraph} (hg : F.query c A e.place = .returned g) :
    (SemanticOpen c A e.place k → g.1.Spells k) ∧
    (g.1.Spells k →
      ∃ Φ l, Pending (c.widening A) e.place ⟨Φ, .given l none⟩ ∧
        Φ.instance.argument l = none ∧ Φ.keyOf l = k ∧ c.req k = none) := by
  have exactKeys := (Answering.query_exact h hd hc hs ht ⟨e, he, rfl⟩).sound g hg
  have site := source_at_site hs (Answering.total_law h hd hc hs ht) he key
  exact ⟨fun relevant => (exactKeys.1 k).mp (GuardedDemand.cover hs relevant),
    fun spelled => site.mp ((exactKeys.1 k).mpr spelled).source⟩

end Functions

/-! ## The answers exist (theorem 2) -/

/-- The order on dependencies suffices to construct all three finite answers.
The sets of entries are nested, including their outcomes and ordered reads. -/
theorem finite_answers {c : Ctx} {A : Annotations} (h : StructuralSetup c A) :
    ∃ roots sweep total, EvalLaw c roots ∧ SweepLaw c sweep ∧
      TotalLaw c total ∧ roots ⊆ sweep ∧ sweep ⊆ total := by
  obtain ⟨roots, hr⟩ := h.evaluate
  obtain ⟨sweep, hs⟩ := h.sweep
  obtain ⟨total, ht⟩ := h.total
  exact ⟨roots, sweep, total, hr, hs, ht, hr.in_sweep hs, hs.in_total ht⟩

theorem finite_evaluation {c : Ctx} {A : Annotations} (hs : Setup c A) :
    ∃ es, EvalLaw c es :=
  hs.structural.evaluate

end Lemma.Proofs
