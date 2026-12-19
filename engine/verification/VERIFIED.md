# Verified Lemma Core: state of the proofs

This file lists every top-level theorem as proven or open, and every Lean module that does not
build. The module counts and the theorem states are from one full `lake build Proofs` on
2026-12-18, after step 5 of [`PLAN.md`](../../PLAN.md). A status report is which lines of this file
changed.

The goal: the Rust core does what the [specification](lean/Specification/Ir/Answering.lean) says,
for a specification without limits. That is the theorem `answering` in
[`Proofs/Theorems.lean`](lean/Proofs/Theorems.lean). It is **open**.

## Counts

| What | Count |
|---|---|
| Lean modules under `Proofs` | 1653 |
| Modules that build | 1181 |
| Modules that do not build | 472 |
| of these: with errors of their own | 17 |
| of these: importing a module that was deleted | 88 |
| of these: only depending on one of the above | 367 |
| Theorems in the axiom report ([`Proofs/Axioms.lean`](lean/Proofs/Axioms.lean)) | 589 |
| of these: proven (Lean's axioms `propext`, `Classical.choice`, `Quot.sound` only) | 583 |
| of these: open (depend on `sorry`): `queryWork`, `mustWork`, and `queryRefines`, `answering`, `rootDependencies`, `admitted_completion` through them | 6 |

The module counts are from a full `lake build Proofs` after step 5 (2026-12-18). The axiom counts
are from a build of `Proofs.Theorems`, `Proofs.Runtime` and `Proofs.Axioms` on 2026-12-19.

A theorem in a module that does not build is in neither row of the axiom report. Those are listed
under "Not in the axiom report".

## Theorem 0: `answering`

`answering : ∃ q m, Answering (rustFunctions (rustWorks q m)) (rustWorks q m)`

It is composed by `answering_of_refines` (proven) from these parts:

| Part | What it says | State |
|---|---|---|
| `Encode.newRefines` | the Rust builds its context from a request | proven |
| `planRefines` | `plan` accepts exactly the accepted programs and reports the others | proven |
| `listsRefines` | the list check is true exactly when no list is missing | proven (2026-12-19, `Proofs/ListsRefines.lean`) |
| `Encode.intakeRefines` | `intake` takes exactly the requests of the plan | proven |
| `machineOfStep` | `eval`, `sweep`, `total` and `explain` return the answers of their laws, or stop for the work of the answer | proven (step 4) |
| `stepRefines`, `stepCursor_proof` | the rule of every place | proven |
| `queryCorrect`, `mustCorrect` | what `query` and `must` return is what `Needed`, `Known` and `Must` say, or they stop for the indices | proven (2026-12-19, `Proofs/Query/Contracts.lean`) |
| `queryWork`, `mustWork` | `query` and `must` do not stop when the machine has the indices of their work | **open** (step 6): the works are not defined |
| `Encode.encodeExists` | every representable request has Rust data | proven |
| `faithful_δRust` | the working precision is faithful | proven |
| `determinism` | two answers agree | proven |
| `answersExist` | every request of a plan has an answer of each law | proven |

**Open point of the statement itself:** the work of `query` and `must` is not defined. Until it
is, `answering` only says that there are such works (`∃ q m`). A work that is far too large would
satisfy it. Step 7 of the plan replaces the `∃` by the defined work.

**Size bounds still in the specification:** `Reason.dimensionTooLarge`, `Value.DimBounded`
(`2^40`), `RequestRepresentable`, `Program.Counted` (`2^28`), and `CellSmall` of an instance cell
(`2^28` arguments). Step 7 removes or justifies them.

## What functions that meet `Answering` give

All in [`Proofs/Theorems.lean`](lean/Proofs/Theorems.lean), for any functions that meet
`Answering`.

| Theorem | State |
|---|---|
| `Answering.eval_law`, `Answering.sweep_law`, `Answering.total_law` | proven |
| `Answering.evaluation_entries`, `Answering.sweep_entries`, `Answering.total_entries` | proven |
| `Answering.explain_placed`, `Answering.explain_swept` | proven |
| `Answering.query_exact`, `Answering.must_exact` | proven |
| `Answering.empty_request`, `Answering.empty_query`, `Answering.empty_unchanged` | proven |
| `Answering.exact_reconstruction` | proven |
| `Answering.optional_row` | proven |
| `Answering.list_dependencies` | proven (2026-12-19, `Proofs/RequiredInputs.lean`) |
| `Answering.needed_at_key` | proven (2026-12-19, `Proofs/ConcreteDemand.lean`); holds also when a list may be missing, so that premise is gone |

These are restated on 2026-12-18 for runs that may stop: where the earlier statement spoke of the
value of a function, the new one speaks of what the run returned.

## The calls that the runtime makes

In [`Proofs/Runtime.lean`](lean/Proofs/Runtime.lean), without limits:

| Theorem | State |
|---|---|
| `checkedRoots` | proven |
| `admitted_setup`, `admitted_runtime`, `admitted_total` | proven (2026-12-19) |
| `admitted_completion` | **open** only through `queryWork` and `mustWork` |
| `rootDependencies` (`query` and `must` at the roots, on the heap that the runtime keeps) | **open** only through `queryWork` and `mustWork` |

`total` and `explain` on the heap that an evaluation leaves are proven in
[`Proofs/Machine/Extend.lean`](lean/Proofs/Machine/Extend.lean) (`total_from`, `explain_eval`).
On that heap a call may stop for the cells the heap already holds plus the work of its answer.

Not stated yet, because their definitions are in modules that do not build: `mandatory_inputs`,
`key_graphs_with_paths`, `query_graph_sizes`. `rootExplain` and `checkedRootExplain` are replaced
by `explain_eval`.

Dropped because they only spoke about a limit: `finite_answers_of_reports`, `admitted_root_stop`,
`admitted_roots` (stack bound `2^30`), `admitted_restart`, `mandatory_preservation`,
`recursive_known`, `query_graph_weight`, `query_graph_weight_with_paths`, `numericCapacity`,
`heapBytes`, `queryBytes`, `mustBytes`, `queryStateBytes`.

## The theorems of the specification

Proven, and in the axiom report with Lean's axioms only:

| # | Theorem | Lean |
|---|---|---|
| 1 | Type soundness | `typeSoundness` |
| 2 | The answer exists | `answerExists_final`, `totalExists_final`, `finite_answers`, `finite_evaluation` |
| 3 | Determinism | `determinism`, `explainAgrees`, `explainOutcomes` |
| 4 | Provenance | `provenance`, `sourcesTidy`, `raisedOnce` |
| 5 | Explanation faithfulness | `explains` |
| 6 | Units | `amountsOfOneMeasure`, `stepsOfOneMeasure`, `dimensionsAdd`, `unitProducts`, `suppliedProducts`, `amountOverUnit`, `unitSizes`, `tablesLinked`, `derivedTablesLinked`, `amountsOfTheirMeasure`, `rangesOfOneMeasure`, `membersOfOneMeasure`, `sumsOfOneMeasure`, `sortsOfOneMeasure`, `keyedOfOneMeasure`, `lookupsOfOneMeasure`, `suppliedAmounts`, `suppliedSizes` |
| 7 | Stability | `stability`, `stabilityTotal`, `stabilityTotalExact`, `framesSited` |
| | Range order | `rangeOrder` |
| 8 | Arithmetic | `primitiveSound`, `primitiveSoundAll`, `exactArithmetic`, `approximateIsDefined`, `primitiveFlat`, `primitiveRequirements`, `primitiveRanges`, `orderingIsTotalPreorder`, `arithmeticDefined`, `roundingDefined`, `comparisonsDefined`, `simpleOperatorsDefined`, `approximateDefined`, `roundedIsNearest`, `precisionFailsOnlyNearHalves` |
| 9 | List keys | `listKeys`, `listKeys_eval` |
| 10 | A final violation is final | `finalIsFinal` |
| 11 | The empty request | `EmptyQuery.widens_iff`, `EmptyQuery.bounds`, `EmptyQuery.missed_iff`, `EmptyQuery.reads`, `EmptyQuery.all_requests`, `EmptyQuery.static_union` |
| 11 | Querying a partial request | `covering`, `shrinking`, `irrelevance`, `done` |
| 11 | A `must` key left unsupplied gives no value | `unavoidable`, `optional_row`, `QueryDepthW.Fix.fix_existsA` |

Not proven in this build:

- `lengthSoundness` (theorem 1). The earlier table named it, and no declaration of that name is in
  the tree.

Narrowed on 2026-12-18 and to be restored or justified in step 7: the reach part of
`EmptyQuery.bounds`, `EmptyQuery.all_requests` and `EmptyQuery.static_union` holds for keys whose
rows are on paths of sites (`Ctx.RowsSited`).

## Modules that do not build

### With errors of their own (17)

| Module | Errors |
|---|---|
| `Proofs.Machine.ExplainBudget` | 33 |
| `Proofs.Machine.PlaceCost` | 3 |
| `Proofs.Query.MustParts` | 1 |
| `Proofs.Query.RustGraphKnownSplit` | 50 |
| `Proofs.Query.RustGraphRuns` | 28 |
| `Proofs.Query.RustHnf` | 35 |
| `Proofs.Query.RustRecord` | 6 |
| `Proofs.Query.RustSearchJunction` | 7 |
| `Proofs.Query.RustWorldGlobalDet` | 1 |
| `Proofs.QueryClosureWalk` | 19 |
| `Proofs.QueryDemandDefs` | 101 |
| `Proofs.QueryDemandEntry` | 32 |
| `Proofs.QueryDemandWalk` | 69 |
| `Proofs.QueryGraphs` | 1 |
| `Proofs.QueryOutcomeStepPrefix` | 101 |
| `Proofs.QueryRecordRename` | 86 |
| `Proofs.Steps.WorldSide` | 30 |

### Importing a module that was deleted (88)

| Module | Deleted import |
|---|---|
| `Proofs.Heap.NumericRoom` | `Proofs.Query.RoomCountS` |
| `Proofs.Machine.MustRetained` | `Proofs.Query.RoomCountMustCount`, `Proofs.Query.RoomCountRenKb` |
| `Proofs.Machine.PlacedRanges` | `Proofs.Bytes.RequestRoom` |
| `Proofs.Machine.RequestTotal` | `Proofs.Room.RequestEntryBase` |
| `Proofs.MandatoryWitness` | `Proofs.Bound` |
| `Proofs.Plan.ListFallback` | `Proofs.Room.Q51Sup` |
| `Proofs.Query.ChildTrace` | `Proofs.Machine.BytesPathStores`, `Proofs.Query.RoomLedgerWalkRow`, `Proofs.Query.RoomCountS` |
| `Proofs.Query.CloseGrowth` | `Proofs.Query.CanonTrace` |
| `Proofs.Query.GivenTypeSpace` | `Proofs.Machine.BytesCapacity` |
| `Proofs.Query.GlobalAttempts` | `Proofs.Query.RoomLedgerWalkGlobTour` |
| `Proofs.Query.GlobalTrace` | `Proofs.Query.RoomLedgerWalkGlobSteps` |
| `Proofs.Query.GraphPathSize` | `Proofs.Query.RoomLedgerGraph` |
| `Proofs.Query.KeyBuffers` | `Proofs.Machine.BytesKeyFrames` |
| `Proofs.Query.MustEntry` | `Proofs.Machine.BytesMust` |
| `Proofs.Query.PlacedKeyedWrites` | `Proofs.Machine.BytesKeyRequirements`, `Proofs.Steps.GrowKeyed` |
| `Proofs.Query.PrivateAdvance` | `Proofs.Query.RoomLedgerCanon` |
| `Proofs.Query.QueryAStepCover4` | `Proofs.Machine.BytesChains`, `Proofs.Room.SuppliedSteps` |
| `Proofs.Query.QueryAStepKeyed` | `Proofs.Query.RoomCountCntSets`, `Proofs.Query.RoomCountCntLen` |
| `Proofs.Query.QueryAStepOther` | `Proofs.Steps.GrowS1` |
| `Proofs.Query.QueryAStepUnitObjects` | `Proofs.Heap.OperandBudget`, `Proofs.Steps.GrowUnit` |
| `Proofs.Query.QueryClose` | `Proofs.Query.RoomLedgerEnsureAt`, `Proofs.Query.RoomLedgerClassWalk`, `Proofs.Query.RoomLedgerWildF`, `Proofs.Query.RoomLedgerUniv` |
| `Proofs.Query.QueryDepth` | `Proofs.Plan.BoundSum`, `Proofs.Plan.BoundFramesAll` |
| `Proofs.Query.QueryEntry` | `Proofs.Machine.BytesClosure`, `Proofs.Query.RoomLedgerEntryPrefix`, `Proofs.Query.RoomCountRun`, `Proofs.Query.RoomCountCntVisitReadsAll`, `Proofs.Query.RoomLedgerStart` |
| `Proofs.Query.QueryRefines` | `Proofs.Query.RoomCountMustRoomL`, `Proofs.Query.RoomLedgerEntryReads`, `Proofs.Query.RoomLedgerChooseSite`, `Proofs.Query.RoomCountRenOwn`, `Proofs.Query.RoomLedgerRequestPlaces`, `Proofs.Query.RoomCountCntMustSplitComputed`, `Proofs.Query.RoomCountCntMustSplitReceiver`, `Proofs.Query.RoomLedgerEntryPrefix`, `Proofs.Query.RoomLedgerRegionCount`, `Proofs.Query.RoomLedgerStepSearch` |
| `Proofs.Query.QueryRun` | `Proofs.Query.RoomLedgerWorld` |
| `Proofs.Query.RecallChain` | `Proofs.Query.RoomLedgerWorld`, `Proofs.Query.RoomCountS` |
| `Proofs.Query.RuleBuffers` | `Proofs.Query.RoomCountS`, `Proofs.Machine.BytesWorldElements`, `Proofs.Query.RoomLedgerReadSlots` |
| `Proofs.Query.RustAStep` | `Proofs.Steps.GrowS1`, `Proofs.Steps.GrowGivenFinal` |
| `Proofs.Query.RustAStepGrow` | `Proofs.Steps.GrowS1` |
| `Proofs.Query.RustCanonBelow` | `Proofs.QueryRenameOwn` |
| `Proofs.Query.RustCanonBuild` | `Proofs.Bytes.KeyedSize` |
| `Proofs.Query.RustCanonCell` | `Proofs.Query.RoomLedger` |
| `Proofs.Query.RustCloseBaseL` | `Proofs.Query.RoomCountRenCount` |
| `Proofs.Query.RustCloseEnsure` | `Proofs.Query.RoomLedgerWorld` |
| `Proofs.Query.RustCloseGlobalsL` | `Proofs.Query.RoomCountCloseTerms` |
| `Proofs.Query.RustCloseMainL` | `Proofs.Query.RoomLedgerOrdinary` |
| `Proofs.Query.RustCloseNeeded` | `Proofs.Room.U13Vectors` |
| `Proofs.Query.RustCloseNoZero` | `Proofs.QueryDemandRegionRen` |
| `Proofs.Query.RustCloseRouteL` | `Proofs.Query.RoomLedgerWalkRoute` |
| `Proofs.Query.RustCloseTab` | `Proofs.QueryRenameFns`, `Proofs.QueryRenameWorld`, `Proofs.QueryDemandCanon` |
| `Proofs.Query.RustCloseVisitFullL` | `Proofs.Query.RoomCountCntReadBounds` |
| `Proofs.Query.RustCloseVisitGlobalL` | `Proofs.Query.RoomLedgerOrdinary` |
| `Proofs.Query.RustCloseVisitInputL` | `Proofs.Query.RoomLedgerWalkGlobReads`, `Proofs.Query.RoomCountPlaces` |
| `Proofs.Query.RustCloseVisitLoopL` | `Proofs.Query.RoomLedgerEntryOrigin` |
| `Proofs.Query.RustGraphKnownOpen` | `Proofs.Query.RoomCountRho` |
| `Proofs.Query.RustGraphKnownPrefix` | `Proofs.Machine.BytesPathStores` |
| `Proofs.Query.RustLists2Choice` | `Proofs.Machine.BytesKeyFrames` |
| `Proofs.Query.RustLists2KeyedTyped` | `Proofs.Room.ReadMax` |
| `Proofs.Query.RustLists2Room` | `Proofs.Room.ReadMax`, `Proofs.Bytes.MemoHigh` |
| `Proofs.Query.RustMustEntry` | `Proofs.Query.RoomLedgerEnsureAt` |
| `Proofs.Query.RustMustFormL` | `Proofs.Machine.BytesChains` |
| `Proofs.Query.RustMustGetL` | `Proofs.Query.RoomLedgerEnsureAt`, `Proofs.Query.RoomLedgerWalkBase` |
| `Proofs.Query.RustMustProjectL` | `Proofs.Machine.BytesMustVectors` |
| `Proofs.Query.RustMustUnionL` | `Proofs.Machine.BytesMustSets` |
| `Proofs.Query.RustSearchChoices` | `Proofs.Bytes.MemoHigh` |
| `Proofs.Query.RustSearchHyp` | `Proofs.Bytes.RequestRoom` |
| `Proofs.Query.RustSearchLoop` | `Proofs.Steps.GrowBase` |
| `Proofs.Query.RustSearchNode` | `Proofs.Steps.GrowChoose` |
| `Proofs.Query.RustSearchOneWit` | `Proofs.Query.RoomCountReqObjs`, `Proofs.Steps.GrowWalk` |
| `Proofs.Query.RustWorldElemProvClose` | `Proofs.QueryRenameRead` |
| `Proofs.Query.RustWorldElemProvSwap` | `Proofs.QueryRenameInv` |
| `Proofs.Query.RustWorldGlobalChildIn` | `Proofs.QueryDemandRegionDem` |
| `Proofs.Query.RustWorldGlobalCompose` | `Proofs.QueryRenameOwn`, `Proofs.QueryRenameOpen` |
| `Proofs.Query.RustWorldGlobalExact` | `Proofs.QueryRenameRead` |
| `Proofs.Query.RustWorldGlobalFacts` | `Proofs.QueryDemandCanon` |
| `Proofs.Query.RustWorldGlobalInsts` | `Proofs.QueryRenameOpen` |
| `Proofs.Query.RustWorldGlobalUnits` | `Proofs.Room.U14UnitSpan` |
| `Proofs.Query.RustWorldGlobalUnsettled` | `Proofs.Machine.BytesShapeTop`, `Proofs.Steps.GivenPathReadClassify` |
| `Proofs.Query.RustWorldRulesKey` | `Proofs.Steps.GrowWalk` |
| `Proofs.Query.RustWorldSwap` | `Proofs.Query.RoomLedgerIdPrefix` |
| `Proofs.Query.SearchLaunch` | `Proofs.Bytes.Reads` |
| `Proofs.Query.SearchRangeCapacity` | `Proofs.Bytes.RequestRoom` |
| `Proofs.Query.SearchRangeCounts` | `Proofs.Room.Q39Occs`, `Proofs.Query.RoomCountRenKb` |
| `Proofs.Query.SearchRangeDispatch` | `Proofs.Reasons.LengthsSecondary` |
| `Proofs.Query.SearchRangeIsolated` | `Proofs.Room.IsolatedHeap` |
| `Proofs.Query.SearchRangeVisits` | `Proofs.Machine.BytesSearchRun` |
| `Proofs.Query.SearchRangeWrites` | `Proofs.Machine.BytesApplication` |
| `Proofs.Query.SearchRanges` | `Proofs.Bytes.CellRanges` |
| `Proofs.Query.SegmentSpace` | `Proofs.Machine.BytesCapacity` |
| `Proofs.Query.SupplySpace` | `Proofs.Machine.BytesPathStores` |
| `Proofs.QueryClosure` | `Proofs.QueryRenameKeys` |
| `Proofs.QueryDemandOrderClass` | `Proofs.QueryRenameSup` |
| `Proofs.QueryGraphPaths` | `Proofs.Query.RoomCountRenKb`, `Proofs.Query.RoomCountCntArg`, `Proofs.Query.RoomCountCntLen`, `Proofs.Query.RoomCountSupKeys` |
| `Proofs.QueryMustSet` | `Proofs.QueryRenameKeys` |
| `Proofs.QueryOutcomeChainReach` | `Proofs.QueryDemandRegionDem` |
| `Proofs.QueryOutcomeChainReachHoldSwap` | `Proofs.QueryDemandCanon`, `Proofs.QueryRenameWorld`, `Proofs.QueryRenameGood` |
| `Proofs.QueryOutcomeDepth` | `Proofs.QueryDepthW` |
| `Proofs.QueryRecord` | `Proofs.QueryRenameRead` |

### Only depending on one of the above (367)

`ConcreteDemand`, `Heap.NumericDecisions`, `Heap.NumericRecord`, `InputLists`, `ListAdmission`, `ListEdges`, `ListVisibility`, `Plan.ListDecision`, `Query.BodyBuffers`, `Query.ChildBatches`, `Query.CloseScans`, `Query.CloseTrace`, `Query.ComputeReads`, `Query.ConditionBuffers`, `Query.ElementsBuffers`, `Query.GivenTrace`, `Query.GraphSize`, `Query.KeyChildren`, `Query.KeyWalk`, `Query.OutcomeDemand`, `Query.PrivateEnsure`, `Query.QueryAStepAdd`, `Query.QueryAStepCover`, `Query.QueryAStepCover0`, `Query.QueryAStepCover1`, `Query.QueryAStepCover2`, `Query.QueryAStepCover3`, `Query.QueryAStepCtx`, `Query.QueryAStepEw`, `Query.QueryAStepEwNode`, `Query.QueryAStepEwTree`, `Query.QueryAStepLookup`, `Query.QueryAStepPair`, `Query.QueryAStepUnit`, `Query.QueryKeyFit`, `Query.RustAStepAdd`, `Query.RustAStepBody`, `Query.RustAStepCount`, `Query.RustAStepDet`, `Query.RustAStepDone`, `Query.RustAStepDoneFam`, `Query.RustAStepEnd`, `Query.RustAStepFold`, `Query.RustAStepFormHeld`, `Query.RustAStepJunction`, `Query.RustAStepKeyed`, `Query.RustAStepPlanned`, `Query.RustAStepRealTree`, `Query.RustAStepSearch`, `Query.RustAStepSpec`, `Query.RustAStepUnfold`, `Query.RustCanonWalk`, `Query.RustCanonWalkSmall`, `Query.RustClose`, `Query.RustCloseClosed`, `Query.RustCloseClosedL`, `Query.RustCloseCompose`, `Query.RustCloseCoverL`, `Query.RustCloseGiven`, `Query.RustCloseGivenL`, `Query.RustCloseGlobalDone`, `Query.RustCloseGlobalRead`, `Query.RustCloseGlobals`, `Query.RustCloseGlobalsEdges`, `Query.RustCloseGlobalsFollow`, `Query.RustCloseGlobalsMeet`, `Query.RustCloseGlobalsRun`, `Query.RustCloseInv`, `Query.RustCloseLoop`, `Query.RustCloseLoopInv`, `Query.RustCloseLoopL`, `Query.RustCloseMain`, `Query.RustCloseMet`, `Query.RustCloseNode`, `Query.RustCloseNodeOf`, `Query.RustCloseNodeOfL`, `Query.RustCloseOrd`, `Query.RustCloseRecord`, `Query.RustCloseRecordL`, `Query.RustCloseRoute`, `Query.RustCloseRouteClass`, `Query.RustCloseSem`, `Query.RustCloseVisit`, `Query.RustCloseVisitFull`, `Query.RustCloseVisitGlobal`, `Query.RustCloseVisitLoop`, `Query.RustCloseWork`, `Query.RustCloseWorkFresh`, `Query.RustCloseWorld`, `Query.RustGraphClosedCommon`, `Query.RustGraphKnownConsults`, `Query.RustGraphKnownFallback`, `Query.RustGraphKnownKnown`, `Query.RustGraphKnownKnown0`, `Query.RustGraphKnownParts`, `Query.RustGraphKnownReach`, `Query.RustGraphKnownRepeat`, `Query.RustGraphKnownRowKeys`, `Query.RustGraphKnownRowRoom`, `Query.RustGraphKnownRows`, `Query.RustGraphKnownSiteOpen`, `Query.RustGraphKnownState`, `Query.RustGraphKnownStep`, `Query.RustGraphKnownTW`, `Query.RustGraphKnownWalk`, `Query.RustGraphKnownWalkEdge`, `Query.RustGraphKnownWalkInv`, `Query.RustGraphKnownWalkLoop`, `Query.RustGraphKnownWalkSpells`, `Query.RustGraphKnownWalkStep`, `Query.RustGraphNeeded`, `Query.RustKids`, `Query.RustLists1Base`, `Query.RustLists1Body`, `Query.RustLists1BodyAbs`, `Query.RustLists1BodySpec`, `Query.RustLists1Comp`, `Query.RustLists1Elem`, `Query.RustLists1End`, `Query.RustLists1EndSets`, `Query.RustLists1EndSpec`, `Query.RustLists1ErrRead`, `Query.RustLists1Ew`, `Query.RustLists1EwAbs`, `Query.RustLists1EwSpec`, `Query.RustLists1FindAll`, `Query.RustLists1FindLoops`, `Query.RustLists1FindRead`, `Query.RustLists1FindSpec`, `Query.RustLists1Join`, `Query.RustLists1Junction`, `Query.RustLists1Over`, `Query.RustLists2Elem`, `Query.RustLists2ErrRead`, `Query.RustLists2Keyed`, `Query.RustLists2KeyedErr`, `Query.RustLists2KeyedPost`, `Query.RustLists2KeyedSets`, `Query.RustLists2KeysAbs`, `Query.RustLists2KeysList`, `Query.RustLists2KeysSpan`, `Query.RustLists2LookAbs`, `Query.RustLists2LookCopy`, `Query.RustLists2LookRoom`, `Query.RustLists2LookRows`, `Query.RustLists2LookSets`, `Query.RustLists2LookTop`, `Query.RustLists2LookTyped`, `Query.RustLists2Lookup`, `Query.RustLists2Model`, `Query.RustLists2Odo`, `Query.RustLists2One`, `Query.RustLists2OneLen`, `Query.RustLists2OneRow`, `Query.RustLists2Prefix`, `Query.RustLists2Run`, `Query.RustLists2Small`, `Query.RustLists2Spans`, `Query.RustLists2TopCases`, `Query.RustLists2Values`, `Query.RustMustBody`, `Query.RustMustBodyL`, `Query.RustMustChoose`, `Query.RustMustChooseL`, `Query.RustMustCompute`, `Query.RustMustComputeL`, `Query.RustMustForm`, `Query.RustMustFormSet`, `Query.RustMustFormSetL`, `Query.RustMustGet`, `Query.RustMustInter`, `Query.RustMustInterL`, `Query.RustMustLoop`, `Query.RustMustMain`, `Query.RustMustMainL`, `Query.RustMustMember`, `Query.RustMustMemberL`, `Query.RustMustProject`, `Query.RustMustProjectSet`, `Query.RustMustProjectSetL`, `Query.RustMustPush`, `Query.RustMustRun`, `Query.RustMustStep`, `Query.RustMustStepL`, `Query.RustMustTrans`, `Query.RustMustTrans2`, `Query.RustMustTransErr`, `Query.RustMustTransL`, `Query.RustMustTransOk`, `Query.RustMustUnion`, `Query.RustSearchAdd`, `Query.RustSearchDistinct`, `Query.RustSearchErrRead`, `Query.RustSearchFold`, `Query.RustSearchFoldRule`, `Query.RustSearchGather`, `Query.RustSearchGivenObjs`, `Query.RustSearchLeafCount`, `Query.RustSearchLeaves`, `Query.RustSearchLeavesF`, `Query.RustSearchLoopAcc`, `Query.RustSearchLoopBase`, `Query.RustSearchMakers`, `Query.RustSearchMember`, `Query.RustSearchModes`, `Query.RustSearchOk`, `Query.RustSearchPrefix`, `Query.RustSearchProject`, `Query.RustSearchRank`, `Query.RustSearchRankR`, `Query.RustSearchReadPlace`, `Query.RustSearchRule`, `Query.RustSearchRun`, `Query.RustSearchSupplied`, `Query.RustSearchTotal`, `Query.RustSearchTotalEw`, `Query.RustSearchTotalExt`, `Query.RustSearchTotalWit`, `Query.RustSearchTreeMono`, `Query.RustWorldAdvance`, `Query.RustWorldCanon`, `Query.RustWorldDemand`, `Query.RustWorldElemOp`, `Query.RustWorldElemProv`, `Query.RustWorldElemProvHold`, `Query.RustWorldElemProvLoop`, `Query.RustWorldElemsAdd`, `Query.RustWorldElemsAll`, `Query.RustWorldElemsBase`, `Query.RustWorldElemsEnd`, `Query.RustWorldElemsFind`, `Query.RustWorldElemsFindAll`, `Query.RustWorldElemsFindPure`, `Query.RustWorldElemsFound`, `Query.RustWorldElemsMember`, `Query.RustWorldElemsPass`, `Query.RustWorldElemsPicked`, `Query.RustWorldEnsure`, `Query.RustWorldEnsure10`, `Query.RustWorldEnsure2`, `Query.RustWorldEnsure3`, `Query.RustWorldEnsure4`, `Query.RustWorldEnsure5`, `Query.RustWorldEnsure6`, `Query.RustWorldEnsure7`, `Query.RustWorldEnsure8`, `Query.RustWorldEnsure9`, `Query.RustWorldGlobalApp`, `Query.RustWorldGlobalApps`, `Query.RustWorldGlobalBase`, `Query.RustWorldGlobalChild`, `Query.RustWorldGlobalChildren`, `Query.RustWorldGlobalComplete`, `Query.RustWorldGlobalCount`, `Query.RustWorldGlobalEnd`, `Query.RustWorldGlobalFirst`, `Query.RustWorldGlobalLead`, `Query.RustWorldGlobalLeadBack`, `Query.RustWorldGlobalLeads`, `Query.RustWorldGlobalMembers`, `Query.RustWorldGlobalMerge`, `Query.RustWorldGlobalNamed`, `Query.RustWorldGlobalOf`, `Query.RustWorldGlobalPlaces`, `Query.RustWorldGlobalRead`, `Query.RustWorldGlobalReads`, `Query.RustWorldGlobalRecall`, `Query.RustWorldGlobalRecallR`, `Query.RustWorldGlobalReq`, `Query.RustWorldGlobalRetry`, `Query.RustWorldGlobalRow`, `Query.RustWorldGlobalRows`, `Query.RustWorldGlobalRowsSmall`, `Query.RustWorldGlobalSizes`, `Query.RustWorldGlobalSound`, `Query.RustWorldGlobalStep`, `Query.RustWorldGlobalSteps`, `Query.RustWorldGlobalTour`, `Query.RustWorldGlobalUnit`, `Query.RustWorldGlobalWalk`, `Query.RustWorldGlobalWanted`, `Query.RustWorldGlobalWay`, `Query.RustWorldGlobalWild`, `Query.RustWorldModel`, `Query.RustWorldRulesAStep`, `Query.RustWorldRulesBody`, `Query.RustWorldRulesBodyRule`, `Query.RustWorldRulesCompute`, `Query.RustWorldRulesComputeOk`, `Query.RustWorldRulesComputeR`, `Query.RustWorldRulesComputeRun`, `Query.RustWorldRulesComputeSpec`, `Query.RustWorldRulesComputeUses`, `Query.RustWorldRulesCongr`, `Query.RustWorldRulesDem`, `Query.RustWorldRulesDemFind`, `Query.RustWorldRulesElems`, `Query.RustWorldRulesGiven`, `Query.RustWorldRulesGivenAll`, `Query.RustWorldRulesGrow`, `Query.RustWorldRulesHyp`, `Query.RustWorldRulesPick`, `Query.RustWorldRulesPrem`, `Query.RustWorldRulesReach`, `Query.RustWorldRulesRec`, `Query.RustWorldRulesSupplied`, `Query.SearchRangeAppend`, `Query.SearchRangeArithmetic`, `Query.SearchRangeBody`, `Query.SearchRangeDimensions`, `Query.SearchRangeFind`, `Query.SearchRangeGiven`, `Query.SearchRangeJunction`, `Query.SearchRangeLoop`, `Query.SearchRangeOutput`, `Query.SearchRangePlaced`, `Query.SearchRangePlacedAdmission`, `Query.SearchRangePlacedStep`, `Query.SearchRangeSite`, `Query.SearchRangeStep`, `Query.SearchScaleFault`, `QueryClosureKnown`, `QueryDemandOrderWf`, `QueryGraphsCex`, `QueryGraphsPlan`, `QueryGraphsWithPaths`, `QueryOutcomeChain`, `QueryOutcomeChainAbove`, `QueryOutcomeChainBelow`, `QueryOutcomeChainClosure`, `QueryOutcomeChainClosurePaths`, `QueryOutcomeChainClosureReach`, `QueryOutcomeChainClosureRows`, `QueryOutcomeChainCount`, `QueryOutcomeChainFork`, `QueryOutcomeChainFrames`, `QueryOutcomeChainHold`, `QueryOutcomeChainMade`, `QueryOutcomeChainMadeX`, `QueryOutcomeChainPin`, `QueryOutcomeChainReachHold`, `QueryOutcomeChainReachHoldEnd`, `QueryOutcomeChainSib`, `QueryOutcomeChainSibAll`, `QueryOutcomeChainSibArg`, `QueryOutcomeChainSibAt`, `QueryOutcomeChainSibBind`, `QueryOutcomeChainSibDef`, `QueryOutcomeChainSibNoHold`, `QueryOutcomeChainSibOwn`, `QueryOutcomeChainSibRank`, `QueryOutcomeChainSibWA`, `QueryOutcomeChainSkel`, `QueryOutcomeChainSlot`, `QueryOutcomeChainTied`, `QueryOutcomeFrameOwnBelow`, `QueryOutcomeNest`, `QueryOutcomePinCross`, `QueryOutcomePinCrossBase`, `QueryOutcomeProgress`, `QueryOutcomeProgressCond`, `QueryOutcomeProgressTyped`, `QueryOutcomeProgressWorld`, `QueryRecordElems`, `RecursiveKnown`, `RecursiveSites`, `RequiredInputs`

## Not in the axiom report

These lists are from the build of step 3; some names (`admitted_*`, `checkedRoots`) are back in the
report since. Since step 5 `Proofs.QueryChangesMono` (new), `Proofs.QuerySimAccepting`, `Proofs.QueryUnavoidable`,
`Proofs.QueryOptionalRows` and `Proofs.Mandatory` build, and their theorems are taken off the list
below. The previous axiom report named 357 theorems that the current one cannot name.

### In a module that does not build (148)

`Lemma.Ir.Closure.RecursiveSites.agrees`, `Lemma.Ir.Closure.RecursiveSites.arcs_finite`, `Lemma.Ir.Closure.RecursiveSites.chains_ok`, `Lemma.Ir.Closure.RecursiveSites.fallback_keys`, `Lemma.Ir.Closure.RecursiveSites.known_spells`, `Lemma.Ir.Closure.RecursiveSites.literal_concrete`, `Lemma.Ir.Closure.RecursiveSites.literal_finite`, `Lemma.Ir.Closure.RecursiveSites.literal_spells`, `Lemma.Ir.Closure.RecursiveSites.of_walk`, `Lemma.Ir.Closure.RecursiveSites.shared_walk`, `Lemma.Ir.Closure.RecursiveSites.siteGraph_spells`, `Lemma.Ir.Closure.RecursiveSites.spells`, `Lemma.Ir.Closure.RecursiveSites.valid`, `Lemma.Ir.Execution.Success.absent_row`, `Lemma.Ir.Execution.Success.outside`, `Lemma.Ir.Execution.Success.overweight`, `Lemma.Ir.Execution.required_root_iff`, `Lemma.Ir.Execution.reserve_roots_spec`, `Lemma.Ir.Execution.success_iff`, `Lemma.Ir.ListsNeverMissing.asked_concrete`, `Lemma.Ir.ListsNeverMissing.asked_iff`, `Lemma.Ir.ListsNeverMissing.closed`, `Lemma.Ir.ListsNeverMissing.empty_table`, `Lemma.Ir.ListsNeverMissing.known`, `Lemma.Ir.ListsNeverMissing.match_site`, `Lemma.Ir.ListsNeverMissing.needed_at_site`, `Lemma.Ir.ListsNeverMissing.no_widening_root`, `Lemma.Ir.ListsNeverMissing.not_needed`, `Lemma.Ir.ListsNeverMissing.pending_concrete`, `Lemma.Ir.ListsNeverMissing.reaches_concrete`, `Lemma.Ir.Must.required`, `Lemma.Ir.MustKeys.fold_iff`, `Lemma.Ir.MustKeys.intersect_iff`, `Lemma.Ir.MustKeys.ordered`, `Lemma.Ir.MustKeys.witnesses`, `Lemma.Ir.Needed.no_fallback`, `Lemma.Ir.PatternGraph.compact`, `Lemma.Ir.PatternGraph.input_paths`, `Lemma.Ir.PatternGraph.query_graphs`, `Lemma.Ir.QueryDepthW.TS.pinned_size_factor`, `Lemma.Ir.QueryDepthW.TS.typed_size_factor`, `Lemma.Ir.QueryDepthW.TS.witness_size_memo`, `Lemma.Ir.RequiredInput.finite`, `Lemma.Ir.RequiredInput.witnesses`, `Lemma.Ir.SparseRows.Witness.counterexample`, `Lemma.Ir.SparseRows.Witness.planned`, `Lemma.Ir.SparseRows.Witness.sparse_input_weight`, `Lemma.Ir.SparseRows.Witness.unbounded`, `Lemma.Ir.SparseRows.not_keyGraphs`, `Lemma.Ir.SparseRows.recursive_keys`, `Lemma.Ir.SuccessfulInput.intake`, `Lemma.Link.BinderScan.Fits.roots`, `Lemma.Link.NumericStorage.Backed.extend`, `Lemma.Link.NumericStorage.BinaryBounds.sound`, `Lemma.Link.NumericStorage.Budget.inverse_pair`, `Lemma.Link.NumericStorage.Budget.operand`, `Lemma.Link.NumericStorage.Enclosed.compare_sound`, `Lemma.Link.NumericStorage.Export.complete`, `Lemma.Link.NumericStorage.Export.empty`, `Lemma.Link.NumericStorage.Export.exact`, `Lemma.Link.NumericStorage.Export.finish`, `Lemma.Link.NumericStorage.Export.root`, `Lemma.Link.NumericStorage.Export.size_bound`, `Lemma.Link.NumericStorage.Export.sound`, `Lemma.Link.NumericStorage.History.count`, `Lemma.Link.NumericStorage.History.fits`, `Lemma.Link.NumericStorage.History.next`, `Lemma.Link.NumericStorage.Stores.backed_count`, `Lemma.Link.NumericStorage.Stores.backed_room`, `Lemma.Link.NumericStorage.Stores.count`, `Lemma.Link.NumericStorage.Stores.gather`, `Lemma.Link.NumericStorage.Stores.inverse_enclosed`, `Lemma.Link.NumericStorage.Stores.lazy_room`, `Lemma.Link.NumericStorage.Stores.leaf_in_heap`, `Lemma.Link.NumericStorage.Stores.leaves`, `Lemma.Link.NumericStorage.Stores.query_bytes`, `Lemma.Link.NumericStorage.Stores.record_binary`, `Lemma.Link.NumericStorage.Stores.record_funded`, `Lemma.Link.NumericStorage.Stores.record_leaf`, `Lemma.Link.NumericStorage.Stores.record_power`, `Lemma.Link.NumericStorage.Stores.record_unary`, `Lemma.Link.NumericStorage.Stores.stack_word`, `Lemma.Link.NumericStorage.Stores.traversal_room`, `Lemma.Link.NumericStorage.UnaryBounds.sound`, `Lemma.Link.NumericStorage.budget`, `Lemma.Link.NumericStorage.capacity`, `Lemma.Link.NumericStorage.vectors`, `Lemma.Link.QueryCanon.kidsFit_of_stepRoom`, `Lemma.Link.QueryLists.keyedScan_of_plan`, `Lemma.Link.QuerySearch.NodeRoom.of_ranges`, `Lemma.Link.QuerySearch.RangeWrites.internTable`, `Lemma.Link.QuerySearch.RangeWrites.itemWrites`, `Lemma.Link.QuerySearch.RangeWrites.rootPlaces`, `Lemma.Link.QuerySearch.StepBuffers.isolated`, `Lemma.Link.QuerySearch.StepBuffers.searchWrites`, `Lemma.Link.QuerySearch.loopRoom_of_plan`, `Lemma.Link.QuerySearch.nodeOkAt_search`, `Lemma.Link.QuerySearch.nodeOkAt_searchG`, `Lemma.Link.QuerySearch.pathCellsFit`, `Lemma.Link.QuerySearch.pathHeapFit`, `Lemma.Link.QuerySearch.placedStepWritesIsolated`, `Lemma.Link.QuerySearch.placedWritesOfStep`, `Lemma.Link.QuerySearch.searchRoom_at`, `Lemma.Link.QuerySearch.searchRoom_of_plan`, `Lemma.Link.QuerySearch.search_inputs_of_plan`, `Lemma.Link.QuerySearch.search_run_at`, `Lemma.Link.QuerySearch.search_run_of_plan`, `Lemma.Link.QuerySearch.search_spec_charged_at`, `Lemma.Link.QuerySearch.step_ranges`, `Lemma.Link.QuerySearch.step_ranges_at`, `Lemma.Link.QuerySearch.step_ranges_except_keyed`, `Lemma.Link.QuerySearch.step_ranges_keyed`, `Lemma.Link.QuerySearch.step_ranges_of_plan`, `Lemma.Link.QuerySearch.step_ranges_placed`, `Lemma.Link.QuerySearch.step_ranges_using`, `Lemma.Link.QuerySearch.visit_ranges_of_plan`, `Lemma.Link.QuerySearch.visit_room`, `Lemma.Link.QueryTop.GraphSizes.weightWithPaths`, `Lemma.Link.QueryTop.direct_paths`, `Lemma.Link.QueryTop.path_closure_charge`, `Lemma.Link.QueryTop.producer_le_factor`, `Lemma.Link.QueryTop.representable_none_of`, `Lemma.Link.QueryWorld.nameable_units_run`, `Lemma.Link.RoomQ.request_reads_spec`, `Lemma.Link.RoomUnit.check_edges_spec`, `Lemma.Link.RoomUnit.check_sites_spec`, `Lemma.Link.RoomUnit.input_lists_spec`, `Lemma.Link.RoomUnit.missing_list_fallback_iff`, `Lemma.Link.RoomUnit.missing_list_fallback_spec`, `Lemma.Link.RoomUnit.unbound_application`, `Lemma.Link.RoomUnit.visible_missing_spec`, `Lemma.Machine.CheckedRoots.completes`, `Lemma.Machine.MustRetained.copyHeld`, `Lemma.Machine.MustRetained.copyKeys`, `Lemma.Machine.checked_explain`, `Lemma.Machine.evaluate_roots_spec`, `Lemma.Machine.isolatedRunRoom`, `Lemma.Machine.isolatedTotal`, `Lemma.Machine.mustRetained`, `Lemma.Machine.placeCostBound_of_input`, `Lemma.Machine.replayCostWithin`, `Lemma.Machine.replay_roots`, `Lemma.Machine.requestBaseWithin`, `Lemma.Machine.root_lookup`, `Lemma.Machine.root_places_spec_ordered`, `Lemma.Machine.run_total_spec`, `Lemma.Machine.start_roots_ordered`, `Lemma.Proofs.list_admission`

### No declaration of that name found (195)

These were deleted with the limits or renamed, or the search by name did not find them. Step 7 of the plan checks each.

`Lemma.Bytes.admittedIsolatedHeap`, `Lemma.Bytes.admittedIsolatedLedger`, `Lemma.Bytes.admittedIsolatedPlaces`, `Lemma.Bytes.admittedRequestHeap`, `Lemma.Bytes.entryHeapWithin`, `Lemma.Bytes.isolatedAggregate`, `Lemma.Bytes.isolatedBaseExact`, `Lemma.Bytes.isolatedLedgerFits`, `Lemma.Bytes.ledgerWithinAggregate`, `Lemma.Bytes.measuredEntryBase`, `Lemma.Bytes.requestHeapStep`, `Lemma.Bytes.requestHeapStepAt`, `Lemma.Bytes.requestLedgerFits`, `Lemma.Bytes.requestWorldFits`, `Lemma.Ir.EvalLaw.success_at`, `Lemma.Ir.Execution.evalLaw_iff`, `Lemma.Ir.Execution.sweepLaw_iff`, `Lemma.Ir.Execution.totalLaw_iff`, `Lemma.Ir.QueryFinite.elem_finiteA`, `Lemma.Ir.QueryFinite.inst_finiteA`, `Lemma.Ir.QueryFinite.keys_finiteA`, `Lemma.Ir.QueryFinite.list_finiteA`, `Lemma.Ir.QueryFinite.reach_finiteA`, `Lemma.Ir.Room.SuppliedSites.supplied_demands_of_cost`, `Lemma.Ir.Room.SuppliedSites.supplied_reads_of_cost`, `Lemma.Ir.Room.readSupply_prepared`, `Lemma.Ir.answerWithinBound`, `Lemma.Ir.holds_structural`, `Lemma.Ir.lengthSoundness`, `Lemma.Link.BinderScan.successor_fits`, `Lemma.Link.BudgetInputs.of_scan`, `Lemma.Link.BudgetInputs.of_setup`, `Lemma.Link.BudgetInputs.prepared`, `Lemma.Link.Encode.finite_intake_loop`, `Lemma.Link.Encode.preparedRoom_of_counts`, `Lemma.Link.NumericStorage.Stores.bytes`, `Lemma.Link.QueryClose.UnivRun.obj_card_at`, `Lemma.Link.QuerySearch.keyedRawIsolated`, `Lemma.Link.QueryTop.EntrySets.reservedRuns_le`, `Lemma.Link.QueryTop.admittedRequestWorlds`, `Lemma.Link.QueryTop.given_request_sum`, `Lemma.Link.QueryTop.mustRequestAggregate`, `Lemma.Link.QueryTop.mustRequestMemoBound`, `Lemma.Link.QueryTop.mustRequestPlaces`, `Lemma.Link.QueryTop.mustRequestRoutes`, `Lemma.Link.QueryTop.mustRequestRunCells`, `Lemma.Link.QueryTop.mustRequestRuns`, `Lemma.Link.QueryTop.mustRequestSchedule`, `Lemma.Link.QueryTop.mustRequestSlots`, `Lemma.Link.QueryTop.preparedRequestExecution`, `Lemma.Link.QueryTop.queryRequestAggregate`, `Lemma.Link.QueryTop.queryRequestMemoBound`, `Lemma.Link.QueryTop.queryRequestPlaces`, `Lemma.Link.QueryTop.queryRequestRoutes`, `Lemma.Link.QueryTop.queryRequestRunCells`, `Lemma.Link.QueryTop.queryRequestRuns`, `Lemma.Link.QueryTop.queryRequestSchedule`, `Lemma.Link.QueryTop.queryRequestSlots`, `Lemma.Link.QueryTop.requestGivenAdmission`, `Lemma.Link.QueryTop.requestGivenLaunch`, `Lemma.Link.QueryTop.requestGivenRoom`, `Lemma.Link.QueryTop.requestGivenRunState`, `Lemma.Link.QueryTop.requestMemo_must`, `Lemma.Link.QueryTop.requestMemo_query`, `Lemma.Link.QueryTop.requestSearchAt`, `Lemma.Link.QueryTop.requestSearchRun`, `Lemma.Link.RoomLedger.ledger_load_for`, `Lemma.Link.RoomQ.RequestFields.exactCharges`, `Lemma.Link.RoomQ.RequestFields.walkExact`, `Lemma.Link.RoomQ.RequestRegions.hrenEq`, `Lemma.Link.RoomQ.RequestRegions.swEq`, `Lemma.Link.RoomQ.RequestWalk.fields`, `Lemma.Link.RoomQ.RequestWalk.fieldsRegions`, `Lemma.Link.RoomQ.isolatedShared`, `Lemma.Link.RoomQ.isolated_base_spec`, `Lemma.Link.RoomQ.qrD_heap`, `Lemma.Link.RoomQ.queryRoom_proof`, `Lemma.Link.RoomQ.query_room_for_isolated`, `Lemma.Link.RoomQ.query_room_for_spec`, `Lemma.Link.RoomQ.site_graph_room`, `Lemma.Link.RoomUnit.unit_vectors_run`, `Lemma.Link.structural_of_reports`, `Lemma.Link.sweepInTotal`, `Lemma.Machine.GlobalBytes.MemoHistory.keep`, `Lemma.Machine.GlobalBytes.MemoHistory.write`, `Lemma.Machine.GlobalBytes.RetainedPass.storage`, `Lemma.Machine.GlobalBytes.appBatch`, `Lemma.Machine.GlobalBytes.appendPath`, `Lemma.Machine.GlobalBytes.appsCopies`, `Lemma.Machine.GlobalBytes.attemptMemo`, `Lemma.Machine.GlobalBytes.attemptStorage`, `Lemma.Machine.GlobalBytes.attemptsMemo`, `Lemma.Machine.GlobalBytes.attemptsStorage`, `Lemma.Machine.GlobalBytes.batchSpace`, `Lemma.Machine.GlobalBytes.canonPath`, `Lemma.Machine.GlobalBytes.canonStorage`, `Lemma.Machine.GlobalBytes.canonicalBuilt`, `Lemma.Machine.GlobalBytes.childCopies`, `Lemma.Machine.GlobalBytes.childStorage`, `Lemma.Machine.GlobalBytes.copySpace`, `Lemma.Machine.GlobalBytes.elementStorage`, `Lemma.Machine.GlobalBytes.keyCalls`, `Lemma.Machine.GlobalBytes.keyStorage`, `Lemma.Machine.GlobalBytes.listStorage`, `Lemma.Machine.GlobalBytes.materialSpace`, `Lemma.Machine.GlobalBytes.memberBatch`, `Lemma.Machine.GlobalBytes.memberGrowth`, `Lemma.Machine.GlobalBytes.memoNew`, `Lemma.Machine.GlobalBytes.mergeStorage`, `Lemma.Machine.GlobalBytes.missSpace`, `Lemma.Machine.GlobalBytes.passStorage`, `Lemma.Machine.GlobalBytes.prefixGrowth`, `Lemma.Machine.GlobalBytes.prefixMemo`, `Lemma.Machine.GlobalBytes.prefixRunWith`, `Lemma.Machine.GlobalBytes.privateCalls`, `Lemma.Machine.GlobalBytes.recordStorage`, `Lemma.Machine.GlobalBytes.renameSpace`, `Lemma.Machine.GlobalBytes.retained`, `Lemma.Machine.GlobalBytes.retainedHit`, `Lemma.Machine.GlobalBytes.retainedPass`, `Lemma.Machine.GlobalBytes.searchStorageAtCapacity`, `Lemma.Machine.GlobalBytes.sizeGrowth`, `Lemma.Machine.GlobalBytes.tourStorage`, `Lemma.Machine.GlobalBytes.turnMemo`, `Lemma.Machine.GlobalBytes.visitStorage`, `Lemma.Machine.GlobalBytes.walkStorage`, `Lemma.Machine.GlobalBytes.wantSpace`, `Lemma.Machine.GlobalBytes.writeSpace`, `Lemma.Machine.HnfBytes.aboveRun`, `Lemma.Machine.HnfBytes.columnsRun`, `Lemma.Machine.HnfBytes.differenceSpace`, `Lemma.Machine.HnfBytes.divideSpace`, `Lemma.Machine.HnfBytes.euclidRun`, `Lemma.Machine.HnfBytes.gatherRun`, `Lemma.Machine.HnfBytes.memberStorage`, `Lemma.Machine.HnfBytes.reduceRun`, `Lemma.Machine.LimbBytes.correction`, `Lemma.Machine.LimbBytes.divisionSpace`, `Lemma.Machine.LimbBytes.productHistory`, `Lemma.Machine.LimbBytes.productSpace`, `Lemma.Machine.RawStorage.prefix`, `Lemma.Machine.consultStorage`, `Lemma.Machine.denseRoom`, `Lemma.Machine.finished`, `Lemma.Machine.graphCounts`, `Lemma.Machine.knownStorage`, `Lemma.Machine.mergeWork`, `Lemma.Machine.neededStorage`, `Lemma.Machine.pathCopy`, `Lemma.Machine.reference_total_input`, `Lemma.Machine.rowVisit`, `Lemma.Machine.rowWork`, `Lemma.Machine.run_total_for`, `Lemma.Machine.siteStorage`, `Lemma.Machine.siteVisit`, `Lemma.Machine.spanStorage`, `Lemma.Machine.start_env_for`, `Lemma.Machine.total_extends`, `Lemma.Machine.total_run_from_heap`, `Lemma.Machine.unitVisit`, `Lemma.Machine.vectorStorage`, `Lemma.Machine.walkBuffers`, `Lemma.Machine.wideInput`, `Lemma.Machine.wideProduct`, `Lemma.Machine.wideSum`, `Lemma.Machine.wideWork`, `Lemma.Proofs.admitted_completion`, `Lemma.Proofs.admitted_restart`, `Lemma.Proofs.admitted_root_stop`, `Lemma.Proofs.admitted_roots`, `Lemma.Proofs.admitted_runtime`, `Lemma.Proofs.admitted_setup`, `Lemma.Proofs.admitted_total`, `Lemma.Proofs.checkedRootExplain`, `Lemma.Proofs.checkedRoots`, `Lemma.Proofs.evaluation_entries`, `Lemma.Proofs.exact_reconstruction`, `Lemma.Proofs.finite_answers_of_reports`, `Lemma.Proofs.heapBytes`, `Lemma.Proofs.key_graphs_with_paths`, `Lemma.Proofs.list_dependencies`, `Lemma.Proofs.mandatory_inputs`, `Lemma.Proofs.mandatory_preservation`, `Lemma.Proofs.mustBytes`, `Lemma.Proofs.needed_at_key`, `Lemma.Proofs.numericCapacity`, `Lemma.Proofs.queryBytes`, `Lemma.Proofs.queryStateBytes`, `Lemma.Proofs.query_graph_sizes`, `Lemma.Proofs.query_graph_weight`, `Lemma.Proofs.query_graph_weight_with_paths`, `Lemma.Proofs.recursive_known`, `Lemma.Proofs.rootExplain`, `Lemma.Proofs.sweep_entries`, `Lemma.Proofs.total_entries`
