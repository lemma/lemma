# What is proven of the core

The Lemma IR is implemented once, in Rust (`engine/src/core`, extracted by the unpublished [lemma-ir harness](extraction/Cargo.toml)). The [public runtime](../documentation/runtime.md) calls this implementation. Artifact decoding, input mapping and result presentation in `engine/src/runtime` are outside the current translation. The [roadmap](../documentation/ROADMAP.md#runtime-verification) defines their verification scope.

`engine/verification/lean` has three libraries:

- `Generated`: the Lean that Charon and Aeneas make from that Rust. The verified gate regenerates it from source. It stays out of version control.
- `Specification`: the IR as definitions (`Specification/Ir`), and what must hold of the Rust functions (`Specification/Link`). It includes the proof that the refinements imply the public contract and imports nothing from `Proofs`.
- `Proofs`: theorems.

`cargo run -p xtask -- verified` translates and builds all three. It fails on a `sorry`, on a warning outside `Generated`, on anything of the translation that is an axiom or opaque, and on any axiom other than Lean's own `propext`, `Classical.choice` and `Quot.sound` of a theorem that `Proofs/Axioms.lean` prints: the final theorem and every theorem that `Proofs/Theorems.lean` lists. Nothing of `engine/src/core` is excluded from the translation.

For optional kernel replay with Lean 4.36.0, run each leaf module in its own process from `engine/verification/lean` inside the development shell, for instance `lake env leanchecker -v Proofs.QueryGraphsPlan`. Avoid module prefixes that select several files. In a combined replay the checker can retain a cached module name after freeing its imported memory and crash during the next lookup. This is separate from the verified gate.

## The final theorem

[Proofs/Theorems.lean](lean/Proofs/Theorems.lean) assembles the refinements and lists the proofs of the semantic laws through theorem 11.

```lean
theorem answering : Answering rustFunctions
```

[Answering](lean/Specification/Ir/Answering.lean) specifies the eight public operations. The theorem has no caller-supplied proof obligation. The contract itself states the representability, precision, planning, intake and place conditions for each operation. [QueryRefines.lean](lean/Proofs/Query/QueryRefines.lean) proves the internal query premises for both modes.

- `plan` decides admission and returns each rejection report once. `intake` decides whether a request is accepted.
- `eval` answers the roots. `sweep` includes the swept places. `total` covers every place of this request, including places evaluation did not reach. Answers agree on shared places.
- `explain` gives the read trace of any entry of `total`. This includes the entries of `sweep`. The [rootExplain theorem](lean/Proofs/Machine/RootExplain.lean) also proves `ExplainLaw` for an entry already computed by `eval` when the heap has room for replay. It bounds the intermediate buffers and proves the resulting heap meets the initial size conditions for a later run. The runtime checks this space condition and uses `total` if it fails.
- `query` returns the two key graphs for a place in `total`. `must` returns a finite key list or all keys. See [Dependency guarantees](#dependency-guarantees).

The assembly in [Link/Answering.lean](lean/Specification/Link/Answering.lean) uses these results.

| Proposition | What it says | Proof |
|---|---|---|
| `NewRefines` | `Ctx::new` builds a context that stands for the Lean one | `Proofs/Encode` |
| `PlanRefines` | `plan` returns the reports the Lean decides | `Proofs/Plan` |
| `IntakeRefines` | `intake` accepts exactly the requests satisfying `Ctx.Intake` under the plan | `Proofs/Encode` |
| `EvalRefines`, `SweepRefines`, `TotalRefines`, `ExplainRefines` | the stack machine gives the answers of the laws | `Proofs/Machine` (`machine_of_step`) |
| `QueryRefines`, `MustRefines` | the returned graphs and keys agree with the IR relations | `Proofs/Query/QueryRefines.lean` |
| `SweepInTotal` | every swept place occurs in the total answer | `Proofs/SweepInTotal.lean` |
| `StepRefines` | the rule `step` of every place refines `Step`, for the 22 families of expressions | `Proofs/Steps`, `Proofs/Apply`, `Proofs/F1`, assembled in `Proofs/Theorems.lean` |
| `EncodeExists` | every representable program and request has a Rust encoding | `Proofs/Encode` |
| `Faithful δRust` | the exact and approximate arithmetic of `engine/src/core/math` is `Primitives.lean` at the precision of the Rust | `Proofs/Math` |
| `Determinism` | two answers agree on every place they share | `Proofs/Determinism.lean` |

`Specification/Link` states the refinement: a Rust datum stands for a Lean datum (`Rep` relations, `Static.lean`, `Heap.lean`); a function returns `ok` (it ends and does not panic) and what it returns stands for what the law says. `Steps.lean` states, for each family, that the rule is sound and complete against the place it reads, and how many cells of the heap it adds; the machine sums those over an answer and shows that the heap stays below `usize`.

## Reading a stored number

Call [`rationals::parts(&value)`](../src/core/math/rationals.rs) to obtain the reduced fraction. `is_negative()` gives the sign. `numerator()` and `denominator()` borrow the unsigned magnitudes. Each magnitude stores base-2³² limbs with the least significant limb first. Zero has an empty numerator, a positive denominator of one and no negative sign.

The [accessor proofs](lean/Proofs/Math/RationalAccess.lean) show that the signed quotient equals the stored value and that rebuilding a valid operand returns the same Rust representation. For an exact third, the caller gets 1 and 3. For an approximation, the caller gets the fraction chosen by the operation, without further rounding. The [external Rust tests](../tests/rational_access.rs) cover both representations.

## Dependency guarantees

[Query.lean](lean/Specification/Ir/Query.lean) defines the sets. Graph membership agrees exactly with these definitions. The analysis treats unknown conditions independently, so it can include keys that correlated conditions would rule out.

- `Needed` follows remaining sources of missing data to unbound, unsupplied inputs without a fallback. It is empty exactly when the outcome has no `present` source. A final violation can therefore be done.
- `Known` contains keys in the reach that are supplied or have a fallback. A fallback can itself depend on missing data.
- `Must` is calculated in the accepting world. Leaving a reported key unsupplied prevents a value in any accepted request for the same program, annotations and precision at that place. The converse is not a theorem.

An [extension](lean/Specification/Ir/Theorems.lean) keeps supplied values and adds only inputs without fallbacks. At a shared place, a value or a violation with only final sources stays exactly the same. Every later `present` source is covered by the earlier `Needed`. Under extension `Needed` can only shrink. The union with `Known` can gain only newly supplied keys in the earlier reach that had no value. Independently of extension, agreement on the earlier union suffices for the same outcome at a shared place under the hypotheses of `Irrelevance`.

The [axiom audit](lean/Proofs/Axioms.lean) includes `stabilityTotalExact`, `covering`, `shrinking`, `irrelevance`, `done` and `unavoidable`. The separate graph-size proposition `KeyGraphs` is outside `Answering`.

### Querying with an empty request

For a planned, representable program with representable annotations and limits at the implementation precision, the empty request passes intake. Every root member occurs in its total. To compare other targets across requests, check that the same expression and frame occur in both totals. A row created by supplying data may have no corresponding place in the empty total.

[The public theorems](lean/Proofs/Theorems.lean) give two useful guarantees at a shared target.

- Under extension, empty `Needed` covers every later need and every later `present` source. The semantic empty `Reach` covers both later graphs.
- For any accepted representable request, including fallback overrides, supplying none of the keys spelled by either empty graph preserves the outcome.

The empty graphs can miss reads. In [the junction counterexample](lean/Proofs/QueryEmptyCex.lean), `x and false` reads an input `x` that has no fallback. Neither empty graph contains `x`. Supplying it adds it to `Known` while the result stays false. Even empty `Reach` can miss a branch enabled by overriding a fallback.

[EmptyQuery.static_union](lean/Proofs/QueryEmpty.lean) characterizes possible needs and reach across all accepted representable requests. It suffices to consider requests retaining only fallback overrides and their enclosing row counts. This is a semantic characterization. The public query returns two graphs for one request.

### Graph size

Graph size counts nodes and edges. For the actual graphs returned by Rust at a place in the total answer, [query_graph_weight_with_paths](lean/Proofs/Theorems.lean) proves

```text
size(Needed) + size(Known) ≤ F(program, annotations) × queryWeight + 4 × suppliedPathWeight
```

[The input weight](lean/Specification/Ir/Query.lean) sums the lengths in segments of distinct supplied keys and row keys named by supplied values within the allowed row depth. Repeated factors share a charge. This conservative measure includes unread values and row keys in ill-shaped values. It can be determined from the input before running the query.

Neither charge uses a fixed machine-size ceiling. Rust calls still require representability. For arbitrary semantic requests, [KeyGraphsWithPaths](lean/Proofs/QueryGraphsWithPaths.lean) proves the same guarantee by constructing exact graphs with a stronger coefficient of two for supplied paths. Its program-dependent catalogue can be large. Rust does not enumerate it.

Two other [returned graph bounds](lean/Proofs/Theorems.lean) serve different purposes.

- `query_graph_sizes` counts closure nodes, first edges, [shared suffixes per destination, site walks and request paths](lean/Proofs/Query/GraphSize.lean). This bound exposes how the input affects the output.
- `query_graph_weight` bounds the combined size by a program-dependent factor times `queryWeight`. The factor uses the representability ceilings for rows and request paths. It gives no linear scaling guarantee independent of those ceilings.

For arbitrary semantic requests, [finite graphs exist](lean/Proofs/QueryGraphs.lean), but [a fixed admitted program refutes the universal claim](lean/Proofs/QueryGraphsPlan.lean) in `KeyGraphs`. One supplied amount can name arbitrarily many unit paths through even row positions. The query weight stays at most 23. An exact graph for `Known` needs a separate edge for each such position because it must exclude the intervening odd positions. A general size bound must account for the consulted paths, even when the request supplies just one key.

## Representable programs

`Answering` holds for programs and requests that are data of a size the Rust can hold, `Representable` (`Specification/Ir/Representable.lean`), on a platform with 64-bit words (`Platform64`): numbers that name things are below 2^32, exponents of units and measures below 2^31, an expression has at most 2^28 parts, a program at most 2^28 expressions (a `sizeOf` expression for each unit row included), a request value at most 2^29 cells, a request at most 2^40 cells in all, and the tables of all definitions together, and their rows, fewer than 2^32. `plan` rejects a program that is too large (`TooLarge`: lengths, list sizes); a program or request beyond the limits above is not data of the core.

## The level 2 specification: `engine/verification/lean/Specification/Ir`

What a program means apart from how it is stored: the semantics of the IR, written from scratch. It imports nothing generated.

| File | Content |
|---|---|
| `Syntax.lean` | Types, expressions, programs |
| `Values.lean` | Values, instances, frames, places, outcomes |
| `Primitives.lean` | The operator table and the approximate functions |
| `Rules.lean` | The request values, the context, the evidence of sites and applications, the strict and junction combinators |
| `Meaning.lean` | The shape of request values and the pure parts of the rules |
| `Typing.lean` | Types, subsumption, well-formed types, the types of the primitives, `Typed` |
| `Evidence.lean` | The parts of an expression, the annotation trees (rank, layer, length, total), the occurrences with their frames |
| `Ranking.lean`, `Lengths.lean` | `Ranked` and `Long`: the ranking and the lengths are right |
| `Static.lean` | Scope, well-formedness, acceptance, the limits, the bound, `Planned` |
| `Reports.lean` | `Spot`, `Rejection`, the reports of `plan` for every spot, and that they agree with `Planned` |
| `Steps.lean` | `Step`: the rule of a place, with the places it reads, in order |
| `Answers.lean` | Instance sites, accepted requests, answers, swept places, the laws of `eval`, `sweep`, `total` and `explain` |
| `Theorems.lean` | Determinism, provenance, explanations, a final violation is final, stability under extension, the answer exists, list keys |
| `Answering.lean` | `Functions` and theorem 0 |
| `Query.lean`, `QueryWorld.lean`, `KeyGraph.lean` | Dependency sets, the two worlds, graph membership and theorem 11 |
| `Room.lean` | Planner accounting for the query operations |
| `Soundness.lean` | Types of values and theorem 1; the statements of units (theorem 6) and of primitives (theorem 8); the order of ranges |

What a rule reads is in `Step`: an answer is a sequence of places each with the outcome its rule gives from the outcomes before it, so the explanation is what the rules read.

## The level 2 proofs

`engine/verification/lean/Proofs` (library `Proofs`). Every theorem depends on Lean's own axioms only.

| File | Proves |
|---|---|
| `Determinism.lean` | `determinism`: two answers agree on every place they share, through the determinism of every reading relation and of `Step` |
| `FinalIsFinal.lean` | `finalIsFinal`: a final source that a rule reads is in its outcome, but for an `and`, `or`, `any` or `all` that an operand read decides, which gives the absorbing value |
| `Provenance.lean`, `Raised.lean`, `Defined.lean`, `PassedOn.lean`, `PassedSupplied.lean`, `SuppliedSources.lean`, `ProvenanceTheorem.lean` | `provenance`: every source of an outcome is held by a read or fails at its place (the requirement fails on the values read, with the subject of the place); the sources that do not fail are among those of the places the rule read, each once, in the order of first read (`ReadSources`); when none fails they are exactly those (not for an `and`, `or`, `any` or `all` that another operand decides); a supplied `given` has exactly the sources `dedup L`, `L` the contributions of its items, ends or paths and sizes in the order in which they are read, and `L` is unique; every source appears first at a place of the trace that fails on it and reads none that holds it; a `present` source names a `given` without a fallback that nothing supplies and nothing binds |
| `RankFinal.lean`, `RankProgress.lean`, `RankFields*.lean`, `RankFamA*` to `RankFamF*`, `RankReads.lean`, `RankInvSpec.lean`, `RankKey.lean`, `RankOcc.lean`, `RankSpec.lean`, `Progress*.lean`, `ReadsSupExists.lean`, `AnswerExtend.lean`, `AnswerAssign.lean`, `AnswerFinal.lean`, `AnswerExists.lean` | `answerExists_final`: for an accepted request there is an answer for the swept places with at most as many entries as the bound, each swept or read later. The answer is built from an order on places (reads nothing; rank; request keys below the instance path; layer) that is well founded and transitive and under which every rule reads only lower places, from the existence of a step for every framed place, and from an invariant on ranks of thunks, instances and frames that every step preserves |
| `PrimitiveSound.lean`, `PrimitiveDefined.lean` (additions) | `arithmeticDefined`, `roundingDefined`, `comparisonsDefined`, `simpleOperatorsDefined`, `approximateIsDefined`, `orderingIsTotalPreorder`, `primitiveRequirements`, `primitiveRanges`: the primitive contract for every primitive |
| `Determinism.lean` (addition) | `explainAgrees`, `explainOutcomes`: an explanation agrees with `eval` and `sweep` on every place they share |
| `Order.lean`, `Dimension.lean`, `EvidenceOfPlan.lean` | the order of definitions and of measures found from the applications (`dnum`, `mnum`: a finite acyclic relation has a numbering that decreases along it; `dim` with the fuel of the number of measures is the dimension), and that the evidence of the plan agrees with the annotations and its sites are right (`Site.unique`, `Evidence.ofPlan_sitesRight`, `Setup.agrees`) |
| `Units.lean`, `Units2.lean` | theorem 6: `amountOverUnit` (an amount `n` of a unit divided by that unit is `n`), `dimensionsAdd`, `amountsOfOneMeasure`, `stepsOfOneMeasure`, `unitProducts`, `suppliedProducts`, `tablesLinked`, `derivedTablesLinked`, `unitSizes`; `amountsOfTheirMeasure`, `rangesOfOneMeasure`, `membersOfOneMeasure`, `sumsOfOneMeasure`, `sortsOfOneMeasure`, `keyedOfOneMeasure`, `lookupsOfOneMeasure`, `suppliedAmounts`, `suppliedSizes` |
| `Bound.lean`, `BoundFrames.lean`, `BoundNodes.lean`, `BoundCover*.lean`, `BoundInstances*.lean`, `BoundTotals*.lean`, `BoundAssemble*.lean` | `answerWithinBound`: an answer for an accepted request in which every entry is swept or read later has at most `Program.bound` entries (frames of a scope by the lengths, a list operator's body with the total of its operand and the frames of the scope around it, the instances made by the root, applications and twice the request rows, the size places of units). The query operations also use the planner’s separate room check |
| `Proofs/TypeSound/Main5.lean` | `typeSoundness`: a place of a swept answer has a frame well typed for a scope with an occurrence of its expression; its outcome has every type of that expression there, within its length; and an expression other than the size of a unit has a type (theorem 1) |
| `Proofs/SourcesStated.lean`, `Proofs/SourcesStatedRaised.lean` | `sourcesTidy`: the sources of a violation have no duplicates and are in the order of first read; `raisedOnce`: a source raised at a place is raised once |
| `Proofs/PrimitiveSoundAll.lean` | `primitiveSoundAll`: primitive soundness for every operand that `Op.apply` accepts |
| `Proofs/TypeSound/LengthSound.lean` | `lengthSoundness`: in every answer of a setup, swept or not, a place with a well-typed frame, an occurrence and a typed expression has an outcome of that type within its length (theorem 1, last sentence) |
| `Explains.lean` | `explains`: the reads of a place and its outcome are determined by the outcomes of the places it reads |
| `PrimitiveSound.lean` | `primitiveSound`, `exactArithmetic`, `approximateIsDefined`, `primitiveFlat`: a primitive applied to operands of the types its operator admits gives a value of the type the table gives, or a violation; the exact arithmetic and the approximate functions are those of `Op.apply` and `approximate`; a primitive returns a boolean, a number, a text or an amount |
| `RangeOrder.lean` | `rangeOrder`: every range that a swept answer holds has its ends in order (for the places of `SweepLaw`; of a bare `IsAnswer` it is false) |
| `ListKeys.lean` | `listKeys`, `listKeys_eval`: a keyed table has distinct rows and no empty key part, an `index` holds the rows of its elements in order with their keys, a `lookup` gives the row whose key matches (for swept or evaluated answers) |
| `Stability.lean`, `FramesSited.lean` | `stability` (`FramesSited.lean`): under extension a value stays, and a violation whose sources are all final keeps them (for the swept answers of a setup and its extension); `framesSited`: the instance of every frame of a swept answer sits at the site of its path |
| `Proofs/Reports` | `failsComplete`, `reportsComplete_of`: a program is planned exactly when no spot has a report; `reportsExact`: every kind of premise that fails at a spot is reported there, with its reason and path; `reportsPrimary`: a report is secondary exactly when a premise of another kind fails at its node. `Lemma.Link.reports_capacity` (`Proofs/Reasons/AssembleCapacity.lean`): the reports fit the Rust |

## Level 1: the Rust and the generated Lean

| Directory | Proves |
|---|---|
| `Proofs/Math` | the link of `engine/src/core/math`: exact rationals and the approximate functions equal `Primitives.lean` |
| `Proofs/Primitives` | `primitives::apply` is `Op.apply` |
| `Proofs/Heap`, `Proofs/Encode` | the heap and the tables are well formed and hash-consed; `Ctx::new`, `intake` and the encoding of programs and requests |
| `Proofs/Plan` | `plan`: scope, typing (principal types), measures, ranking, lengths, bound, sizes and the reports |
| `Proofs/Steps`, `Proofs/Apply`, `Proofs/F1` | the rule of every family of places |
| `Proofs/Machine` | `eval`, `sweep`, `total` and `explain` laws, termination and heap accounting |
| `Proofs/Query`, `Proofs/Room` | Query and must machines, graph construction, planner admission and run bounds |
| `Proofs/Theorems.lean`, `Proofs/Axioms.lean` | the assembly and its axioms |

## Resource guarantees

The [heapBytes theorem](lean/Proofs/Theorems.lean) lists byte bounds for evaluation, sweep, total, explanation, the specified machine and step states, and preparation. The query refinements check planner charges, vector lengths and index arithmetic in the translated model. The scope of each byte bound is given by its own statement. None of these guarantees that the host has enough free memory.

The [query byte theorems](lean/Proofs/Theorems.lean) cover specific states of the translated operations.

- `queryBytes` follows both closure results, their worlds and the heap. The [global read proofs](lean/Proofs/Machine/BytesGlobalReads.lean) cover ordered visits and retries in both Pending and Reaches, including the inherited world, walk buffers, unit span tests and memo copies. The [index histories](lean/Proofs/Machine/BytesGlobalMemo.lean) bound retained capacity on memo hits across both passes and on rows discarded when a member lookup stops. The [child allocation proofs](lean/Proofs/Machine/BytesGlobalWalk.lean) cover partially built child lists, forced pairs and nested read copies through suspension and retry.
- The same theorem covers the [Needed, Reach and Known builders](lean/Proofs/Machine/BytesGraphBuild.lean), their indexes, [pruning buffers and returned graph vectors](lean/Proofs/Machine/BytesGraphFinish.lean). It also covers the Reach graph retained during Known construction and the flags used to check supplied keys. Both graph passes include [site traversal buffers](lean/Proofs/Machine/BytesGraphSites.lean) and [row paths](lean/Proofs/Machine/BytesGraphRows.lean). The row buffer counts repeated IDs even when they share one interned path. Both passes also cover [unit indexes, sparse and dense vectors](lean/Proofs/Machine/BytesGraphUnits.lean) and [wide dimension buffers](lean/Proofs/Machine/BytesGraphWide.lean), including when the span test rejects the units. The [Hermite normal form proof](lean/Proofs/Machine/BytesHnfMember.lean) covers the span test’s pivot and row buffers, including [temporary arithmetic](lean/Proofs/Machine/BytesHnfArithmetic.lean) and [division scratch space](lean/Proofs/Machine/BytesNaturalDivision.lean).
- `mustBytes` tracks [the accepting traversal](lean/Proofs/Machine/BytesMust.lean) from world creation through retries to the final lookup. It bounds the returned heap and world, retained indexes, stored records and their copies. The finite result takes its keys from the copied set. The all-keys result needs no key buffer. The proof also covers [intermediate key sets](lean/Proofs/Machine/BytesMustSets.lean) and [projection buffers](lean/Proofs/Machine/BytesMustVectors.lean), including results discarded when a computation suspends.
- `queryStateBytes` covers the base heap, total memo and selected intermediate buffers. Search and step bounds apply at states satisfying the stated loop and accounting invariants.

The [vector model](lean/Specification/Link/Functions.lean) bounds each allocation against the 64-bit signed byte limit using element sizes and a growth allowance. Retained capacity can require a bound on earlier lengths even after a vector shrinks. Layout and growth assumptions are external to the translation.

Both query passes track canonical child calls. The [canonicalization and materialization bounds](lean/Proofs/Machine/BytesPrivateCanon.lean) include renaming, swaps and traversal buffers under the internal ledger invariants. Both query passes retain [private `ensure` calls](lean/Proofs/Machine/BytesEnsure.lean) through launch, ordinary visits, suspensions and retries. The proofs cover stack reordering and active request buffers. The [index histories](lean/Proofs/Machine/BytesEnsureHistory.lean) track the class table, reached table and renamer memo from creation through nested calls. Reaches inherits all three histories from Pending. Both passes also track [record creation and replacement](lean/Proofs/Machine/BytesPassHistory.lean) for every occupied slot, including unfinished records. Stored sources and fresh copies have separate allocation histories. Both operations track [shared read buffers](lean/Proofs/Machine/BytesComputeReads.lean), including copies and partial results discarded on suspension.

Each [closure pass](lean/Proofs/Machine/BytesPassHistory.lean) starts with fresh machine vectors. The proof bounds retained work capacity, route and path buffers, intermediate copies and edge insertions, including duplicates. Both operations track [direct search and projection buffers](lean/Proofs/Machine/BytesOperator.lean) on success, suspension and retry. The [raw read bound](lean/Proofs/Query/SearchLaunch.lean) counts duplicates before filtering, even when the depth check rejects an outcome. A separate bound covers distinct reads retained by the accumulator. The proofs also cover [strict folds](lean/Proofs/Machine/BytesFold.lean) and direct `and` and `or` calls. List traversal bounds cover `map`, `filter`, `sort`, `find`, `any`, `all`, `sum`, `product`, `first` and `last`. The keyed list proofs cover `unique`, `index` and `lookup`, including partial key scans and suspended calls. Both operations also cover [given rule buffers](lean/Proofs/Machine/BytesGiven.lean) for supplied values and row lists, including results discarded on suspension. The proofs for the [other five rule stages](lean/Proofs/Query/ComputeReads.lean) cover partial results on suspension, including buffers later discarded on retry.

The [concrete step proofs](lean/Proofs/Machine/BytesRawStep.lean) cover partial read buffers discarded when strict operands, lookups, choices, units and list operations request a dependency. They count repeated operand positions even if the accumulator keeps only one read. For [supplied values](lean/Proofs/Machine/BytesRawGiven.lean), the proofs cover completed list items and range endpoints discarded when a later read suspends. They also cover nested path prefixes, amount factors and partial size reads across retries.

[Unit shape checks](lean/Proofs/Machine/BytesShapeUnits.lean) cover each attempted path, including failed lookups before a value is read. The [dimension proofs](lean/Proofs/Machine/BytesDimension.lean) bound each intermediate sum and replacement buffer, even when later factors cancel earlier terms.

For strict operations, the [source collection proof](lean/Proofs/Machine/BytesSources.lean) tracks every insertion attempt and bounds the retained vector by the number of distinct violation sources. The proofs also cover missing and ill-shaped inputs, [primitive operands and fault payloads](lean/Proofs/Machine/BytesPrimitive.lean), and stated requirements.

The [heap interning proof](lean/Proofs/Machine/BytesHeapVisit.lean) covers reuse of existing entries and the chunk and nested type copies made on insertion. It bounds old and replacement buffers separately during growth and index rebuilds.

For [keyed results](lean/Proofs/Machine/BytesKeyOut.lean), the proofs cover conflict detection, range sorting, table registration and requirement copies. [Source deduplication](lean/Proofs/Machine/BytesSources.lean) processes every occurrence and keeps the first occurrence of each source in order. [Lookup matching](lean/Proofs/Machine/BytesLookupOut.lean) covers scalar copies, point and range probes, and numeric comparisons. The [decision scans](lean/Proofs/Machine/BytesSuffix.lean) bound flags by the prefix actually examined.

Both operations rebuild planning data to calculate their [depth limit](lean/Proofs/Machine/BytesPlanShared.lean). The proof bounds the occurrence, frame and scope vectors used in that calculation. The evaluator proofs also cover [application arguments](lean/Proofs/Machine/BytesApplication.lean), [list results](lean/Proofs/Machine/BytesElementOutput.lean), sorting and [operand copies during folds](lean/Proofs/Machine/BytesFoldCopies.lean). The [primitive operation proofs](lean/Proofs/Machine/BytesPrimitiveApply.lean) cover result and dimension buffers, including intermediate growth before cancellation.

The [exact arithmetic proofs](lean/Proofs/Machine/BytesExactDispatch.lean) cover temporary integer and rational buffers, including products before fraction reduction. The [approximation proofs](lean/Proofs/Machine/BytesApproximateDispatch.lean) cover intermediate arithmetic for roots, powers, trigonometric functions, logarithms and exponentials. The [heap write proofs](lean/Proofs/Machine/BytesStoreRun.lean) use the final heap bound to check earlier writes, including temporary frames during list operations. These proofs include [keyed element loops](lean/Proofs/Machine/BytesWorldElements.lean), member frames and [shape violations for supplied values](lean/Proofs/Machine/BytesSupplied.lean). They also cover [instance and path construction](lean/Proofs/Machine/BytesPathStores.lean) and [renaming](lean/Proofs/Machine/BytesBuildStores.lean).

The coverage review accounted for 284 groups of direct vector operations and 200 selected caller and helper pairs in the generated query and must code. The review checked the inventory against the generated call graph. Lean proves the individual bounds under the 64-bit layout and vector growth assumptions. Inventory completeness and total simultaneous memory use are outside the theorems.

## Trusted without proof

Charon, Aeneas, the Rust compiler and Lean's kernel. Running out of memory beyond what the bounds of `Representable` count is outside every theorem. `Specification` is read by people: it is the statement.

## Decisions

Decisions about the front end, the Rust, or no Lean definition. The decisions about a Lean definition are in its docstring.

- The IR comes first: it is designed from the semantics. The surface language is sugar over it, and sugar limits what may be written (`SUGAR.md`).
- Complete type soundness, always and everywhere. No guarantee becomes weaker unless the user decides it.
- The IR has no date and no time. The front end lowers a date to an instant, an amount of a measure of the duration; a time to a standing; and an offset to a number of minutes. Every check on them is an expression. The origin, the range of a date, the calendar and offsets are the front end's.
- Every date of a computation is data: a member with a `given`, supplied by the request or bound by an application. Several definitions read one date through an application that binds the member of each to the same expression. Evaluation reads no system time.
- Version selection is deferred to the front end. Tables of a measure with its own dimension must satisfy `Program.Linked`, including across versions.
- Name resolution is complete before the IR. The IR names every unit in full; a shorter name is a shorthand of the front end. That a shorthand names the right unit is proven of the front end, in work of its own.
- The count, the least, the greatest and the average of a list are no IR expressions: the front end writes them with `sum`, `sort`, `first` and `choose`. An amount written with a unit is the number times `unit(…)`, and the number of a unit in an amount is the amount divided by `unit(…)`.
- A check of a value, such as a minimum, is no part of `given`: it is an expression of another member that reads the member with the `given`. That every read goes through the check is the front end's responsibility (`SUGAR.md`).
- The IR is a checked format: the front end writes every annotation, and the static semantics only checks them. The front end must decide the measures of the program, the tables of each definition, the `about` of every member and the goals; the declared type of every member; the definition set of every projection; the ranking and the lengths; the application names, and so the request keys; the definition of the instance at every site, and the application that every name stands for; the full name of every unit; the date types, the calendar and every check on dates; the lowering of every surface construct, the static checks that are not part of the IR, the request errors, the delivery of the caller's keys, and the responses.
- A front-end check never replaces an IR rule: a program the front end emits is accepted or rejected by the IR alone (`Planned`).
- The semantic `Entry` includes the ordered reads. The Rust memo stores places and outcomes and reconstructs reads on demand. `explain` gives the answer for one place with its trace (`ExplainLaw`). An explanation is given when it is asked for, and the front end presents it in surface terms.
- Exact rationals are retained within the arithmetic limit. For an irrational result the primitive decides the nearest multiple of `10^-28` or reports insufficient precision under the conditions of [Faithful](lean/Specification/Ir/Primitives.lean). Returning a stored number adds no rounding.
