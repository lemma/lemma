# Verified Lemma Core: state of the proofs

Lean proves [`answering`](lean/Proofs/Theorems.lean) for the extracted Rust Core on both
32-bit and 64-bit targets. The [contract](lean/Specification/Ir/Answering.lean) covers the answers
and the index checks of planning, preparation and execution. This includes the 32-bit index
width used by WebAssembly. The direct contract assumes the host grants allocations. The checked
entry points have separate proofs for allocators whose decisions can
depend on the entire sequence of earlier requests.

## Admission and runtime boundary

The public theorems quantify over data related to a Lean program and request.
Structural validation is proven for arbitrary programs and annotations. The step from the
serialized bytes to these Rust values is not proven.

* [Planning](lean/Specification/Link/Static.lean) accepts a table before unit-size
  expressions are interned. [Preparation](lean/Proofs/Encode/New.lean) establishes
  `SizeNodesRust` for the execution context. Shared annotation IDs are permitted.
  The size bound counts expanded occurrences at declarations, including repeated
  references to a single child. Disjoint trees are a property of the proof encoder.
* [Structural admission](lean/Specification/Link/Admission.lean) requires preservation
  of nodes, definitions and evidence, a valid rebuilt index, and a representable
  program and annotations satisfying `PlanRep`. The [runtime adapter](../src/runtime/representation.rs)
  invokes the [extracted validator](../src/core/plan/admission.rs). The
  [admission bridge](lean/Proofs/Admission/Bridge.lean) also uses the initial
  planner count, which establishes machine room before either verdict.
  The expression scan checks earlier children, duplicate IDs and the rebuilt
  index. [Expression identity](lean/Proofs/Admission/Identity.lean) covers every
  constructor. The [rational check](lean/Proofs/Admission/Limbs.lean) assumes the
  allocator implements fresh four-byte limb buffers at each call and permits
  refusal. The [evidence scan](lean/Proofs/Admission/ProgramScan.lean) proves
  target coverage, valid root indices and the expanded tree count for shared
  annotations, given the program representation.
  [Node decoding](lean/Proofs/Admission/DecodeNode.lean) gives each indexed
  node a named and counted expression. The [declaration checks](lean/Proofs/Admission/DeclarationEntry.lean)
  establish the table and row totals, the expression allowance and successful
  dimension checks.
  [Root references](lean/Proofs/Admission/References.lean) and
  [distinct unit coverage](lean/Proofs/Admission/UnitAllowance.lean)
  connect declarations to the stored expressions and synthetic size nodes.
  [Dimension conversion](lean/Proofs/Admission/Dimensions.lean) proves that a
  successful check yields exponents that fit signed 64-bit integers.
  [Structural validation returns](lean/Proofs/Admission/Verdict.lean) for every
  program and every annotations (`validation_returns`). A verdict accepts exactly the artifacts that are `Valid`
  (`validation_accepts`). [`Artifact.Valid`](lean/Specification/Ir/Artifact.lean)
  states the data format on the stored tables, without Rust types. A rejection
  names a defect that the artifact has (`Defect.Holds`). The hash index is no
  part of the artifact: validation builds it again. A stop is a request that the
  machine does not pass, and a refusal is a call of `grow` that the host answers
  with `false` (`validation_refused`). These theorems assume the host contract
  `ValidationHost`. On 32 bits they also assume that a program with fewer than
  4,294,967,296 measures has at most `measuresRoom` of them, because `bit_length`
  multiplies a count of limbs by 32 without a check. On 64 bits that is a theorem
  (`validation_returns_wide`).
  `validated_verdict` derives the full structural relation from successful
  validation and either planner verdict. It assumes `KeepsCells` and
  `AdmissionHost`, which require storage to preserve contents and each call
  to begin with a valid allocation history under the planner's layout model.
  Deserialization, the adapter's implementation of the host contracts and
  the mapping of validation errors to messages remain outside these theorems.
* [Runtime](lean/Proofs/Runtime.lean) proves properties of Core calls given their
  representation, heap and room premises. The host adapters in
  [input.rs](../src/runtime/input.rs), [rows.rs](../src/runtime/rows.rs) and
  [storage.rs](../src/runtime/storage.rs) are outside extraction. The shipped host
  ([allocation.rs](../src/allocation.rs)) reports the length of a vector as its capacity,
  so that its answers are the ones the host contracts describe. That the Lean model of
  the host is `allocation.rs` is read, not proven. The runtime
  must supply `CtxRep`, `WfCtx`, `InitialHeap` and request representability.
  The eager `evaluate_reserved` theorem does not prove the Engine's deferred
  sequence of root creation, individual reads, memo hits and repeated
  `run_roots` calls. The orchestration of that sequence is trusted.
  [Session](lean/Proofs/Session.lean) proves that every finite sequence of
  returned calls of `try_frame`, `run_roots`, `try_family_places`, `try_total`,
  `try_explain`, `try_query` and `try_required`, each on the heap and the memo that
  the call before leaves, keeps the invariant `ResponseInv`, which gives the
  next call the heap and memo premises of its theorem (`Session.holds`, and
  `admitted_session` from an admitted evaluation of the roots); the adapter
  that makes these calls and builds their inputs stays trusted, with the host
  and its history at each call, the places and instances that it passes, and
  the state that it keeps after a call that stops.
* [Nested units](../src/runtime/unit_paths.rs) can use a separate total memo
  for root dependency requests. A path through supplied rows can use the
  root's positive literal size when both sites have the same definition.
  The runtime accepts a query using that memo only if Core's graph matcher
  finds every consulted list key in the known graph. Otherwise it queries
  the original request. Evaluation and explanations use the supplied paths.
  The Lean theorems apply to each Core call under its own request premises.
  Equivalence of the runtime's two request representations is outside extraction.

The full `cargo run -p xtask -- verified` gate passed on 25 December 2026,
including graph pruning, the public query output and veto inspection.
The fresh extraction matched the sources used for the integrated build.
Lake completed 12,057 jobs. All 3,710 named [axiom reports](lean/Proofs/Axioms.lean)
were present. The separate [declaration audit](../../xtask/src/check_axioms.lean)
checked 88,151 theorem and axiom declarations in the specification and proofs.
Only `propext`, `Classical.choice` and `Quot.sound` were used. Lean's kernel
replayed the full import of Generated, Specification and Proofs with
`leanchecker --fresh`. These checks apply to the stated theorems under
their hypotheses, including the host contracts above.

Local precommit can reuse a [previously successful full run](../../xtask/README.md#local-core-verification)
when the verification inputs and generated Lean match. [CI](../../xtask/README.md#github-actions)
compares the verification inputs and toolchain pins with the reviewed
[fingerprint](core.sha256). A missing or mismatched fingerprint triggers
full verification. A match establishes input equality and relies on maintainer
review of the recorded result. To check the proofs independently, run
`cargo run --locked -p xtask -- verified --fresh` in the Nix shell.

### Mandatory inputs and allocation

The [checked entry](lean/Proofs/Query/RequiredEntryHost.lean) connects a place
in the total memo to the empty accepting world and its solver. Given the
stated layout, storage and work bounds, `RequiredHost.public_required` and
`WorldEnded.required_answer` give the mandatory keys or an allocation the
host refused after the preceding grants. The returned keys satisfy
`RequiredGood`, which uses [`Required`](lean/Specification/Ir/ConditionalQuery.lean). [The public dependency laws](lean/Proofs/Query/PublicLaws.lean)
place the returned keys between the accepting set and semantic necessity.
They prove coverage, shrinking, irrelevance and the empty-graph guarantee
for the returned graphs. [Completeness](lean/Proofs/Veto/PublicInputs.lean) applies to the structural fragment. The runtime's `required_on`
passes the same host through total evaluation and this Core call.
[Pending selection](lean/Proofs/Query/PendingComplete.lean) has a separate
closure proof.

[Graph initialization](lean/Proofs/Query/GraphStart.lean) and
[graph writes](lean/Proofs/Query/GraphWrites.lean) cover the pattern and
edge indexes, their vectors and the set of terminal nodes. The focused
checks use the translated builder operations. Under the stated slot and
layout bounds, the operations retain earlier grants on refusal and agree
with the ordinary builder on success. A repeated edge uses no new vector
slot. [Path insertion](lean/Proofs/Query/GraphChainHost.lean) connects
root registration, ascent to a known prefix, descent, the terminal and
the final edge for a nonempty key. This uses a bound on occupied path
entries, since graph node identifiers can differ from insertion positions.
[Pruning](lean/Proofs/Query/GraphPruneHost.lean) passed focused extraction
and Lean checks. Under its host and room hypotheses each refusal retains
earlier grants, including a forward write before a refused reverse write.
Successful pruning preserves the keys and the size bound.
[Open graph construction](lean/Proofs/Query/OpenGraphHost.lean) connects
this proof to the Pending scan. With the stated room, layout and host
premises, the checked call preserves the caller's history and either agrees
with the ordinary result or records a real refusal. The proof passed focused
checks. [Known entries](lean/Proofs/Query/KnownEntriesHost.lean) cover
the supplied-key intersection with Reach. The proof includes cache hits,
distinct path counts and refusals between path registration and storage of
the reached set. [Row keys](lean/Proofs/Query/RowKeysHost.lean) connects
the checked traversal of a supplied value to the row coverage proof under
the path, slot layout and request cost bounds. This includes earlier
grants on a refusal between range endpoints or after prefix registration.
[Consultation](lean/Proofs/Query/ConsultHost.lean) connects the shape
check, supplied rows, fallback choices and unit discovery for one member.
[The visit loop](lean/Proofs/Query/GivensHost.lean) carries the history
through every member, including repeated consultations. The direct
[site walk](lean/Proofs/Query/SiteWalkLang.lean) preserves the graph
language. [Reach and Known](lean/Proofs/Query/KnownGraphHost.lean) carry
the same host through the site walk, key spelling and final pruning.
The [checked public query](lean/Proofs/Query/PublicQueryHost.lean) starts
from a represented memo entry. Under its host, layout, work and storage
hypotheses, the two closures and both output graphs preserve the caller’s
allocation history. The result satisfies `QueryGood` or identifies the
first refused allocation after the successful prefix. The runtime passes
its total evaluation host into this call. The proof starts at Core entry
and assumes the runtime supplied a valid memo and host. The end-to-end entry derives that memo from intake.

[Checked evaluation](lean/Proofs/Bounds/CheckedAnswer.lean) connects intake,
root evaluation and dependency preparation. The continuation uses the
actual host and history at the end of root evaluation. Both byte tests
use the input heap. [The grant theorem](lean/Proofs/Bounds/CheckedGrants.lean)
proves that when the host grants requests extending this prefix and the
per-operation layouts fit, total evaluation, query, required and explanation
return their specified results. It makes no assumption about decisions
on unrelated histories. `CheckedFrom.granted_passed` asks for these grants
only at histories that passed and for sizes that the machine can lay out;
`CheckedFrom.granted` follows from it. Neither premise names the requests
of the run: the stops of `CheckedFrom` name a history and a size, not the
call that asks for it. The general runtime wrappers for a caller-supplied
stack history use `StackTotalStorage`. Its constructor accepts the original
visit and resumption laws. Evaluation from intake derives the live state
directly.

[Widening storage](lean/Proofs/Bounds/WideStorageRun.lean) charges both
outcomes of every scheduled decision, including tests skipped on hits or
early exits. For P widening places and E possible memo entries, there
are at most P × (E + 2) tests. Each restriction and exclusion pass sends
at most one notification per registered reverse edge. This is a bound
on those operations and on individual buffers, not on process memory
or elapsed time.

### Veto inspection

The [outcome rule](lean/Proofs/Veto.lean) has a single read in the
[translated evaluator](lean/Proofs/Steps/StepVeto.lean). A value gives false. A violation with only final
sources gives true. Any missing source preserves the whole violation, in order.
[Stability](lean/Proofs/QueryVeto.lean) holds for inspection of shared swept
and total entries. The [guard proof](lean/Proofs/VetoRecovery.lean) locates
the primary outcome and guard in order in evaluations and explanations.
Only a settled guard reads the selected branch. A successful alternative
can therefore retain the primary failure in its trace while returning a value.

[Theorem 10](lean/Proofs/FinalIsFinal.lean) admits one additional case.
An explicit inspection reads an entirely final violation and returns true.
A mixed failure retains every source. The [provenance rule](lean/Specification/Ir/Theorems.lean)
accounts for this decision without attaching an active failure to a Boolean.
[Programs without inspection](lean/Proofs/VetoConservative.lean) satisfy
the propagation rule with just the Boolean junction exceptions. No place
in an evaluation, sweep or total answer can require inspection storage.

[Semantic demand](lean/Proofs/VetoDemand.lean) includes keys that can settle
a failure, even when they cannot produce an operand value. The proof uses
stability across intermediate requests. [Abstract records](lean/Proofs/VetoWitnesses.lean)
distinguish possible true, false and unresolved comparisons.

[Public demand](lean/Proofs/Veto/PublicDemand.lean) distinguishes the
product of a discontinued price and an open quantity from the inspection
of that product. Only the inspection requires quantity to settle its result.
The base accepting analysis gives an empty mandatory set. The
[inspection scan](lean/Proofs/Query/InspectionScan.lean) gives exactly the
refined set at an inspection root and the semantic set on inspection trees.
All its operands are earlier memo entries. The number of outstanding marks
plus distinct keys never exceeds the memo length. [ReportedRequired](lean/Specification/Ir/InspectionScan.lean)
selects that set for a direct inspection and its Boolean negation, and
the accepting result elsewhere. This describes the inspection step. The full
mandatory analysis also combines independent deductions about repeated
guards. At a direct inspection root the dedicated scan suffices. [ReportedRequired.negated](lean/Proofs/Query/InspectionReported.lean)
proves that both polarities have the same mandatory keys.
[Public completeness](lean/Proofs/Veto/PublicDemand.lean) covers positive
and negative roots independently. On scalar inspection trees, both report
all input leaves as `required` and exactly the unsupplied leaves as `open`.
[Frame closure](lean/Proofs/Query/InspectionBound.lean) bounds the charged
prefix by the number of places already counted by the accepting world.
[Checked inspection](lean/Proofs/Query/InspectionChecked.lean) requires
a fresh Boolean vector layout for the memo prefix. It preserves the
prior history on success and locates the denied growth on refusal under
the host and space hypotheses. The full build and the kernel replay cover
the direct and the checked dispatcher proofs.
Ordered evaluation sources and explanations are unchanged.

The [Rust source loop](lean/Proofs/Steps/Veto.lean) visits at most one entry
per source and makes one final check. An operand absent from the memo suspends
without requesting storage. A hit can require one retained read, a Boolean
cell and its index. [The allocation proof](lean/Proofs/ExecutionVeto.lean)
assumes the observed capacities, layout and index room. It covers the first
refused request and success with grants on both widths. An unresolved comparison
reuses the original violation id. [Explanation replay](lean/Proofs/ExecutionVetoStep.lean)
on a larger heap and an extended memo returns the same physical result id.
It can request space for the read alone, even when no new cell would fit.

[Checked dispatch](lean/Proofs/Machine/WorkStack.lean) agrees with ordinary
execution on the result, retained read, cursor and heap. Its growth events
extend the same host history as stack and memo writes. The inspection
layout premise applies only to answers reaching an inspection.
[Trace reachability](lean/Proofs/VetoTrace.lean) characterises the entries
of an evaluation and of an explanation by actual read paths. A recovery
branch adds its alternative only on a settled veto. A second requested
root can independently reach that alternative. The public answering and
runtime theorems build with inspection, including the 32-bit case. The
query covers relevant inputs. Explanations retain all ordered sources,
including the missing input in a mixed violation.

## Theorem 0: `answering`

`answering : Answering (rustFunctions rustWorks) rustWorks`

It is composed by `answering_of_refines` (proven) from these parts:

| Part | What it says | State |
|---|---|---|
| `Encode.newRefines` | the Rust builds its context from a request | proven |
| `planRefines` | `plan` accepts exactly the accepted programs and reports the others, each report once, in the order `Report.Before` | proven |
| `listsRefines` | the list check finds no list exactly when no list is missing, and the list it finds is the first missing list of the search (`Program.firstMissingList`) | proven (`Proofs/ListsRefines.lean`) |
| `Encode.intakeRefines` | `intake` takes exactly the requests of the plan, or stops for the work of the request; it takes the empty request when preparation fits (`intake_empty`), always on 64 bits (`intake_empty64`) | proven |
| `machineOfStep` | `eval`, `sweep`, `total` and `explain` return the answers of their laws, or stop for the work of the answer | proven (step 4) |
| `stepRefines`, `stepCursor_proof` | the rule of every place | proven |
| `queryCorrect`, `requiredCorrect` | the graphs spell `Open` and `Known`, the edges and the ends of both graphs are between their nodes, the open graph has no end exactly when it spells no key, and the mandatory keys spell `Required` in ascending order, or the call stops for lack of index space | proven (`Proofs/Query/Contracts.lean`, `Proofs/Query/RequiredPublic.lean`) |
| `queryWork`, `requiredWork` | `query` and `required` do not stop when the machine has the indices of their work, `queryCost` and `requiredCost` | proven (2026-12-20, `Proofs/Query/QueryWork.lean`, `Proofs/Query/RequiredWork.lean`) |
| `Encode.encodeExists` | every representable request has Rust data | proven |
| `faithful_δRust` | the working precision is faithful | proven |
| `determinism` | two answers agree | proven |
| `answersExist` | every request of a plan has an answer of each law | proven |

## The order of the results

| Result | Order that is stated |
|---|---|
| Sources of a violation | the list is part of the outcome (`Outcome.violation`), and an outcome is one value (`determinism`) |
| Reports of `plan` | `Report.Before` ([`Specification/Ir/Reports.lean`](lean/Specification/Ir/Reports.lean)): by the spot in the order of `Program.spots`, then scope, typing, ranking, then by clause, row, path and reason |
| Missing list | the list check names one list, `Program.firstMissingList` ([`Specification/Ir/MissingList.lean`](lean/Specification/Ir/MissingList.lean)): the root, then the definitions that have a site by index, their steps in the order of `Program.siteSteps`, and the members in their order |
| Steps of an explanation | the order of the memo of the call. The order of the memo is stated only as far as a place comes after its reads |
| Keys of `required` | ascending by their paths at every place (`Key.Before`, [`Specification/Ir/RequiredOrder.lean`](lean/Specification/Ir/RequiredOrder.lean)): segment by segment from the root, labels before applications before positions, then by number, and a key before its extensions. The order is strict, so with the keys it determines the list ([`required_list_unique`](lean/Proofs/Query/RequiredOrder.lean)). It is part of `RequiredCorrect` and of `Answering` |
| Edges and ends of the graphs of `query` | no meaning: each graph is a set of keys, and the theorems say which keys it spells (`QueryGood`). `Needed::paths`, which lists them, is outside the extraction |

## When a run completes

For `total`, every call returns the specified result or a stop, for every admitted program and
every request at every size: [`Lemma.Unbounded.total_ends`](lean/Proofs/Unbounded/Total.lean) for
the direct call and `Lemma.Unbounded.tryTotal_ends` for the checked call under the contract of its
host. Neither has a premise on the work of the answer. A stop of the direct call is for the
indices, and [`Lemma.Unbounded.total_found`](lean/Proofs/Unbounded/TotalRunFound.lean) names the
length that the run holds and that exceeds its bound. A refusal of the checked call is of an
allocation below half of the address space that the machine denies at a history that extends the
history of the call. [`Lemma.Unbounded.tryTotal_cause`](lean/Proofs/Unbounded/TotalChecked.lean)
names the stage of the checked call that stops, with the failed event or the length. The clause of
`checkedTotal` itself names no cause for an Index or Layout stop
(`Lemma.Unbounded.totalClause_index`, `totalClause_layout`).

For `explain`, the same holds of the direct and of the checked call on the memo of an answer and a
place with an entry: `Lemma.Unbounded.explain_ends` and `try_explain_ends`
([`Proofs/Unbounded/Explain.lean`](lean/Proofs/Unbounded/Explain.lean)). `admitted_explain` states
it after a root evaluation of an admitted request.

The direct `query` and `required` return the specified graphs or keys, or a stop for the indices, also
without a premise on the work of the call: `queryCorrect_holds`
([`Proofs/Query/Contracts.lean`](lean/Proofs/Query/Contracts.lean)) and `requiredCorrect_holds`
([`Proofs/Query/RequiredPublic.lean`](lean/Proofs/Query/RequiredPublic.lean)).

The checked `try_query` and `try_required` return at every size as well:
`Lemma.Unbounded.try_query_ends` and `try_required_ends`
([`Proofs/Unbounded/Query.lean`](lean/Proofs/Unbounded/Query.lean)). The host contracts are their
premises (`QueryHost`); there is no premise on the work, the cells or the bytes of a buffer. The
call gives the specified graphs or keys, or it stops. A stop for the indices leaves the host live and
occurs only when the machine word does not hold 64 times the cells of the heap with `queryCost` or
`requiredCost`. A stop for a layout is an allocation of the call of at least half of the address space.
A stop for a refusal is an allocation below that size which the machine denied, and a call of
`grow` that the host answers with `false` (`try_query_refused_call`, `try_required_refused_call`).
The proof ([`Proofs/Simulation`](lean/Proofs/Simulation)) relates the checked and the direct run of
the same generic functions, function by function.

For inputs within each call's contract, the call returns the specified result or stops for lack
of index space. If the work of the call is `w`, the result is guaranteed when `64 * w < 2^bits`.
A larger bound alone does not imply a stop.

- Planning and the list check use [`planWork`](lean/Specification/Ir/Representable.lean).
  It counts program items and the annotations at their uses. On 64 bits the full data format fits
  (`planWork_room64`, `plan_returns64`).
- Intake takes the larger of `planWork` and `requestWork`. Evaluation, sweep, total and explanation
  take the larger of `planWork` and `answerWork`. The two stages reuse the index space.
  [`preparation_room64`](lean/Proofs/Theorems.lean) proves that the resulting 64-bit criteria
  are equivalent to checking request or answer work alone.
- Query and required charge the work of the total answer they inherit, plus `queryCost` or `requiredCost`.
  The planner does not occupy space in that heap.

### Allocation failure

[`reserve_decision`, `try_supply_decision` and the stack proofs](lean/Proofs/ExecutionGrowth.lean)
identify the first failed event for the checked buffers. A refusal requires a growth that fits the
index and layout bounds and that the host denied. The [checked root evaluator](lean/Proofs/Runtime.lean) covers the
ordered root-place array, pending stack and [memo](lean/Proofs/Memo/Checked.lean) on both widths. The host
reports the current capacity of each vector. Under that contract the evaluator
requests one place per root member, then the initial entries and sixteen index slots, then a new entry
or replacement index only when needed. A failed reservation leaves every published
entry at its original index. A successful first reservation can leave spare capacity
when the second fails.

With root places of at most 16 bytes, pending frames of at most 24 bytes, entries of at most 32 bytes and words of
at most eight bytes, a stop in those operations when evaluation work fits requires
a denied growth. [The history proof](lean/Proofs/Machine/Eval.lean) carries prior
allocation decisions through the checked run, including inspection storage.

[Heap creation](lean/Proofs/ExecutionHeap.lean) checks the empty path cell and
the two initial indexes. For each [path insertion](lean/Proofs/ExecutionPath.lean)
with a valid parent and index room, a hit keeps the same id without a request.
A miss checks storage for the cell and, if required, the replacement index.
Success gives the same heap and id as ordinary interning and preserves replay
of request paths. Refusal leaves the prior heap intact. [Checked intake](lean/Proofs/ExecutionIntake.lean)
starts at the caller's prior events. It checks ancestor steps, path facts and
the lookup index. Acceptance and rejection agree with the intake definition,
including shadowed entries. If every growth fits and the host grants it, intake
returns its decision and the extended history.

[Root reservation](lean/Proofs/ExecutionRoots.lean) uses the number of cells
in the input heap, including unused paths. It checks the instance, its empty
argument header, the member frames and the final index capacity. Reservation
leaves all logical slots unchanged. [Root construction](lean/Proofs/Machine/RootBatch.lean)
fits those reservations and reaches the exact cell and slot counts.

In [the runtime proofs](lean/Proofs/Runtime.lean), `checkedEvaluation`
carries the same host history from intake through reservation to the root,
stack and memo operations. It assumes an input heap of paths and the physical
layout and capacity observations of those buffers.
`checkedEvaluation_returns` proves that all three calls return for admitted
requests when intake has space, the root layout and evaluation work fit and
the host grants the requests. `checkedEvaluation_returns_requests` proves
the same from the grants of the requests that this run makes: the writes of
each action of intake, the reservation of the root cells, and the requests
of the root evaluation (`RunGranted`: stack growth, the writes of each memo
action and of each step). Each request is named by the call of the host that
makes it, at a history that granted calls reach (`IntakeHistory`,
`StackHistory`). These hold for every sequence of such calls, so the premises
cover the requests of each of them, of which this run is one; no decision on
a history that no such sequence reaches, or on a size that no such call asks,
is a premise. `checkedEvaluation_returns` follows from it. The extracted Core function
`try_eval_with_roots` reserves the heap before writing a root. Its
successful return includes the final host, stack and history of granted
requests through the last evaluated root. [The work charge](lean/Proofs/Machine/Work.lean)
adds one per input cell beyond the initial request allowance. It includes
unused paths. For encoded requests [the original bound](lean/Proofs/Machine/RootRoom.lean)
implies both the layout and work conditions.

[Delivery](lean/Proofs/ExecutionDeliveryCalls.lean) composes the extracted
storage operations, path resolution and request binding calls. It proves
the initial path and entry buffer checks, the first invalid path, ordered
bindings, duplicate diagnostics and the first-entry table. Paths can refer
to earlier paths, including aliases. `delivery_granted` rules out a storage
stop when the layouts fit and every request is granted. `checkedInput`
derives the heap and request invariants for `checkedEvaluation` and passes it
the resulting history. The composition models the runtime adapter. The
resolver of individual values and mapping of public names to input indices
are outside this result. The checked step proofs cover evaluation writes
under their storage contracts.

For a root member known to return an instance in the total answer,
[selection](lean/Proofs/Machine/FamilySelect.lean) reads that instance
through both runtime indexes. [Member preparation](lean/Proofs/Machine/FamilyPlaces.lean)
checks the capacity of the cleared root vector and each new frame and
hash slot. It observes the actual capacity, including spare slots.
[The second pass](lean/Proofs/Machine/FamilyResponse.lean) starts at
the first pass's terminal host. With the stated physical observations,
space and grants, it returns an [answer](lean/Specification/Ir/Family.lean)
extending the original memo. Every new entry agrees with the total answer.
Lookup and replay use the selected definition and its own instance.
The selection premise concerns the root outcome and declaration.
The proof does not establish that arbitrary wrapper metadata selects an instance.

[Explanation replay](lean/Proofs/Machine/ExplainResume.lean) starts at
the last root's host state. The proof follows the work stack, visited memo,
inspection and retained indices and reads. It covers spare capacity in
each vector and identifies a failed request in the combined history.
[Output](lean/Proofs/Machine/ExplainChecked.lean) reserves one order
vector, a second only for a merge, and one result vector. Each has one
slot per reached entry. The [permutation proof](lean/Proofs/Machine/ExplainOutput.lean)
allows moving each read list exactly once. Given the layout and work
bounds in [VisitRoom](lean/Proofs/Machine/VisitRoom.lean), words of at
most 8 bytes and entries of at most 56 bytes, granting these requests
returns the entries and ordered reads specified by `ExplainLaw`. The
entries are in the order in which the memo of the call holds them
(`entriesAt_sublist`). The order of the memo itself is not specified
beyond a place coming after its reads.

[Scalar literals](lean/Proofs/Machine/Literals.lean) use the same checked
dispatch. [Payload writes](lean/Proofs/ExecutionWords.lean) reserve a
word range for text or both magnitudes of a large rational. Existing hits
reuse their id. A new range can reuse the tail of a chunk. A fresh range
reserves its header and contents before growing the cell vector and
index. [LiteralLayout](lean/Specification/Ir/LiteralStorage.lean) requires
space below the signed byte limit for 96 bytes per work unit plus one
cell, and for four bytes per word of the larger of 65,536 and the
literal's word bound. This suffices for checked return with grants at
reached literals. The logical answering theorem is unchanged.

[ReferenceLayout](lean/Specification/Ir/ReferenceStorage.lean) bounds
an instance or frame by one additional cell, and reads by 16 bytes each.
A name or binder records at most one read. A choice records at most its
condition count plus one, including on suspension. The
[checked dispatch](lean/Proofs/Machine/ReferenceStep.lean) uses actual
capacity on each append. A new named frame forces a memo miss, so
refusal of a read cannot follow creation of a frame in the same step.
A [projection](lean/Proofs/Machine/Projection.lean) keeps at most two
reads. A list literal needs [room](lean/Specification/Ir/LazyStorage.lean)
for a pending thunk per element, a list cell and the larger of 65,536
and the element count in eight-byte slots. The
[construction proof](lean/Proofs/ExecutionList.lean) covers temporary
storage, duplicate elements, chunk selection and index growth. On
refusal the heap still represents all earlier IDs. Both evaluation and
explanation retain the partial heap and the exact refusal history.
An [application](lean/Proofs/ExecutionApplication.lean) adds one path
cell per enclosing binder, one thunk per argument and at most three
more cells for its own path segment, instance and value. The
[layout](lean/Specification/Ir/LazyStorage.lean) allows 16 bytes per
argument slot. [Traversal](lean/Proofs/ExecutionArguments.lean) uses
the original frame links. Failure and success each preserve prior IDs.
Other operator internals have further storage obligations.

[Source sharing](lean/Proofs/Heap/SourceSpan.lean) checks that the ordered
violation sources match the end of the last ID chunk exactly. A hit leaves
all chunks unchanged. [Placement](lean/Proofs/Heap/Place.lean) and
[the chunk bound](lean/Proofs/Heap/PlaceChunks.lean) cover both reuse and
copying. [Boolean junctions](lean/Proofs/ExecutionJunctionStep.lean)
check the growth of operand reads, outcomes and the temporary source
index. Their [merge](lean/Proofs/ExecutionMergeSources.lean) keeps the
first occurrence of each source and charges each distinct ID once.
[Layout](lean/Specification/Ir/JunctionStorage.lean) allows 16 bytes per
operand and eight bytes per ID. A sequence that crosses a chunk boundary is copied.

[Strict evaluation](lean/Proofs/ExecutionStrictStep.lean) covers a stated
violation, unary Boolean negation, range construction, membership and
endpoint selection. They check operand reads, outcomes and value IDs. When a violation propagates, the proof uses the same source
merge. [Raising a stated cause](lean/Proofs/ExecutionStated.lean) checks
the enclosing positions, subject, argument range, source and violation
under one allocation history. A stop can preserve a newly interned prefix.
The [layout bound](lean/Specification/Ir/StrictStorage.lean) allows up
to three new cells and sixteen bytes per row position or operand.

[Comparison storage](lean/Proofs/ExecutionInterval.lean) covers the exact
order of range endpoints and the two comparisons for membership. Each
cross-product can use up to 2,048 four-byte limbs, including work before
normalisation. The host can independently refuse a magnitude copy,
the product buffer or the shorter canonical copy. Success gives the
same order as direct rational comparison. A selected endpoint needs
no new value cell.

[Binary comparisons](lean/Proofs/ExecutionComparisonStep.lean) check the same
numeric buffers for equality and ordering. The two operands stay on the
stack. A missing operand suspends before the result or trace is allocated.
On two hits, replay reserves both read positions. The operation then checks
the Boolean result cell or combines the ordered violation sources.

[Appending lists and tables](lean/Proofs/ExecutionAppend.lean) checks one
temporary ID vector for the combined length. Selection uses the original
list thunk or interns a value and a ready thunk for a table row. If the
second write fails, the intermediate heap still represents the value.
The two inputs and the final list cell share one allocation history.
The length estimate counts the same table twice if both operands read it.

[Map](lean/Proofs/ExecutionMap.lean) suspends without a read buffer on a
memo miss. On a hit it records one place. A list or table supplies the
length for the pending bodies. Each row can intern a value and a ready
thunk, then a distinct frame and a pending thunk. The loop preserves
existing IDs after a refusal at any of these insertions. The final list
and its index use the same host history.

[First and last](lean/Proofs/ExecutionEnd.lean) charge only the selected
element. A miss can leave its interned cells in the heap. For an empty
list the [single-source proof](lean/Proofs/ExecutionStated.lean) covers
the subject, the nonempty-list requirement and the violation. A successful
call preserves the direct result and read order.

[Top](lean/Proofs/ExecutionTop.lean) reads both exact magnitudes of a large
count using checked buffers. A negative or fractional count raises one
source retaining the supplied value. The [prefix proof](lean/Proofs/Steps/ListsATop.lean)
bounds the selection by the input length, even when the count exceeds a
machine word. Only selected rows can allocate new thunks or values.

[A size read](lean/Proofs/ExecutionSize.lean) first waits for the selected
measure. The [word storage proof](lean/Proofs/ExecutionWords.lean) covers
large numbers in a nonpositive scale requirement as well as numeric literals.
The result keeps the original magnitude, sign and measure. The step charges
the retained read after any writes needed to create the violation.

[Any and all](lean/Proofs/ExecutionQuantifier.lean) stop at a missing
condition or the first deciding Boolean. The [scan](lean/Proofs/ExecutionQuantifierScan.lean)
can retain a partially interned row on a miss or a refusal. Every row on
the [completed read pass](lean/Proofs/ExecutionBodyReads.lean) already has
a memo entry. Only the deciding prefix contributes outcomes and causes.
The ordered reads also contain the list itself.

[Filter](lean/Proofs/ExecutionFilter.lean) uses the same
[row scan](lean/Proofs/ExecutionBodies.lean) without early Boolean termination.
All its completed predicate reads have memo entries. A successful selection
preserves the original thunks and their order. A failed predicate can
contribute causes without forcing the selection buffer. The
[cursor proof](lean/Proofs/Steps/CursorElemsRule.lean) applies to both
kinds of scan under extension of the memo and heap.

[Sort](lean/Proofs/Steps/ListsBMerge.lean) shares the predicate scan and
[selection proof](lean/Proofs/ExecutionFilter.lean) with filter.
[Merge operations](lean/Proofs/Steps/OrderCalls.lean) account for temporary
storage and comparisons from the caller's allocation history. Granted calls
preserve stable order and return the same thunk IDs as direct evaluation.

[Find](lean/Proofs/ExecutionFindLoop.lean) stops at the first successful
or failed predicate. The [prefix proof](lean/Proofs/ExecutionFindReads.lean)
covers earlier rows even when the cursor has advanced. The list and the
predicates are followed by at most one read for a selected pending element.
[Exhaustion](lean/Proofs/ExecutionFindExit.lean) checks the subject, match
requirement and violation in the same allocation history.

[Input selection](lean/Proofs/ExecutionGiven.lean) checks a pending argument
or fallback read only when the memo provides its answer. An unbound input
can add one path cell before recording its absence. The proof covers the
subject, presence requirement and violation separately, including refusal
after the key has been stored. A supplied key reaches the same value walk
without changing the heap or the allocation history. The
[tree walk](lean/Proofs/ExecutionTreeWalk.lean) checks each push, reuses
popped slots and preserves earlier grants on refusal. The
[amount walk](lean/Proofs/ExecutionAmounts.lean) checks each ID before
storing it. List items and both range endpoints retain their order and
multiplicity. The same collection feeds path resolution and the read count.
[Named paths](lean/Proofs/ExecutionPathCache.lean) check the ancestor stack,
the persistent fact cache and the temporary table of distinct paths using
the same grant history. A repeated path reuses its index. The checked
walk agrees with direct resolution on success. A refusal preserves the
heap and identifies the failed request after the granted prefix.
[Shape checks](lean/Proofs/Steps/GivenShapeElem.lean) borrow the declared
element and the measure of each range endpoint. A
[local dimension read](lean/Proofs/Plan/CheckedStorage.lean) bounds its
requests at the native pointer width when the term layout fits that width.
[Dimension buffer proofs](lean/Proofs/F1/DimStorage.lean) carry each
grant into the next measure calculation, widening, merge or narrowing.
The [merge](lean/Proofs/F1/DimMerge.lean) writes at most one coefficient
per consumed term. For a program with room for its measures, the checked
calls return the same dimension as direct evaluation when all requests
are granted. A refusal stops at the corresponding request.
[Shape validation](lean/Proofs/Machine/KnownValue.lean) starts with
the history of the temporary path table. The evaluator checks the
factors of an amount, both endpoints of a matching range and each visited
list item in order. A mismatch skips the remaining items. Refusal leaves
the heap unchanged. These results cover the initial shape check in the
checked evaluator.

[Path reads](lean/Proofs/Machine/ReadsTo.lean) reserve a single buffer
of exactly the length of the resolved path's reads. The
[instance walk](lean/Proofs/Machine/FindKnown.lean) preserves their order
on success and returns the same dependency when suspended. If the read
reservation fails, the heap remains valid and extends the original heap.
[Instance lookup](lean/Proofs/ExecutionPathCache.lean) checks root creation,
frame creation, path traversal and both index and row growth. A denial can
follow earlier successful writes. The stopped walk discards its private
index and preserves the heap prefix. Each cache entry stores at most two
places in order.

[Scalar delivery](lean/Proofs/ExecutionSupplied.lean) checks supplied
booleans, numbers and text. A heap hit reuses the identifier without
copying limbs or text. The [shape violation](lean/Proofs/ExecutionShapeSource.lean)
uses the expected type of the original member. On a miss it checks
storage for the type, its keys, the subject and the cause. The checked
evaluator and explanation replay preserve the direct result when all
requests succeed.

[Supplied row counts](lean/Proofs/ExecutionRows.lean) reserve a temporary
array of thunk identifiers. Each position extends the member path, then
interns an instance, a value and a ready thunk. A refusal preserves the
well-formed heap prefix. The final list contains exactly the direct
evaluator's identifiers in row order. This applies to both row types,
including zero rows.

[Numeric ranges](lean/Proofs/ExecutionRange.lean) check delivery of both
endpoints and order them using the same operation as direct evaluation.
[Supplied lists](lean/Proofs/ExecutionInputList.lean) of booleans, text,
numbers and numeric ranges reuse the value buffer for the ready thunks.
A retry can first visit the remaining suffix. The final pass preserves
each item in its original position, including repeated values. [Measured delivery](lean/Proofs/ExecutionMeasuredInput.lean) also covers
amounts, ranges and lists that read unit sizes.

[Supplied percentages and permilles](lean/Proofs/ExecutionRatio.lean)
use exact multiplication by 1/100 and 1/1,000. Each conversion starts
from the caller's current grants. Only the resulting ratio enters the
heap on success. A result outside the exact limit raises the original
multiplication requirement. Both paths preserve the identifiers of
every entry stored before a refusal.

[Ratio ranges](lean/Proofs/ExecutionRatioRange.lean) check both endpoints
in the order supplied before ordering values or merging violations.
[Lists of ratios and ranges](lean/Proofs/ExecutionRatioList.lean) collect
all outcomes before creating ready thunks. A nonzero cursor visits the
remaining suffix first. The proof covers replay without changing the IDs
or the order of causes.

[Natural division](lean/Proofs/Math/Naturals.lean) checks each buffer
under the host's preceding grants. The dividend reserves space for the
carry and a leading zero. The quotient and remainder retain their
canonical representations. A division takes at most seven allocation
requests, with no buffer longer than the dividend plus two limbs. The
greatest common divisor uses at most two initial copies and fourteen
requests per bit of the second operand. These bounds cover the arithmetic
helpers independently of their callers.

[Fraction reduction](lean/Proofs/Math/RationalsMake.lean) preserves the
host's grants through both exact divisions. [Multiplication and
division](lean/Proofs/Math/RationalsArith.lean) borrow large operands
and convert at most one compact operand to limbs. Each temporary
buffer needs at most 2,050 limbs, including the space used by division.
Successful arithmetic gives the exact result or identifies a result
outside the numeric limit. A host refusal is separate from that result.

[Addition and subtraction](lean/Proofs/Math/RationalsArith.lean) allow
a carry beyond two crossed magnitudes. Each buffer uses at most 2,051
limbs. [Remainder](lean/Proofs/Math/RationalsPower.lean) uses at most
2,050, including adjustment for different signs. [Rounding to a step](lean/Proofs/Math/RationalsRound.lean)
allows 3,075 for the incremented quotient multiplied by the step numerator
and the subsequent reduction. An intermediate can exceed the inline
representation even when both inputs fit it. These are bounds on the
arithmetic calls with a host, independent of primitive dispatch.

[Division and rounding](lean/Proofs/Primitives/Families.lean) separate the
allocation history from the domain result. A zero divisor skips the
arithmetic. An invalid step retains its dimension and exact magnitude.
A refusal while copying either magnitude prevents publication of the
cause. [Dimension merging](lean/Proofs/Primitives/DimensionsMerge.lean)
reserves at most the sum of the input lengths. Scaling by zero requires
no storage. These are helper guarantees.

[Binary dispatch](lean/Proofs/Primitives/ApplyBinary.lean) preserves the
specified result on every operand pair. For operators other than power,
`binary_checked` proves that one host sees the optional dimension request
and the arithmetic requests in order. The dimension needs at most the sum
of the two widths. [The bounds](lean/Specification/Ir/CompareStorage.lean)
include a rejected rounding step's copies. This theorem concerns dispatch
after reading the operands and before interning the result.

[Operand reads](lean/Proofs/F1/Operands.lean) preserve the starting host
history. A measured operand reads its magnitude before its dimension.
[Unary dispatch](lean/Proofs/Primitives/ApplyTop.lean) bounds requests
for absolute value, rounding, conversion, Boolean negation and text length.
The length counts Unicode scalars and fits a compact number on both widths.
[The stack loop](lean/Proofs/Machine/RunPlace.lean) accepts a storage
contract for retained read vectors. The contract binds each append to the
host state after the memo write. A completed entry adds exactly one vector
when retention is enabled. A cache hit needs no append. The
replay guarantee ends at the Core
explanation and does not cover formatting of source paths in the runtime.

[Rule expansion](lean/Proofs/Machine/PlaceChecks.lean) checks the place
index and ordered row together. Starting from a granted prefix, the call
either stops on a required write or returns exactly the rule places
without duplicates. Its per-allocation layout bound uses the memo length
plus the number of framed expression parts.

[Value traversal](lean/Proofs/Machine/ScanChecks.lean) covers the three
indexes, their ordered rows and the pending work stack. On success
the set contains exactly the pending elements of the outer list. The
instance row contains each instance reachable through ready children
once. A refused write stops the walk before another write can occur.
The bound counts heap cells and allows spare capacity after a pop.

[Member and size expansion](lean/Proofs/Machine/SweepCalls.lean)
preserves the incoming allocation history through frame interning and
ordered place insertion. A repeated member reuses its frame and index.
All named unit sizes for one instance share an anonymous frame. The
checked helper proofs cover refusal before each growth.

[Body traversal](lean/Proofs/Machine/BodyCalls.lean) checks
each row binding and ordered insertion. [The value sweep](lean/Proofs/Machine/SweepHistory.lean)
returns its original instance IDs alongside the member places. Heap
extension preserves the meaning of those IDs for unit expansion, so one
scan supplies both consumers. The direct sweep and total proofs passed
alongside the checked helper proofs.

[Total evaluation](lean/Proofs/Machine/TotalResponse.lean)
starts from the heap and allocation history left by the evaluated roots
or selected family. It interns the program root, builds its ordered member
vector and uses that vector as the queue. The processed index, retained
reads, visits, rule expansion, list elements and merged member and size
walks share one history. Under the physical storage contracts,
[checkedTotal](lean/Proofs/Runtime.lean) gives a total memo
covering every root evaluation, a work stop or a failed resource event.
The runtime publishes the replacement memo only on success.
[Evaluation space](lean/Proofs/Machine/EvaluationSpace.lean) gives one
sufficient per-vector byte bound for the step layouts. It uses the
largest operand width, read and literal payloads, and the work of the
semantic answer. `TotalRoom.of_stepBytes` derives the total traversal's
index, buffer and step requirements from this bound and the stack frame
stride. [The program bound](lean/Proofs/Bounds/ProgramSpace.lean)
replaces the measured entry widths and payloads with program arity and
payload maxima. [The storage bound](lean/Proofs/Bounds/StorageLimit.lean)
replaces the work of the semantic answer with a bound derived from the
program, request and initial heap. These estimates allow refusals.
For a total answer with work W given by `workFromCells`, `TotalRoom`
requires the index, step and buffer layouts to fit, including
`(3 * W + 2) * 96 < 2^(bits - 1)`. The sweep counts distinct member and
unit origins in the answer. Under those hypotheses and the storage
contracts, `checkedTotal_space` traces a stop to a refusal of the machine
after the response prefix: a request of a size that a layout holds, at a
history that extends the prefix and whose events the machine all met
(`TotalRefused`). That statement and the stop condition of `query` and `required` between the contracts
and the public calls name a history and a size, not a call.
[`Proofs/Asked/Answer.lean`](lean/Proofs/Asked/Answer.lean) names the call, for intake, evaluation,
`total`, `required`, `query` and `explain` under the vector contracts of `StrictVectors.checked_answer`:
a stop is a `RefusedCall`. Calls of the host reach a live state from the state of the caller, each
after the ones before it were granted, and there the host answers `grow` with `false` for more
elements than the capacity it reports
(`StrictVectors.answer_or_refused`, `StrictVectors.answers_or_refused`). When the host refuses no
such call, all of these return their results (`AnswersOrRefused.completes`). For `total` a refusal
is named so at every size (`StrictVectors.total_refused_call`). The statement ranges over every
sequence of calls of the host, as `StackHistory` does. It does not say that the refused call is the
one that the run made last. On the [allocator of the review](lean/Proofs/Review/Refusal.lean), which
refuses only requests of zero bytes, no call stops for a refusal (`phantom_no_refused_call`).
With all requests granted that `TotalRefused` can name,
`checkedTotal_returns` proves return and root coverage.
`checkedTotal_returns_passed` asks for the grants only at histories that
passed and for sizes that the machine can lay out. The memo and
terminal host come from the same call to `total_with_host`. Any entry
can be explained from that state. If the replay layouts fit and the
host grants extensions of the prefix, the result satisfies `ExplainLaw`
and carries the history through the final output buffers. [The work bound](lean/Proofs/Bounds/AnswerLimit.lean) covers evaluation,
sweep and total using the same program and request.

[Exact microseconds](lean/Proofs/Microseconds.lean) characterises
the signed 64-bit results of converting a well-formed rational in seconds.
The denominator must divide one million. The numerator and denominator
then fit the compact representation for every in-range result. The runtime
checks the compact components without allocating or rounding. The theorem
covers the arithmetic criterion. The Rust runtime is outside extraction.

[Trace paths](lean/Proofs/ExecutionTrace.lean) traverse the heap from
a represented path or frame. Each link attempts one append under the
caller's allocation history. Lean proves path order, nearest-first row
positions, the first refused write and return when all writes fit and are
granted. The storage bound uses the actual number of links. The runtime
uses these walks for source paths and traces. Its origin indexes, typed
value copies and formatting are outside extraction. The runtime tests
exercise refusals during nested traces and typed result delivery.

[The work stack](lean/Proofs/Machine/WorkStack.lean) connects both to
[publication of results and causes](lean/Proofs/ExecutionArithmetic.lean)
for exact unary and binary primitives other than powers. Comparisons
and binary arithmetic use the same two ordered memo reads. A suspended
pair needs no vector. Replay retains the reads after both hits.
`ArithmeticLayout` allows four additional heap cells for a rejected
step, its subject, source and violation. Negation keeps the strict
operator allowance.

[Sum and product](lean/Proofs/ExecutionAggregate.lean) share a
[row loop](lean/Proofs/ExecutionFoldLoop.lean) after all operands have
been read. Each arithmetic step consumes one row. A refusal preserves
the requests already made. The first arithmetic failure stops the loop.
`FoldLayout` allows five additional cells for the typed zero, a published
accumulator and the three cells of a failure. The checked stack uses
these bounds for evaluation and replay. The arithmetic proofs below
cover powers and approximate operations separately.

[Enclosure arithmetic](lean/Proofs/Math/ApproximateStorage.lean)
covers 18 kinds of arithmetic request. For operands satisfying
`Request.Sized`, the checked call preserves the caller's prior events,
requests at most `Request.count` buffers of at most 65,536 limbs each
and agrees with the direct result when granted.

[Roots](lean/Proofs/Math/ApproximateRootStorage.lean) compose these
histories through Newton iteration and bisection. The square root is
rounded down on natural inputs. Exact root checks return a root precisely
when one exists on their stated domains. Every successful calculation
has a single ordered list of requests valid for every incoming history.
A refusal stops at that request, including in the final equality check.

[Series evaluation](lean/Proofs/Math/ApproximateSeriesStorage.lean)
retains the requests of every term through the first zero term.
[Angle reduction](lean/Proofs/Math/ApproximateEnclosureStorage.lean)
and [scale changes](lean/Proofs/Math/ApproximateScaleStorage.lean)
compose those requests in evaluation order. For each of the nine checked
enclosure functions, the numerical proof supplies a result and a sequence
of requests for buffers of at most 65,536 limbs each. Granting the sequence
returns the direct result. A refusal stops at the first denied request.

[Approximation dispatch](lean/Proofs/Math/ApproximateDispatchStorage.lean)
composes the calculations through both rounding decisions and every
branch of square root, power, logarithm, exponential and the six trigonometric
functions. For valid operands, each checked function has an ordered sequence
of requests. A refusal stops at that request. Granting the sequence gives
the specified numerical result, including domain and precision outcomes.
[Primitive evaluation](lean/Proofs/ExecutionArithmeticCall.lean) and
[replay](lean/Proofs/Machine/WorkStack.lean) pass the same host through these
operations. A [dimensioned power](lean/Proofs/Primitives/ApplyPower.lean)
checks dimension storage before computing the exact magnitude. An
out-of-domain or undecided operation checks the copy of up to two
argument IDs and the storage for its source. Ordinary arithmetic and the
first and subsequent steps of a fold retain their exact-operation bounds.

[Indexed search](lean/Proofs/Steps/KeyedSearch.lean) borrows the query
values and checks each comparison in the hash chain, the binary search
and the final row. [Lookup](lean/Proofs/ExecutionLookup.lean) preserves
the allocation history through the result. A hit returns the selected
instance. A miss records the original key IDs in order. Evaluation and
explanation replay use this proof.

[Reading one key](lean/Proofs/ExecutionKeyRead.lean) checks the frame
and both read buffers for a listed instance or a stored row. A refusal
preserves the history through the failed request. [Both scans](lean/Proofs/ExecutionReadKeys.lean)
preserve the caller’s history through the cursor and collection passes.
A repeated row contributes its reads again even when its instance is
already in the heap. This proof assumes the completed cursor prefix
and the scan bounds. [Row parsing](lean/Proofs/ExecutionKeyRows.lean)
charges each completed row to its original input. The
[empty range check](lean/Proofs/ExecutionKeyParts.lean) covers numeric
comparison scratch and the ordered IDs of empty fields, including a
refused append. [Lookup of a kept span](lean/Proofs/Steps/KeyedShape.lean)
reads its stored endpoints without repeating the numeric order check.
An unvalidated span requires a strict order check before use. The
[scalar key scan](lean/Proofs/Steps/KeyedHash.lean) checks comparisons
until the first unequal field. The [group sweep](lean/Proofs/Steps/KeyedGroups.lean)
preserves earlier marks on success and stops at the first refused buffer
or comparison. [Candidate collection](lean/Proofs/ExecutionKept.lean)
covers the position vector and range index, including replacement slots.
Each retained position belongs to the original row sequence. A row can
add one mark per range position. The total number of marks is bounded by
the number of key values. The [shared search](lean/Proofs/Steps/KeyedConflict.lean)
checks a single collision chain for both group builders. A failed
allocation stops the search. A completed miss excludes all the groups
in that chain. [ConflictHost.conflicts](lean/Proofs/ExecutionKept.lean)
composes the complete scan, including group construction, marking
and collection in row order. It retains the incoming allocation history
on success and refusal. [StrictHost.key_issues](lean/Proofs/ExecutionKeyIssues.lean)
proves that a completed diagnostic returns the ordered, deduplicated
sources of `Ctx.raiseAll`. Its cell bound counts each distinct cause once.
Stopping during a merge preserves the heap including an already stored cause.
[ConflictHost.index](lean/Proofs/ExecutionLookupIndex.lean) covers lookup
index construction, including group membership, range positions and
stable sorting. A refusal retains the incoming history and all requests
through the failed write. [TableHost.publish](lean/Proofs/ExecutionTablePublish.lean)
proves that a hit requires no growth. A completed insertion gives exactly
the ordinary table ID and heap, including collision order and stable range
positions. Refusal leaves the logical heap unchanged and records all
requests through the refusal. [TableHost.step_keyed](lean/Proofs/ExecutionKeyStep.lean)
connects these operations to the checked evaluator and explanation replay
for `index` and `unique`. The bound includes every occurrence of a row
and its key fields even when the row shares a cell. On suspension the scan
returns its dependency and cursor without attempting publication. A successful
return agrees with the direct step on the entire heap and ordered reads.

[Single-violation reuse](lean/Proofs/ExecutionSourceReuse.lean) checks that
exactly one operand contributes sources and its IDs increase strictly. The
existing cell then has the same ordered sources as the merge, with no new
storage request. The general merge handles duplicates and other orders.

[Integer powers](lean/Proofs/Math/RationalsPower.lean) need at most
`8 + 2 × (1 + 4 × bits)` allocation requests for the bit length of the
absolute exponent. The eight cover conversion of two compact operands.
Each magnitude starts at one, then squares and optionally multiplies for
each exponent bit. A limb buffer has at most 2,048 elements. A refusal
preserves the history before that request. The direct evaluator uses
the same arithmetic. This result covers the integer operation alone.

[Unit products](lean/Proofs/F1/UnitOut.lean) compose those calls in factor
order. A power beyond the limit stops before multiplication. A multiplication
beyond the limit stops before any further factor. [Supplied amounts](lean/Proofs/Steps/GivenCloseSupplied.lean)
scale the completed product once. These proofs cover the arithmetic with
a host passed in, independently of collecting the operands or storing
the result.

[`sizes_of_checked`](lean/Proofs/F1/UnitOut.lean) covers the operand
buffer and the two limb copies for each large number read. A count
mismatch requests nothing. A value of the wrong kind or a nonpositive
size ends the read before the next operand. This result is local to
the reader.

[`StrictHost.measured`](lean/Proofs/ExecutionMeasured.lean) covers a
measured cell and both payload ranges. A hit makes no request. A miss
can reuse or extend either buffer. The first refusal leaves every prior
cell and its index intact. A successful insertion returns the same
identifier and heap as ordinary interning. This covers storage of the
result independently of evaluating the expression that supplies it.

[`StrictHost.convert`](lean/Proofs/ExecutionConvert.lean) connects the
read, calculation and storage histories, including an arithmetic
violation. [`StrictHost.size_places`](lean/Proofs/ExecutionUnitPlaces.lean)
covers the output vector and every intermediate frame lookup. Both
results preserve the ordinary answer and heap on success and the
allocation prefix and heap validity on refusal.
[`StrictHost.unit_step`](lean/Proofs/ExecutionUnitStep.lean) composes
these histories for a unit expression. Both evaluation and explanation
replay retain the facts about dimension and size nodes at each step.
For a supplied amount, [the input proof](lean/Proofs/ExecutionMeasuredInput.lean)
connects path resolution to the checked reader. Its allowance covers every
factor on both visits to a list. A range reads the left endpoint before
the right. The first missing size suspends the enclosing item. A completed
list retains every read in order, including duplicates. Evaluation and
explanation replay use this proof in the checked work stack.

After the initial count, the runtime requests one word per annotation node, space for one
entry per member annotation and an index of twice the member count plus one word. An empty
vector requests no storage. The [counting proof](lean/Proofs/Plan/RoomStorage.lean) covers
every push and duplicate key, for words of up to eight bytes and entries of up to four words.
Planning reuses the counting index for all definitions. Application discovery reads the stored
occurrences. [`indexed_walk`](lean/Proofs/Plan/CheckedCalls.lean) proves that the reused index
gives the same occurrence walk as a fresh index.
List validation and preparation keep the annotation index too. The list check requests
the declaration index only for a candidate without a fallback. Size interning preserves
the definitions used to construct that index. The [index capacity proof](lean/Proofs/Plan/UnitCapacity.lean)
counts measure tables, unit rows, size nodes and ranks. Each insertion fits, including
duplicate keys. [Checked reservations](lean/Proofs/Plan/UnitStorage.lean) preserve the earlier
grants through either success or refusal at a later index. The checked calls are part of the full build.

After a successful room check, planning reserves one directory entry per definition.
The [report loop](lean/Proofs/Plan/ReportsShared.lean) writes one entry at each definition
index in order. For each definition, planning reserves one root per member and one per unit
row. [`collect_checked`](lean/Proofs/Plan/CheckedCalls.lean) follows those requests in order.
An empty definition needs no root allocation. A refusal stops the loop before it writes to
that buffer. The proofs assume the host reports fresh vector layouts and implements the
machine's grant decisions.

For these buffers, [`preparation_grants`](lean/Proofs/Plan/CheckedCalls.lean) proves that a plan
which passes the ordinary checks produces the same prepared value exactly when the required
expression layouts fit and the host grants the requests across all three calls.
[`preparation_grants64`](lean/Proofs/Plan/CheckedCalls.lean) discharges those layout checks
for a runtime program on a 64-bit machine with nodes of at most 96 bytes. [`checkedPreparation`](lean/Proofs/Plan/CheckedPreparation.lean) connects
the successful calls to the context used by evaluation.
[`checkedLoad`](lean/Proofs/Plan/CheckedLoad.lean) composes the three calls using
one host. For a program that passes the ordinary calls, each checked call receives
its predecessor's actual return state. Either the same prepared value is returned
with a live host at the complete history or the call that stops identifies the
first refused allocation or unrepresentable layout. The theorem permits an
already granted prefix. List validation and preparation have independent search
capacities. [Compiler table validation](lean/Proofs/Plan/CheckedCalls.lean)
also covers the sequence that omits size interning and site discovery.

[`Artifact::load`](../src/runtime/mod.rs) uses one host throughout admission,
Core preparation, [row indexes](../src/runtime/row_index.rs) and source bases.
Row metadata, temporary paths and selection indexes use checked reservations.
[Row storage](lean/Proofs/Plan/RowStorage.lean) composes the extracted Core
operations used on insertion. Reserving a value precedes the initial slot
table, a new key entry and any replacement slots. An existing key names an
in-bounds value. A successful insertion preserves all earlier positions.
At the word boundary the dense reservation returns an index stop before
asking the allocator. The compiler and runtime adapters themselves are
outside the extraction. Rust tests check how they invoke these operations.

[Numeric admission](../src/runtime/representation.rs) rejects a small
fraction tagged as large, for both literals and request values.
[`large_form_iff`](lean/Proofs/Math/RationalAccess.lean) proves that for
well-formed parts the Core magnitude checks agree with the representation
rule. At least one magnitude must be at least 2^127 to use the large form.

The [occurrence walk](lean/Proofs/Plan/CheckedWalk.lean) appends each visit directly to
one output per definition. Each root starts with a fresh stack. Children reuse inactive slots
before growing the stack. The [child proof](lean/Proofs/Plan/CheckedChildren.lean) covers
reverse push order and missing operands. Reading children by position needs no temporary
vector. The [allocation schedule](lean/Specification/Ir/WalkGrowth.lean) assumes the host
reports the specified capacity at each push. Each definition has its own output
growth schedule and each root its own stack schedule. Observations apply to the
represented contents at the corresponding length and grant prefix. The layout observation identifies the stack and output separately, even when
their contents and grant prefixes coincide. Both use the same host decisions. Spare slots permit writes without allocation requests.
The shared walk records the end of each declaration so that scope and typing checks
can borrow its occurrences in declaration order. The focused proofs allow six machine
words per root and 32 bytes per occurrence. Each vector header fits 24 bytes. The
[definition directory](lean/Proofs/Plan/OccurrenceStorage.lean) fits eight words per
entry, including the two vectors, application count and distinctness flag. The
[name check](lean/Proofs/Plan/CheckedNames.lean) requests an entry buffer and
hash slots for definitions with at least two applications. It stops on the first
refusal. The [insertion proof](lean/Proofs/Plan/NameIndex.lean) counts repeated
occurrences and proves there is no further growth.

[Evidence shape](lean/Proofs/Plan/ScopeShape.lean) checks agreement on the
number of operands at each paired occurrence. The parent comparison detects
any unmatched operands. This proves the scope decision and member and unit
diagnostics on borrowed slices of the shared walk. A [reverse pass](lean/Proofs/Reasons/ScopeMarks.lean)
marks matching subtrees before the queue emits the innermost mismatches in order.

The [application count](lean/Proofs/Plan/ApplicationCount.lean) is the exact number of
entries written after the traversal. Every intermediate write stays within that reservation,
including repeated applications of the same expression. An application occupies at most six
machine words. The 32-bit proof uses the measured index bound. The 64-bit proof uses the
annotation format bound already required by the public planner contract.

The [planner facts proof](lean/Proofs/Plan/CheckedFacts.lean) covers argument labels and
member flags, including each table header and each row. The [successor count](lean/Proofs/Plan/AcyclicBuild.lean)
bounds each write by that definition’s valid application count. The planner reserves
each nonempty row once. [The checked history](lean/Proofs/Plan/CheckedEdges.lean)
includes the queue used for counting, each nonempty row in definition order and
the first refusal. No shared growth policy across successor rows is required.

[Sealing and cycle detection](lean/Proofs/Plan/CheckedSeal.lean) reuse two buffers across
definitions. The [queue invariant](lean/Proofs/Plan/AcyclicBfs.lean) bounds every prefix by the
number of definitions. [Report locations](lean/Proofs/Plan/SpotStorage.lean) fit a reservation
that counts all member and size declarations, even when some repeat. The
[declaration index](lean/Proofs/Plan/DeclarationStorage.lean) reserves one entry per member
and twice that many slots plus one. Duplicate labels retain the first entry. The
[planner host contract](lean/Proofs/Plan/CheckedCalls.lean) relates these reservations to
actual element widths and the host's capacity and growth decisions.

[Report layout](lean/Proofs/Reasons/AssembleReports.lean) bounds every prefix of the
ordinary planner's output on 64 bits. The runtime checks that a report occupies at
most 128 bytes. A diagnostic path below the annotation node bound fits on either width.
An output slot may still exceed the signed byte limit on 32 bits. The checked
scope or ranking writer reserves the path and then the output slot only for a new reason.
[Report traversal](lean/Proofs/Reasons/ScopeDispatch.lean) preserves indices across
scope, typing and ranking. [Checked admission](lean/Proofs/Plan/CheckedPreparation.lean)
includes the scope and ranking path copies and all three writers' report slots in
the host history. It uses capacities
observed at those writes. Inference can request storage even if the output is empty.
On 64 bits, [diagnostic_grants64](lean/Proofs/Plan/DiagnosticGrants.lean) equates
return of the full ordinary verdict with grants of the recorded allocations.
[Ranking merges](lean/Proofs/Reasons/RankingAddRust.lean) preserve the first occurrence
of each path and combine secondary flags in place.
[Member reports](lean/Proofs/Reasons/TypingNoTypePush.lean) and
[size reports](lean/Proofs/Reasons/TypingSizeAdd.lean) take ownership of discovered
paths in order. The [size scan](lean/Proofs/Reasons/TypingMerge.lean) preserves
all occupied slots when it merges the flag of an existing path.
[Typing report delivery](lean/Proofs/Reasons/TypingWriter.lean) covers each kind of
spot. It includes a refused write after a flag merge. The [scope walk](lean/Proofs/Reasons/PositionWalk.lean) reserves
each child path before copying and checks the position slot before insertion.
The [delivery proof](lean/Proofs/Reasons/DiagnosticDelivery.lean) includes these
temporary writes in order, even when a duplicate reason emits no report.
The queue visits the common prefix of annotation and expression children.
Its element size is checked on both machine widths.
The [row cursor](lean/Proofs/Reasons/TypingSizeCursor.lean) visits each matching
unit row once in table order in each of the five typing checks. The index list
used by the proof occupies no Rust storage. The cursor and its consumers
passed focused checks and independent replay.
The ranking queue transfers consumed buffers, preserving the unread suffix.
A duplicate path keeps its first slot and merges the secondary flag.
[Typing discovery](lean/Proofs/Reasons/TypingNoTypeLoop.lean) checks each
pending node, its path and the transfer of each failed leaf. The proof
preserves the caller’s allocation history through each prefix and bounds
the layouts on 64 bits. [Ranking discovery](lean/Proofs/Reasons/RankingDelivery.lean)
also tracks the pending queue and failures for each member and each matching
unit row. The [cross-row merge](lean/Proofs/Reasons/RankMergeWrite.lean)
checks a slot for each new path. Repeated paths retain their existing slot.
[Ranking children](lean/Proofs/Reasons/RankingChildrenWrite.lean) append directly
to the checked queue. The suffix contains exactly the children to inspect
before reporting a parent. Each added path and queue slot requires a grant.
Typing diagnostics borrow the scope for a type check and look up members
in the first-occurrence index. [Member lookup](lean/Proofs/Plan/ScopeLookup.lean)
agrees with a scan of the declarations, including on duplicate labels.
Scope, ranking, member and size checks use that result for the shared
index and for standalone inference. [Key shape](lean/Proofs/Plan/KeyShape.lean)
checks the declared components in order without constructing temporary
key types. The scan agrees with the key predicate used for admission.
[Ranking children](lean/Proofs/Reasons/RankingTransfer.lean) acquire the
[binder scope](lean/Proofs/Plan/BinderScope.lean) before operator pairs,
the diagnostic path and the queue slot. The scope moves the nearest binder
and copies inherited types, including their dimensions, instance identifiers
and key parts. A refusal preserves the preceding allocation history.
The [typing queue](lean/Proofs/Reasons/TypingEnqueue.lean) reserves each child scope
when enqueuing it. [Checking a body](lean/Proofs/Plan/TypingBinder.lean)
puts the nearest binder first. The [name walk](lean/Proofs/Reasons/ScopeBinderWrite.lean)
moves the existing [scope](lean/Proofs/Reasons/BodyBinder.lean) into a typed
body and checks the new slot before extending it. The [inference loop](lean/Proofs/Plan/InferenceLoop.lean)
carries the host history through frame growth, operand writes and cached results.
[Member diagnostics](lean/Proofs/Reasons/TypingTypedWrite.lean) record these
requests on successful admission too. [Preparation](lean/Proofs/Plan/CheckedPreparation.lean)
inherits this history even when the report list is empty.
[Body inference](lean/Proofs/Plan/TypeBody.lean) checks the copied list element
and new scope. The [operator proofs](lean/Proofs/Plan/CombineCopies.lean)
include list elements, copied endpoints and lookup results. [Key validation](lean/Proofs/Plan/TypesWf5.lean)
compares the first matching member for each label with the supplied part
without building another key. [Key construction](lean/Proofs/Plan/KeyBuild.lean)
checks the first definition's parts and compares the remaining definitions
against them. [Append](lean/Proofs/Plan/TypingRustForms7.lean) reserves room
for the sorted union of both operand sets. [Unit factors](lean/Proofs/Plan/TypingRustForms9.lean)
borrow the definitions, including the singleton for a row. The factor
buffer is requested after validation. [Primitive typing](lean/Proofs/Plan/TypingRustForms8.lean)
uses local arrays for one or two operands and checks their nested copies.
[Dimension arithmetic](lean/Proofs/Plan/CombineCopies.lean) borrows operands and checks
result storage for copies, merges and scaling. [Size validation](lean/Proofs/Plan/PremisesPerm.lean)
checks the multiplicity of each signed factor directly in the two lists.
[Ranking](lean/Proofs/Reasons/RankingVisit.lean) checks inference for child
selection and secondary diagnostics, including operands that produce no
child. [Instance definitions](lean/Proofs/Plan/TypesElems.lean) move from
the inferred type or use an inline singleton. [Projection ranks](lean/Proofs/Plan/RankingRules.lean)
require row evidence only for the same rank.
[Unit name checks](lean/Proofs/Plan/ScopeFactors.lean) stop at the first
invalid measure, unresolved size or refused inference request. The
[scope decision](lean/Proofs/Plan/ScopeResolves4.lean) checks each pending
entry and carries the allocation history through the body scope. The
[unit scan](lean/Proofs/Reasons/AssembleSize.lean) stops after the first
failed table. The [ranking queue](lean/Proofs/Plan/RankingMain.lean) checks
each inherited scope, operand copy and new entry. The [connectivity
search](lean/Proofs/Plan/MeasuresOk5.lean) reserves a slot for each
definition holding a table. The [factor walk](lean/Proofs/Plan/MeasuresOk6.lean)
checks each new measure before insertion. It identifies exactly the cycles
that return to the starting measure. Validation may stop there, while
reporting follows all reachable factors to compute the dimension.
[Dimension calculation](lean/Proofs/Plan/MeasuresDimTop.lean) reserves two
tables with one entry per reachable measure. Each round overwrites the
spare table and exchanges the two. The selected row moves into the result.
The buffer for each row grows only when a nonzero term survives the merge.

[Arithmetic storage](lean/Proofs/Math/NaturalStorage.lean) covers the checked
natural operations used for wide exponents. A fresh working buffer has
room for the carry or the full product. A shorter nonempty representation
requires a second reservation. The proof preserves the preceding allocation
history and accounts for failure of either request. The [merge proof](lean/Proofs/Plan/MeasuresWide7.lean)
connects these operations to each signed exponent, including cancellation.
The planner proofs for measure checks and their diagnostics passed focused
checks and kernel replay. The [unit-size writer](lean/Proofs/Reasons/TypingSizeSpotWrite.lean)
checks the expected dimension and its final coefficient buffer.
[Unit inference](lean/Proofs/Plan/MeasuresDimDecide.lean) checks each
factor, each nonzero term and the final narrowed dimension. The
[expression step](lean/Proofs/Plan/TypingMachineStep.lean) accounts for
the capacity observed on each affected vector. Its proof preserves prior
requests on both successful and refused calls. The [inference loop](lean/Proofs/Plan/InferenceLoop.lean)
carries these observations across turns and memo insertions.
[Diagnostic discovery](lean/Proofs/Reasons/TypingHistory.lean) accepts
a fixed schedule or observed inference capacities when the allocation
history determines the live host state. [TurnBuffers](lean/Proofs/Plan/TurnCapacity.lean)
takes individual capacity observations for the stack, the receiving frame's operands,
the result row and the memo's entries and rows. Equal lengths do not imply equal
capacities. The proof assumes truthful capacities and layouts, including zero
capacity on the first write to an initially empty append-only vector.

[Operand reads](lean/Proofs/Plan/OccParts.lean) in the planner use the node directly.
The indexed reader agrees with the ordered list of operands, including on nodes awaiting
validation. [Preparation](lean/Proofs/Encode/New.lean) interns each unit size as it visits
the declaration. The expression table grows by at most one node per row. Previous indices
remain valid across rows, tables and definitions, and a repeated pair has a unique index.
[Checked insertion](lean/Proofs/Plan/ExpressionStorage.lean) requests node capacity on a miss
and replaces the index only above half occupancy. Either refusal preserves the old table.
[The traversal](lean/Proofs/Plan/SizeStorage.lean) passes the allocation history across
definitions, including the case where a whole table consists of duplicate pairs.
`SizeReady` asks for the expression vector’s capacity only on a miss at
the table and grant history reached by the preceding declarations.

[Application discovery](lean/Proofs/Plan/SearchStorage.lean) reserves the initial hash
slots and visit marks, then tracks stack, name and application growth in the same host
history. The [search trace](lean/Proofs/Plan/SearchReplay.lean) restricts capacity
observations to the reached writes. The entry and application writes on a miss
follow any replacement of the slot table. [Insertion](lean/Proofs/Plan/IndexStorage.lean) preserves the first matching
name and charges a replacement table only when needed. Both list validation and
preparation use the [checked calls](lean/Proofs/Plan/CheckedCalls.lean).

[Site graph layout](lean/Proofs/Plan/SiteLayout.lean) bounds the row headers, edge
buffers, counts and flags for the rows computed by site discovery. The checked Rust list validator
reserves these buffers and reuses the counts for a queue. The [queue proof](lean/Proofs/Sites/U9SiteDefs.lean)
establishes reachability and bounds the number of enqueued definitions. [Counting](lean/Proofs/Plan/SiteCounts.lean)
agrees with every row of the filled graph. [Checked site construction](lean/Proofs/Plan/CheckedSites.lean)
preserves every earlier grant through a refusal. A root diagnostic skips all graph requests.

[Type inference](lean/Proofs/Plan/TypeRows.lean) associates each cached expression with
a distinct row. Inserting a result preserves the entries of every other expression.
[Scope lookup](lean/Proofs/Plan/TypingMachineOps.lean) distinguishes an uncached scope
from a cached result that has no type. These proofs establish lookup correctness.
[Inference writes](lean/Proofs/Reasons/InferenceWrite.lean) preserve the prior
history for each list operand inferred during scope diagnostics and for
[member checks](lean/Proofs/Reasons/TypingMemberTyped.lean), including accepted
programs with no reports. [Unit sizes](lean/Proofs/Reasons/TypingSizeWrite.lean)
include both scans of matching rows. During [typing discovery](lean/Proofs/Reasons/TypingExpansion.lean),
temporary inference requests can occur even for operands omitted from the queue.
Removing those temporary requests from the trace recovers the ordered path,
queue and failure writes. The
[64-bit layout proof](lean/Proofs/Plan/InferenceRoom.lean) uses bounds on expressions,
active paths and scopes. The checked planner includes inference requests even
on accepted programs whose diagnostic list is empty.

The checked calls require the stated vector and layout contracts. The
proofs do not cover the host allocator itself, artifact deserialization
or arbitrary Rust allocations outside the checked Core calls.

### Query and required

[Query semantics](lean/Specification/Ir/Query.lean) separate the inputs that can
enable a value from the inputs that can appear in an explanation. A witness for
`SemanticOpen` exposes the missing key and has a successful completion for which
the key is indispensable. `SemanticRequired` quantifies over all successful inputs.

[Strict coverage](lean/Proofs/StrictCoverage.lean) concerns explanation inputs.
A strict operation retains both a missing input and a final cause. Agreement on
the explanation inputs and Known preserves the full ordered outcome. Agreement
on the query inputs and Known must preserve the value or its absence.

[Conditional relevance](lean/Proofs/QueryNoCompletion.lean) bounds a single choice
by its guard and the source dependencies of alternatives that can succeed.
A stated violation rules out a value through strict operands and references.
A Boolean guard read at the missing source keeps its value in any completion
that reads it.

[Conditional demand](lean/Proofs/Query/ConditionalRegions.lean) preserves
semantic coverage when decisions retain whole patterns. Different guards
may retain a pattern for different witnesses. [Two Boolean passes](lean/Proofs/Query/DecisionPasses.lean)
suffice even when a guard can fail. The [schedule](lean/Proofs/Query/DecisionSchedule.lean)
visits at most twice the initial pattern count for each guard and for
the target. This counts visits only. The [merge proof](lean/Proofs/Query/DecisionMerge.lean)
starts from represented sets. The [graph proof](lean/Proofs/Query/SelectedGraph.lean)
requires a closure with the selected patterns. Neither proves that the
Rust caller computes the decisions.

[Ordered set insertion](lean/Proofs/Query/DecisionWrites.lean),
[union](lean/Proofs/Query/DecisionUnion.lean) and
[intersection](lean/Proofs/Query/DecisionMeet.lean) preserve the incoming
allocation history. Under the stated layout and count bounds they give
the direct result or a justified stop. A duplicate leaves the host
unchanged. The public query and required traversals still use the direct host.

The [lookup candidate proof](lean/Proofs/Query/LookupWrites.lean) covers
the scan of already represented tables and keys. Under its heap and
layout bounds the comparisons and ordered insertions return the specified
join or stop at a denied allocation. A failed comparison cannot silently
discard a row. The [input scan](lean/Proofs/Query/DecisionInputs.lean)
covers the key outcome sets and their containing vector. It preserves
the prefix on a missing key and identifies the denied allocation on a
storage stop. Both statements concern the named helpers. Public lookup
still supplies the direct host.

The [key position proof](lean/Proofs/Query/LookupPositions.lean) covers
growth of the distinct places and the position of each key, including
duplicates. List operations borrow the ordered list IDs.
The [read pass](lean/Proofs/Query/GatherReads.lean) starts with
the existing host history. It preserves the first occurrence of each
place and checks the index before the ordered buffer. With sufficient
layout space every stop identifies an actual refusal.

The [lookup decision](lean/Proofs/Query/LookupDispatch.lean) connects key
positions, input copies, ordered reads and matching rows to one host
history. The checked call either returns the direct decision, including
a suspension or handoff to search, or stops on a refused allocation under
the layout hypotheses. The public caller still uses the direct host.

[Opening a search choice](lean/Proofs/Query/ChoiceWrites.lean) checks
each witness, the place, its span and selection, then publishes the
first witness in the memo. Under the layout hypotheses a refusal
leaves the incoming memo unchanged. With all grants, the proof recovers
the frame and memo invariants in the existing search order. The
enclosing search still uses the direct host.

[Witness creation](lean/Proofs/Query/WitnessWrites.lean) checks the
missing and final sources, both Boolean cells of a condition and the
ordered outcome buffer. Under the layout hypotheses every granted run
returns the specified witnesses and adds at most five heap cells.
A denial identifies the first refused request in the inherited history.

[Outcome joins](lean/Proofs/Query/DecisionJoin.lean) preserve the allocation
history across all three component sets. When the result includes every list,
the join starts with an empty list index and skips the discarded list entries.
The checked join returns the same representation as the direct join or
stops on the first failed growth. The checked caller supplies the
size and storage hypotheses.

[Outcome classification](lean/Proofs/Query/OutcomeWrites.lean) bounds the
range traversal stack by the heap length and checks both endpoint writes.
[Gathering](lean/Proofs/Query/SearchGatherWrites.lean) covers a single
outcome with its reads, another result with its reads, and an outcome set
alone. Under the stated layout and storage hypotheses a successful call
agrees with the direct result. A failed call includes the preceding writes
in its history and the caller must discard the unfinished result.
[Search setup](lean/Proofs/Query/SearchResumeWrites.lean) checks
the initial memo, each fixed entry and the remaining missing places
against the caller's allocation history. Backtracking replaces the last
outcome in place. The hash index depends only on places, so it remains
valid without a new allocation. Exhausted choices still pop in order.
The shared search loop passes the host through each operation.
[Search boundaries](lean/Proofs/Query/SearchStart.lean) prove that
every startup reservation precedes the first branch and that backtracking
to exhaustion returns the specified result or stops at a denied write
of a remaining need. The direct specialization retains its semantic and
work proofs. The [checked loop](lean/Proofs/Query/SearchTurns.lean)
terminates given a decreasing transition at each active branch. The
[missing](lean/Proofs/Query/SearchMiss.lean),
[completed](lean/Proofs/Query/SearchDone.lean) and
[represented](lean/Proofs/Query/SearchWitness.lean) cases prove those
transitions after a successful checked step, under their layout and
representation hypotheses. Empty witness sets advance without a push.
A failed growth preserves the allocation history through the refusal.
[Branch dispatch](lean/Proofs/Query/SearchBranch.lean) connects
these cases to the loop and charges distinct reads, including prefixes
with duplicate inputs. [Checked resumption](lean/Proofs/Query/SearchCheckedStep.lean)
preserves both size checks around the operation. [Given inputs](lean/Proofs/Query/SearchGiven.lean)
use the path lengths checked by Rust at the tighter step allowance.
At any reachable search cursor the supplied and local cases preserve
the host history through successful delivery or the first denial,
given space for the program, request index, heap and supplied value.
[Ordinary operations](lean/Proofs/Query/SearchOperator.lean)
use the evaluator's checked writes at the current search memo.
[Checked search](lean/Proofs/Query/SearchChecked.lean) composes both
paths from the fixed memo to the last join. The [prefix proof](lean/Proofs/Query/SearchPrefix.lean)
counts the visited nodes and the next step against the rule's work.
[Search space](lean/Proofs/Query/SearchBudget.lean) derives branch
bounds from entry limits, including the actual memo and witness pool.
[Checked lookup](lean/Proofs/Query/LookupBudget.lean) carries the
decision's allocation history into that search. Only a pinned table
needs a row bound. The shared rule budget supplies it. The caller still
owes the entry byte limits and host storage invariants. Public query
and required still use the direct entry.

[Strict folds](lean/Proofs/Query/FoldBudget.lean) carry the same history through
the initial indexes, optional value search, join and distinct operand reads.
The search returns a bound on the heap it actually built. That bound pays
for the join. [Operand construction](lean/Proofs/Query/FoldOperandWrites.lean)
starts from the actual node, preserves duplicates and selects the unit
row in the owning instance. The first reservation can stop the call.
On success its cost precedes every fold reservation. Public dispatch
still uses the direct host.

[Member projection](lean/Proofs/Query/ProjectChecked.lean) borrows
the instance IDs and builds one vector of member places. The checked
helper carries the caller's allocation history through frame creation,
missing members, joins and distinct reads. On suspension it returns the
first missing member and appends the remaining misses in order, including
repeated rows. For layouts that fit, refusal identifies the allocation
and the prefix the host accepted. The enclosing search and projection
pass that history through their combined dispatch.

[Ordered demand](lean/Proofs/Query/SearchResumeWrites.lean) stops at
the first empty set of outcomes. Earlier missing operands remain in
encounter order, including duplicates. The [distinct operand
index](lean/Proofs/Query/DistinctWrites.lean) uses both frame and
expression. Its first allocation, index growth and output writes follow
the caller’s history. The enclosing list and Boolean rules use direct
storage until the checked dispatch reaches them.

The [decision scans](lean/Proofs/Query/RustDecide.lean) count readable
operands backwards without allocating a suffix table. Both the abstract
step and the pending-element walk reuse that count for `find`. A position
can supply the result exactly when it lies in the readable prefix, its
condition can be true and its element can be forced. This removes a scan
of every preceding condition at each position. The bound concerns this
decision over already gathered conditions.

For `and`, `or`, `any` and `all`, the [junction scan](lean/Proofs/Query/JunctionScan.lean)
records each readable operand in order. It joins each possible Boolean
only once. Two [violation flags](lean/Proofs/Query/RustLists1Join.lean)
suffice for the abstract closure. The evaluator still preserves the
individual causes. The [operand copies](lean/Proofs/Query/JunctionWrites.lean)
and [Boolean writes](lean/Proofs/Query/JunctionPayment.lean) each preserve
the caller’s allocation history. The [complete junction call](lean/Proofs/Query/JunctionChecked.lean)
also covers the optional list read, an empty scan and publication of the
joined result. It agrees with direct execution or identifies the first
refused allocation under the declared layout bounds. The [Boolean dispatcher](lean/Proofs/Query/AndOrChecked.lean)
includes operand storage, first-occurrence indexing and result construction
for `and` and `or`. The outer abstract step still uses the direct host.
The checked row builder reserves both output vectors before traversal.
Each occurrence keeps its own one-based position, including repeated
thunks. `Collector.checked_element_places` proves that every successful
row extends the incoming allocation history and that a refusal stops
at the requested row or buffer. `StrictHost.checked_quantifier` composes
row construction with the Boolean scan for `any` and `all`. On success
or suspension it proves the same reads, result and first missing operand
as the direct call. A refusal identifies a particular allocation after the
caller’s prefix. The enclosing list dispatch still uses the direct host.

`first` and `last` pass the same host through the search, selection,
forcing and gathering. `MergeHost.checked_force` proves that selecting
a ready or pending thunk preserves the incoming history on success
and identifies a stopped copy on refusal. The direct host keeps the
existing end-selection semantics and size bound. `StepAt.checked_end` connects the checked search,
row selection, merge and reads to the same end-selection contract.
Each scanned list adds at most two heap cells and two read places.
With room for those additions and the search, a refused allocation
identifies the first denied request after the caller’s prefix. The
outer dispatcher supplies these bounds and routes its host.

For `find`, the checked call builds row frames, scans predicates in
order, retains possible matches, and merges selected results and
violations. Missing reads suspend the call. A completed scan with no
match pays for the final failure. The first refusal stops the call
with the history of the preceding writes. The temporary indexes for a
predicate violation use the same host. The outer dispatcher must
supply the row, candidate and heap bounds.

For `filter`, `sort`, `sum` and `product`, `checked_elementwise` covers
row creation, queued misses, the search with the list fixed, and the
ordered merge of reads and violations. Successful row creation gives
exactly the same places and heap as the direct call. `StepAt.body_space`
derives the search allowance from the rule bounds and the layout limits
after row creation. The outer list dispatcher supplies those
limits and calls the checked operations.

For `unique` and `index`, `StepAt.checked_keyed` carries one allocation
history through candidate rows, key reads, duplicate removal, first
witnesses and the final search. A stop within the assumed layout bounds
identifies a refused allocation. The search uses the heap and memo left by
the scan. The caller supplies the row and layout bounds and selects
the checked operation.

For all eight list operators with a body, `StepAt.checked_body` connects
the initial list read, possible list violation, pinned row scan and map
search to one allocation history. Within the stated layout bounds, the
checked call returns the specified result and pending operands or identifies
a refused allocation.

The outer dispatcher now passes one host to every operator. `dispatch_eq`
proves the granting specialization preserves the ordinary step, including
suspension and pending operand order. `checked_abstract_step` covers every
expression form, including elements, given inputs, list and key operations,
junctions and projections. With the stated host and layout premises, a
step preserves its allocation history and returns the specified result
or identifies the first denied growth. The world still selects the direct
allocator and must supply the checked host and establish the layout bounds.

The checked place and read tables now charge each index and vector growth
against the incoming history. An existing place retains its ID without
allocating. A fresh place gets an empty record with seven independent
indexes. Record copies and joins propagate refusal through every field.
The world now uses these operations for interning, ordinary reads and
previous-round reads. The proofs cover the four parallel vectors, the
previous-round record, scheduling and copies. The table gains at most one
place per insertion. Record reads require the caller's layout and size
bounds.

Under the host and layout hypotheses, `checked_world_astep` covers the
retry loop from the saved operand reads through each dispatch, including
partial batches and copies of pending requests. Each growth preserves the
paid prefix or stops at the first refusal. A missing operand adds at most
one place. A retry continuing with finished operands adds none.

Under the rule layout bounds, `checked_step_of` covers ordinary dispatch
and accepting projection from a top operand. Projection borrows the ordered
instance IDs and carries the host from the initial operand read through
the possible row, each member read and the join. It adds at most one row
cell, then at most one frame and one place per instance. The proof covers
scheduling previous records, retaining nonempty current reads, suspension
and the first refused allocation.

`checked_rule_inputs` covers the representative copy, the ordered read IDs
and creation of the element and family tables. A scan adds at most one
slot per read, even across retries. A hit reuses its slot. The proof
tracks the host through partial scans and failure of the final allocation.
`checked_instances` and `checked_named` cover ordered instance IDs and
named factors, including repeated occurrences. `checked_follow_round`
covers one round of a supplied path walk through cache growth, shape
checking, route construction, a possible visit and memo insertion.
`checked_met_on` covers the separate memo of entries read by the
finished paths in first-read order. `checked_follow_alone` composes
these rounds through completion and preserves the exact memo order,
including cache hits. Under the stated layout and host conditions it
returns the direct result or stops at the first refusal.

The instance walk threads the host through the path cache, application
and row scans, read sets, ways and reached instances. Its direct execution
preserves the walk semantics and size bounds. Under the slot and layout
hypotheses, `WalkHost.walk_step` checks applications, labels and positions.
`WalkHost.walk_loop` follows the first denial through the remaining path,
including a successful index insertion followed by a refused walk slot.
`WalkHost.checked_walk` includes the
initial root, the nearest cached ancestor and the complete segment loop.
It preserves the caller’s allocation history across each of these steps.
The rule helpers, computation and public closures pass on the same host.

For missing keys, `lookup_candidates_storage` bounds distinct matching
instances by matching rows. `finished_instance_reads` charges the recorded
reads at each place. `Ran.retry_storage` bounds a retry with the instances
asked for at that place. `retryCost_bound` relates it to the uniform ceiling.
Both global work formulas use this per-place retry charge.

[Public inspection completeness](lean/Proofs/Veto/PublicDemand.lean)
relates both returned key sets to independent evaluation witnesses and
to refinement for every guard set. It applies to an inspection at a root
over numeric literals, Boolean or numeric inputs without defaults,
references in the root definition, strict primitives, stated violations
and nested inspections. It does not assert completeness for an arbitrary
choice, lookup, list or projection.

The [guarded fragment](lean/Proofs/Query/GuardedExact.lean) proves exact
relevance and necessity at empty input for one repeated root guard with
independent choices. The [strict cases](lean/Proofs/Query/GuardedRegressions.lean)
also cover partial requests. [Inspection](lean/Proofs/Query/InspectionExact.lean)
has exact input sets for scalar probes over strict operations, named
references, stated failures and nested inspections on accepted partial
requests. In particular a discontinued price makes the product
independent of a missing quantity for relevance, while an inspection
of that product still needs the quantity.

For a singleton choice, `SelectedDemand` requires a reachable immediate
read of the guard or of a viable arm. The reachability test matters when
a supplied guard excludes the only viable arm. The semantic proofs cover
shrinking, relevant sources, agreement on the value and permanent failure.
For pending queries, the solver checks viability against the receivers
possible under the current request. It keeps existing place IDs and
finished records. For a single choice, a source must be reachable through
a viable immediate read. The separate mandatory-input pass uses the
accepting world. Both distinguish an empty set of keys from a value that is
impossible by the form of the expression (`CanValueFor`). A value that is
impossible for another reason is not recognised: `query` keeps the guard of
`1 / i` with `i = 0` supplied (`Answering.supplied_zero_query`). The six strict cases and the indirect reference case expect only
the guard. Both algorithms now split on repeated concrete guards one at a time.

`queryCost_le_widening` bounds selection and both traversals by the
original widening allowance. `queryRefines_widening` gives the return
guarantee under that allowance. In the 62-level example, clearing the
request would expose a binary tree of receiver paths through a first-row
projection. `RowFork.no_accepting_solution` rules out an indexed accepting
solution. `RowFork.query_returns` proves that preparation, total evaluation
and the actual query succeed on 64 bits. Focused Lean checks passed for
these claims. The public query proof uses the same widening allowance.

The planner charges the maximum row argument width across members.
The planner width proof and its 64-bit bound passed against the updated
extraction. The checked unit span proof now composes matrix copying,
column reduction and target divisibility through `try_nameable_units`
under the host layout and unit-work hypotheses. The checked
`WalkHost.global_reads` proof carries the same allocation history through
selection, the instance walk and cache publication. It includes cache hits
and empty selections. The public calls pass their host through the traversal.

The unit walk preserves the host history through frame creation, size
reads, place insertion and the ordered traversal of unit factors.
The separate path traversal proof covers copying the initial set and
growing both visited ways and result places. The checked query and required
callers preserve refusal through the traversal.

[Composite keys](lean/Proofs/ListRestorationKeys.lean)
and [recursive totals](lean/Proofs/ListRestorationTotals.lean) now have Rust implementations. The combined correspondence
proof is in progress. Recursive rows capture owner members as lazy
arguments. Each sibling keeps its own input path. Concrete and wildcard
rows need separate proofs because the latter can denote different rows.

The [path test](lean/Proofs/Query/PathRounds.lean) intersects each
source pattern with the candidate path directly. It avoids enumerating
combinations of wildcard positions. Different places can witness
different rows. [PathDemand](lean/Proofs/Query/PathDemand.lean)
covers relevant inputs, shrinks under extension and preserves agreement
on values. Lean proves exactness for the scalar trees and both strict
veto cases. The [graph proof](lean/Proofs/Query/SelectedGraph.lean)
requires correct per-place summaries and selection by the test.
[Conditional decisions](lean/Proofs/Query/ConditionDecision.lean)
derive both tests from the pending paths and mandatory answers for each
place in a total answer. The empty key identifies the universal mandatory
result. [Forwarding flags](lean/Proofs/Query/ConditionFlags.lean)
follow names and actual bindings once in memo order. The flags stay valid
when the request changes. Each guard decision uses a reverse index.
[The queue](lean/Proofs/Query/PatternBudget.lean) issues a place
at most once and counts duplicate arguments separately. Its waiting and
processed entries together fit the number of places. Each exclusion pass
sends at most one notification per indexed edge.
[The checked mandatory loop](lean/Proofs/Query/ConditionMandatory.lean)
proves the Rust decision for one key across a list of guards. It requires
correct starting bits and guard indices, the total memo and the stated
host and layout hypotheses. Success preserves the heap and continues
the paid allocation history. Refusal identifies a denied allocation.
[Candidate coverage](lean/Proofs/Query/ConditionCandidates.lean)
proves that testing the empty path and the keys of finite answers suffices.
[Column construction](lean/Proofs/Query/ConditionColumn.lean)
derives the starting bits from indexed accepting sets.
[The accepting solution](lean/Proofs/Query/ConditionSolved.lean)
supplies a region closed under mandatory reads. [Collection](lean/Proofs/Query/ConditionCollect.lean)
returns All or an ordered selection of distinct keys, preserving earlier
allocation decisions. [The schedule bound](lean/Proofs/Bounds/ConditionStorage.lean)
allows at most `2 × (C + 1) × (G + 1)` passes for C candidate keys and
G guard identities. Each pass visits at most the registered reverse edges.
Both public Rust mandatory calls use the finished rows and split on
repeated conditions. `required_call` proves the direct result represents
`Required` and preserves the earlier 64-bit completion bound.
`RequiredHost.public_required` and `required_after_total` also cover the checked call.
The host supplies fresh bitmaps and vectors of reverse row headers.
The proof derives their capacity from the existing memo and solver bounds.
It preserves the exact key order on success and the prefix of host requests
through the first denied allocation on refusal. The checked continuation starts from the actual total memo.
Both Rust query entries retain the widening solution from Pending. They
exclude a label only when the solution rules out its contribution, with
separate cache entries for root inputs and row inputs. The filter keeps
the order of the surviving graph paths. The full build and the kernel
replay cover the guard passes, cache and in-place compaction, the public
callers and their space guarantees.

[Entry selection](lean/Proofs/Query/SelectEntry.lean) starts at the entry
for an ordinary viable expression. For a single choice it starts at reachable,
viable immediate reads. A blocked entry has no starting place. The [empty-request and concrete-key theorems](lean/Proofs/Theorems.lean)
separate coverage of relevant inputs from coverage of missing sources. For a
concrete key, semantic relevance implies membership in the returned graph.
Membership implies an unsupplied input at a pending site. Agreement on
the empty query's dependencies preserves the value or absence of a value.

`queryCost` and `requiredCost` are formulas of finite numbers of the call: the places, frames and
instances that the rules can make, the runs of a rule, and what a run costs
([`Specification/Link/Works.lean`](lean/Specification/Link/Works.lean)). That a place or an element
counts only when the rules can make it is part of their definition (`MadeP`, `MadeF`, `Element`).
They are upper bounds, not what a run really uses.

[Checked dependency space](lean/Proofs/Query/DependencySpace.lean)
gives two per-vector slot bounds after total evaluation. `querySlots`
covers unit rows, expression arity, the walk and its edges, the heap and
the extra global read reserve. `requiredSlots` also covers one inspection
mark per entry. The count is independent of memo order. For an existing
response, add the cells retained above the initial request allowance.
[TotalResult.cells](lean/Proofs/Machine/TotalRun.lean) bounds the actual
checked traversal. `checked_dependencies` supplies its memo, heap bound
and host history to either dependency call. Under the host
and layout contracts, `query_after_total` and `required_after_total` carry the
caller's history to a specified answer or an actual refusal. These are
bounds for individual vectors. They do not predict peak process memory.

[Dispatch space](lean/Proofs/Bounds/DispatchBytes.lean) sets one search
capacity for a round. It includes the largest supplied payload readable at
a place in the round, the maximum list width times the key arity, the
program and the request index. The vector byte bound covers operands,
witnesses, memo entries, strict reads, candidates and heap writes.
`wideningStorageOfBytes` and `acceptingStorageOfBytes` derive the
per-place layout obligations from the host contracts and a slot and byte
check for the applicable world.

Without a premise on the work of the answer,
[`Proofs/Unbounded/Eval.lean`](lean/Proofs/Unbounded/Eval.lean) states that `eval`
(`eval_returns`), `sweep` (`sweep_returns`) and the checked root evaluator (`checkedRoots`,
`admitted_runtime`) return the specified answer or a stop. A `Refused` or `Layout` stop of the
checked call is an allocation of the run that the host denies or that asks at least half of the
address space (`rootStop_refused`, `rootStop_layout`). An `Index` stop of the checked call is a
stack of pending places whose next index the word does not hold (`rootStop_index`), or a check of
what the run holds (`Found`: the cells of the heap, the entries of the memo, the rows of an
operand, or the reads and the supplied value of one place). The direct `eval` states the stop of
its stack with the entries of the answer, and the stop of `sweep` names no length.
`checkedEvaluation` of that file, which includes intake and the reservation of the root cells, has
no premise on a size either. The reservation stops for the indices only when the cells of the
request with the members of the root have no index left (`root_space_ends`,
[`Proofs/Unbounded/RootSpace.lean`](lean/Proofs/Unbounded/RootSpace.lean)). The figures of this
section are bounds for the statements with a premise (`completes`, `Returns`): below them the proofs
guarantee the answer. Above them `eval`, `sweep`, `total`, `explain`, `query` and `required` still
return the answer or a stop.

The following figures use the widening allowance. Pending selection reuses
the widening solution and needs no separate accepting pass. The example uses a 64-bit invoice with every price and quantity supplied (a sum over price
times quantity per line). The limit is a work of `2^58`, about 2.9 * 10^17. The numbers are worked out
from the formulas outside Lean.

| Lines | `query` | `query`, prices with one unit | `eval`, `total` |
|---|---|---|---|
| 1,000 | 1.0 * 10^10 | 1.0 * 10^10 | 2.6 * 10^8 |
| 10,000 | 9.9 * 10^11 | 1.0 * 10^12 | 2.6 * 10^10 |
| 1,000,000 | 9.9 * 10^15 | 1.0 * 10^16 | 2.6 * 10^14 |
| 5,000,000 | 2.5 * 10^17 | 2.5 * 10^17 | 6.6 * 10^15 |

The [retry proof](lean/Proofs/Bounds/Retry.lean) bounds the number of
instances a lookup can ask for. The [cost comparison](lean/Proofs/Query/StableWideQueryCost.lean)
proves that the weighted bounds are no larger than the previous bounds.
`queryCost_saving` and `requiredCost_saving` quantify the reduction from the
candidate count at a place. Widening pays this charge once across the
two closures. The accepting solver accounts for restarts. The invoice
figures above do not establish the bounds for arbitrary keyed tables.

With one price missing the numbers are the same. `required` follows the empty request, so `requiredCost` is
about 2.8 * 10^8 for any number of lines; the work of `total` is added to it.

With a declared key, `unique` or `lookup` the rules read more places. The number of lines up to which
the proof guarantees an answer of `query`, estimated from the same formula with the places, reads and runs of
each program counted by hand:

| Invoice, everything supplied | Lines |
|---|---|
| as above, no key | 5,300,000 |
| lines with a declared key | 3,000,000 |
| and `unique` over them | 2,900,000 |
| each line looks up its price in a table of as many rows | 2,200,000 |
| each line looks up its price in a table of 1,000 rows | 2,900,000 |

| One key of a lookup missing | Lines |
|---|---|
| table of 1,000 rows | 770,000 |
| table of 10,000 rows | 240,000 |
| table of as many rows as lines | 70,000 |

The last table uses the uniform retry allowance. A missing key can leave
every row possible at its lookup. The per-place proof reduces the charge
elsewhere. These estimates do not measure that improvement.

**Sizes in the specification:** a request has no count that is a limit (`Ctx.requestWork`). A
program is valid when its counts are below the `2^32` of its data format (`Program.Counted`), on every
machine. The expressions are counted as the source shows them: one that is used at two places counts
twice, because the data format and the explanations hold one entry for each place. That the machine has
room for the program is a premise of the laws about steps (`ExprRoom`, `MeasureRoom` in
[`Steps.lean`](lean/Specification/Link/Steps.lean)). On a 64-bit machine it follows from the counts
by `planWork_room64`. The step proofs obtain their bounds from `Program.Fits`. On a 32-bit machine
a program without room is still valid. The planner can stop before it examines the rules.
`Reason.dimensionTooLarge` is a typing rule that `plan` reports, and `Value.DimBounded` a premise of
the rules that follows from it: no request and no evaluation can meet the limit, and no theorem about a
call speaks of it.

## What functions that meet `Answering` give

All in [`Proofs/Theorems.lean`](lean/Proofs/Theorems.lean), for any functions that meet
`Answering`.

| Theorem | State |
|---|---|
| `Answering.eval_law`, `Answering.sweep_law`, `Answering.total_law` | proven |
| `Answering.evaluation_entries`, `Answering.sweep_entries`, `Answering.total_entries` | proven |
| `Answering.explain_placed`, `Answering.explain_swept` | proven |
| `Answering.query_exact`, `Answering.required_exact` | proven |
| `Answering.mandatory_inputs`: every key that `required` returns is supplied in every request that gives the place a value | proven (2026-12-20) |
| `Answering.empty_request`, `Answering.empty_query`, `Answering.empty_unchanged` | proven |
| `Answering.optional_row` | proven |
| `Answering.list_dependencies` | proven (2026-12-19, `Proofs/RequiredInputs.lean`) |
| `Answering.open_at_key` | proven (2026-12-19, `Proofs/ConcreteDemand.lean`); holds also when a list may be missing, so that premise is gone |

These are restated on 2026-12-18 for runs that may stop: where the earlier statement spoke of the
value of a function, the new one speaks of what the run returned.

## The calls that the runtime makes

In [`Proofs/Runtime.lean`](lean/Proofs/Runtime.lean), without limits:

| Theorem | State |
|---|---|
| `checkedPlan`, `checkedLists`, `checkedPrepared`, `checkedPreparation` | proven |
| `PlanRoom.checkedLoad`, `PlanRoom.checkedValidationTables`, `PlanRoom.checkedRowAdd` | proven for the Core calls |
| `checkedRoots`, `checkedRoots_growth`, `admitted_fits` | proven |
| `admitted_setup`, `admitted_runtime`, `admitted_total` | proven (2026-12-19) |
| `admitted_completion` | proven (2026-12-20) |
| `rootDependencies` (`query` and `required` at the roots, on the heap that the runtime keeps) | proven (2026-12-20) |

`total` and `explain` on the heap that an evaluation leaves are proven in
[`Proofs/Machine/Extend.lean`](lean/Proofs/Machine/Extend.lean) (`total_from`, `explain_eval`).
On that heap a call may stop for the cells the heap already holds plus the work of its answer.

`rootExplain` and `checkedRootExplain` are replaced by `explain_eval`.

Dropped because they only spoke about a limit or a size: `finite_answers_of_reports`,
`admitted_root_stop`, `admitted_roots` (stack bound `2^30`), `admitted_restart`,
`mandatory_preservation`, `recursive_known`, `query_graph_weight`, `query_graph_weight_with_paths`,
`query_graph_sizes`, `key_graphs_with_paths`, `numericCapacity`, `heapBytes`, `queryBytes`,
`requiredBytes`, `queryStateBytes`, `answerWithinBound`, and `lengthSoundness` (the planned lengths of
lists, which the program no longer has; its part about types is `frameSoundness`). The bound on the size of a key graph and the byte bounds
per vector are the two public guarantees that were given up when the limits were removed.

## The theorems of the specification

Proven, and in the axiom report with Lean's axioms only:

| # | Theorem | Lean |
|---|---|---|
| 1 | Type soundness | `typeSoundness`, `frameSoundness` |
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
| 11 | A `required` key left unsupplied gives no value | `unavoidable`, `optional_row`, `QueryDepthW.Fix.fix_existsA` |

Narrowed on 2026-12-18 and kept (2026-12-19): the reach part of `EmptyQuery.bounds`,
`EmptyQuery.all_requests` and `EmptyQuery.static_union` holds for keys whose rows are on paths of
sites (`Ctx.RowsSited`). No other key is a key of a request (`Ctx.Intake`), and `SourceDemand` and `Known`
hold no other key, so the parts of these theorems about `SourceDemand` and `Known` have no such
premise.
