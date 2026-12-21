# Verified Lemma Core: state of the proofs

Lean proves [`answering`](lean/Proofs/Theorems.lean) for the extracted Rust Core on both
32-bit and 64-bit targets. The [contract](lean/Specification/Ir/Answering.lean) covers the answers
and the index checks of planning, preparation and execution. This includes the 32-bit index
width used by WebAssembly. It assumes the host grants allocations. The [completion work](../../PLAN.md)
addresses what happens when the allocator refuses a request.

The counts cover the complete build after regenerating the Rust translation.
The allocation proofs below state which operations also handle a refusal.

## Counts

| What | Count |
|---|---|
| Theorems in the axiom report ([`Proofs/Axioms.lean`](lean/Proofs/Axioms.lean)) | 1017 |
| of these: proven (Lean's axioms `propext`, `Classical.choice`, `Quot.sound` only) | 1017 |
| of these: open (depend on `sorry`) | 0 |
| Lean files under `Proofs` | 1468 |
| of these: used by the theorems above, and built | 1468 |

The 428 files that the theorems did not use were removed on 2026-12-20. They were written for the Rust
with limits and are in commit `52d452ff`. On the same day the proofs that no theorem of the report uses
and the second copies of a statement were removed from the other files: 348,586 lines became 329,025.

The report had 591 theorems on 2026-12-19. The 318 that went are the theorems of exact square roots
and of the graph of symbolic numbers (317), which went with the code they were about, and
`step_room_spec`, of a Rust function that is removed. The report at `73bd1bb7` added 38, including 34 that an earlier report had
(commit `093fec61`, 898 theorems), `Answering.mandatory_inputs`, `frameSoundness`,
`suppliedOut_product` and `unitOut_product`. Of that earlier report 640 names no longer exist. Most
were about exact roots, the graph of symbolic numbers, the planned room, the limits, byte counts and the
size of key graphs. Some are stated again under another name, such as `evaluation_entries` as
`Answering.evaluation_entries`. The others were steps of proofs that are written again.

## Theorem 0: `answering`

`answering : Answering (rustFunctions rustWorks) rustWorks`

It is composed by `answering_of_refines` (proven) from these parts:

| Part | What it says | State |
|---|---|---|
| `Encode.newRefines` | the Rust builds its context from a request | proven |
| `planRefines` | `plan` accepts exactly the accepted programs and reports the others | proven |
| `listsRefines` | the list check is true exactly when no list is missing | proven (2026-12-19, `Proofs/ListsRefines.lean`) |
| `Encode.intakeRefines` | `intake` takes exactly the requests of the plan, or stops for the work of the request; it takes the empty request when preparation fits (`intake_empty`), always on 64 bits (`intake_empty64`) | proven |
| `machineOfStep` | `eval`, `sweep`, `total` and `explain` return the answers of their laws, or stop for the work of the answer | proven (step 4) |
| `stepRefines`, `stepCursor_proof` | the rule of every place | proven |
| `queryCorrect`, `mustCorrect` | what `query` and `must` return is what `Needed`, `Known` and `Must` say, or they stop for the indices | proven (2026-12-19, `Proofs/Query/Contracts.lean`) |
| `queryWork`, `mustWork` | `query` and `must` do not stop when the machine has the indices of their work, `queryCost` and `mustCost` | proven (2026-12-20, `Proofs/Query/QueryWork.lean`, `Proofs/Query/MustWork.lean`) |
| `Encode.encodeExists` | every representable request has Rust data | proven |
| `faithful_δRust` | the working precision is faithful | proven |
| `determinism` | two answers agree | proven |
| `answersExist` | every request of a plan has an answer of each law | proven |

## When a run completes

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
- Query and must charge the work of the total answer they inherit, plus `queryCost` or `mustCost`.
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
allocation decisions through the checked run. It covers those three buffers.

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
the host grants the requests. [The work charge](lean/Proofs/Machine/Work.lean)
adds one per input cell beyond the initial request allowance. It includes
unused paths. For encoded requests [the original bound](lean/Proofs/Machine/RootRoom.lean)
implies both the layout and work conditions. The combined guarantee does
not yet cover all writes during steps, the subsequent family run or the
construction of the runtime input.

[Source sharing](lean/Proofs/Heap/SourceSpan.lean) checks that the ordered
violation sources match the end of the last ID chunk exactly. A hit leaves
all chunks unchanged. [Placement](lean/Proofs/Heap/Place.lean) and
[the chunk bound](lean/Proofs/Heap/PlaceChunks.lean) cover both reuse and
copying. The proof does not bound temporary source merges or guarantee
sharing across chunks.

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

Other vectors still grow through ordinary Rust allocations. Exhausting physical memory can abort the
process. The full refusal guarantee and a work bound from program and request sizes alone remain open.

### Query and must

[Query semantics](lean/Specification/Ir/Query.lean) separate the inputs that can
enable a value from the inputs that can appear in an explanation. A witness for
`SemanticNeeded` exposes the missing key and has a successful completion for which
the key is indispensable. `SemanticMust` quantifies over all successful inputs.

[Strict coverage](lean/Proofs/StrictCoverage.lean) concerns explanation inputs.
A strict operation retains both a missing input and a final cause. Agreement on
the explanation inputs and Known preserves the full ordered outcome. Agreement
on the query inputs and Known must preserve the value or its absence.

[Conditional relevance](lean/Proofs/QueryNoCompletion.lean) bounds a single choice
by its guard and the source dependencies of alternatives that can succeed.
A stated violation rules out a value through strict operands and references.
A Boolean guard read at the missing source keeps its value in any completion
that reads it.

The unrestricted Rust query still returns all source dependencies. The tighter
algorithm and its correspondence proof remain open. The [empty-request and concrete-key theorems](lean/Proofs/Theorems.lean)
separate coverage of relevant inputs from coverage of missing sources. For a
concrete key, semantic relevance implies membership in the returned graph.
Membership implies an unsupplied input at a pending site. Agreement on
the empty query's dependencies preserves the value or absence of a value.

`queryCost` and `mustCost` are formulas of finite numbers of the call: the places, frames and
instances that the rules can make, the runs of a rule, and what a run costs
([`Specification/Link/Works.lean`](lean/Specification/Link/Works.lean)). That a place or an element
counts only when the rules can make it is part of their definition (`MadeP`, `MadeF`, `Element`).
They are upper bounds, not what a run really uses.

What that covers on 64 bits, for an invoice with every price and quantity supplied (a sum over price
times quantity per line). The limit is a work of `2^58`, about 2.9 * 10^17. The numbers are worked out
from the formulas outside Lean.

| Lines | `query` | `query`, prices with one unit | `eval`, `total` |
|---|---|---|---|
| 1,000 | 1.0 * 10^10 | 1.0 * 10^10 | 2.6 * 10^8 |
| 10,000 | 9.9 * 10^11 | 1.0 * 10^12 | 2.6 * 10^10 |
| 1,000,000 | 9.9 * 10^15 | 1.0 * 10^16 | 2.6 * 10^14 |
| 5,000,000 | 2.5 * 10^17 | 2.5 * 10^17 | 6.6 * 10^15 |

With one price missing the numbers are the same. `must` follows the empty request, so `mustCost` is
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

When a key is missing, the lookup may be any row of the table. The formula then counts every row as an
outcome of every place, not of the lookup alone, so the last table is far below what the Rust needs.

**Sizes in the specification:** a request has no count that is a limit (`Ctx.requestWork`). A
program is valid when its counts are below the `2^32` of its data format (`Program.Counted`), on every
machine. The expressions are counted as the source shows them: one that is used at two places counts
twice, because the data format and the explanations hold one entry for each place. That the machine has
room for the program is a premise of the laws about steps (`ExprRoom`, `MeasureRoom` in
[`Steps.lean`](lean/Specification/Link/Steps.lean)). On a 64-bit machine it follows from the counts
by `planWork_room64`. The step proofs obtain their bounds from `Program.Fits`. On a 32-bit machine
a program without room is still valid. The planner can stop before it examines the rules.
`Reason.dimensionTooLarge` is a typing rule that `plan` reports, and `Value.DimBounded` a premise of
the rules that follows from it. The reasons are in section 8 of [the archived plan](../../archive/NO_LIMITS_PLAN.md).

## What functions that meet `Answering` give

All in [`Proofs/Theorems.lean`](lean/Proofs/Theorems.lean), for any functions that meet
`Answering`.

| Theorem | State |
|---|---|
| `Answering.eval_law`, `Answering.sweep_law`, `Answering.total_law` | proven |
| `Answering.evaluation_entries`, `Answering.sweep_entries`, `Answering.total_entries` | proven |
| `Answering.explain_placed`, `Answering.explain_swept` | proven |
| `Answering.query_exact`, `Answering.must_exact` | proven |
| `Answering.mandatory_inputs`: every key that `must` returns is supplied in every request that gives the place a value | proven (2026-12-20) |
| `Answering.empty_request`, `Answering.empty_query`, `Answering.empty_unchanged` | proven |
| `Answering.optional_row` | proven |
| `Answering.list_dependencies` | proven (2026-12-19, `Proofs/RequiredInputs.lean`) |
| `Answering.needed_at_key` | proven (2026-12-19, `Proofs/ConcreteDemand.lean`); holds also when a list may be missing, so that premise is gone |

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
| `rootDependencies` (`query` and `must` at the roots, on the heap that the runtime keeps) | proven (2026-12-20) |

`total` and `explain` on the heap that an evaluation leaves are proven in
[`Proofs/Machine/Extend.lean`](lean/Proofs/Machine/Extend.lean) (`total_from`, `explain_eval`).
On that heap a call may stop for the cells the heap already holds plus the work of its answer.

`rootExplain` and `checkedRootExplain` are replaced by `explain_eval`.

Dropped because they only spoke about a limit or a size: `finite_answers_of_reports`,
`admitted_root_stop`, `admitted_roots` (stack bound `2^30`), `admitted_restart`,
`mandatory_preservation`, `recursive_known`, `query_graph_weight`, `query_graph_weight_with_paths`,
`query_graph_sizes`, `key_graphs_with_paths`, `numericCapacity`, `heapBytes`, `queryBytes`,
`mustBytes`, `queryStateBytes`, `answerWithinBound`, and `lengthSoundness` (the planned lengths of
lists, which the program no longer has; its part about types is `frameSoundness`). The bound on the size of a key graph and the byte bounds
per vector are the two public guarantees that
[the plan to remove the limits](../../archive/REMOVE_LIMITS_PLAN.md) gives up.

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
| 11 | A `must` key left unsupplied gives no value | `unavoidable`, `optional_row`, `QueryDepthW.Fix.fix_existsA` |

Narrowed on 2026-12-18 and kept (2026-12-19): the reach part of `EmptyQuery.bounds`,
`EmptyQuery.all_requests` and `EmptyQuery.static_union` holds for keys whose rows are on paths of
sites (`Ctx.RowsSited`). No other key is a key of a request (`Ctx.Intake`), and `Needed` and `Known`
hold no other key, so the parts of these theorems about `Needed` and `Known` have no such
premise.
