# Verified Lemma Core: state of the proofs

Lean proves [`answering`](lean/Proofs/Theorems.lean) for the extracted Rust Core on both
32-bit and 64-bit targets. The [contract](lean/Specification/Ir/Answering.lean) covers the answers
and the index checks of planning, preparation and execution. This includes the 32-bit index
width used by WebAssembly. It assumes the host grants allocations. The [completion work](../../PLAN.md)
addresses what happens when the allocator refuses a request.

## Counts

| What | Count |
|---|---|
| Theorems in the axiom report ([`Proofs/Axioms.lean`](lean/Proofs/Axioms.lean)) | 436 |
| of these: proven (Lean's axioms `propext`, `Classical.choice`, `Quot.sound` only) | 436 |
| of these: open (depend on `sorry`) | 0 |
| Lean files under `Proofs` | 1322 |
| of these: used by the theorems above, and built | 1322 |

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
index and layout bounds and that the host denied. The runtime's checked root stack has a separate
[proof](lean/Proofs/Runtime.lean) for either width. Given the host's layout and growth contract and a
frame of at most 24 bytes, a stack stop when evaluation work fits requires a denied allocation.

After the initial count, the runtime requests one word per annotation node, space for one
entry per member annotation and an index of twice the member count plus one word. An empty
vector requests no storage. The [counting proof](lean/Proofs/Plan/RoomStorage.lean) covers
every push and duplicate key, for words of up to eight bytes and entries of up to four words.
Planning reuses the counting index for all definitions. Application discovery reads the stored
occurrences. [`indexed_walk`](lean/Proofs/Plan/CheckedCalls.lean) proves that the reused index
gives the same occurrence walk as a fresh index.

After a successful room check, planning reserves one vector header per definition.
The [report loop](lean/Proofs/Plan/ReportsShared.lean) writes one header at each definition
index in order. For each definition, planning reserves one root per member and one per unit
row. [`collect_checked`](lean/Proofs/Plan/CheckedCalls.lean) follows those requests in order.
An empty definition needs no root allocation. A refusal stops the loop before it writes to
that buffer. The proofs assume the host reports fresh vector layouts and implements the
machine's grant decisions.

For these buffers, [`preparation_grants`](lean/Proofs/Plan/CheckedCalls.lean) proves that a plan
which passes the ordinary checks produces the same prepared value exactly when the host grants
the requests across all three calls. [`checkedPreparation`](lean/Proofs/Runtime.lean) connects
the successful calls to the context used by evaluation. The host may reserve spare capacity.

The [occurrence walk](lean/Proofs/Plan/CheckedWalk.lean) appends each visit directly to
one output per definition. Each root starts with a fresh stack. Children reuse inactive slots
before growing the stack. The [child proof](lean/Proofs/Plan/CheckedChildren.lean) covers
reverse push order and missing operands. Reading children by position needs no temporary
vector. The [allocation schedule](lean/Specification/Ir/WalkGrowth.lean) assumes the host
reports the specified capacity at each push. It skips requests when spare capacity suffices.
The layout bounds allow five machine words per root, 32 bytes per occurrence and 24 bytes
per vector header.

The [application count](lean/Proofs/Plan/ApplicationCount.lean) is the exact number of
entries written after the traversal. Every intermediate write stays within that reservation,
including repeated applications of the same expression. An application occupies at most six
machine words. The 32-bit proof uses the measured index bound. The 64-bit proof uses the
annotation format bound already required by the public planner contract.

The [planner facts proof](lean/Proofs/Plan/CheckedFacts.lean) covers argument labels and
member flags, including each table header and each row. The [successor graph proof](lean/Proofs/Plan/CheckedEdges.lean)
follows insertions into each definition's own edge vector. Empty rows request no element storage.

[Sealing and cycle detection](lean/Proofs/Plan/CheckedSeal.lean) reuse two buffers across
definitions. The [queue invariant](lean/Proofs/Plan/AcyclicBfs.lean) bounds every prefix by the
number of definitions. [Report locations](lean/Proofs/Plan/SpotStorage.lean) fit a reservation
that counts all member and size declarations, even when some repeat. The
[declaration index](lean/Proofs/Plan/DeclarationStorage.lean) reserves one entry per member
and twice that many slots plus one. Duplicate labels retain the first entry. The
[planner host contract](lean/Proofs/Plan/CheckedCalls.lean) relates these reservations to
actual element widths and the host's capacity and growth decisions.

[Operand reads](lean/Proofs/Plan/OccParts.lean) in the planner use the node directly.
The indexed reader agrees with the ordered list of operands, including on nodes awaiting
validation. [Preparation](lean/Proofs/Encode/New.lean) interns each unit size as it visits
the declaration. The expression table grows by at most one node per row. Previous indices
remain valid across rows, tables and definitions, and a repeated pair has a unique index.

Other vectors still grow through ordinary Rust allocations. Exhausting physical memory can abort the
process. The full refusal guarantee and a work bound from program and request sizes alone remain open.

### Query and must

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
