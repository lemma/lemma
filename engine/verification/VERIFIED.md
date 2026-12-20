# Verified Lemma Core: state of the proofs

This file lists every top-level theorem as proven or open. The state is from a build of `Proofs.Theorems`, `Proofs.Runtime` and `Proofs.Axioms` on
2026-12-20. A status report is which lines of this file changed.

The goal: the Rust core does what the [specification](lean/Specification/Ir/Answering.lean) says,
for a specification without limits. That is the theorem `answering` in
[`Proofs/Theorems.lean`](lean/Proofs/Theorems.lean). It is **proven**.

## Counts

| What | Count |
|---|---|
| Theorems in the axiom report ([`Proofs/Axioms.lean`](lean/Proofs/Axioms.lean)) | 311 |
| of these: proven (Lean's axioms `propext`, `Classical.choice`, `Quot.sound` only) | 311 |
| of these: open (depend on `sorry`) | 0 |
| Lean files under `Proofs` | 1284 |
| of these: used by the theorems above, and built | 1284 |

The 428 files that the theorems did not use were removed on 2026-12-20. They were written for the Rust
with limits and are in commit `52d452ff`. On the same day the proofs that no theorem of the report uses
and the second copies of a statement were removed from the other files: 348,586 lines became 329,025.

The report had 591 theorems on 2026-12-19. The 318 that went are the theorems of exact square roots
and of the graph of symbolic numbers (317), which went with the code they were about, and
`step_room_spec`, of a Rust function that is removed. 38 are new in the report: 34 that an earlier report had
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
| `Encode.intakeRefines` | `intake` takes exactly the requests of the plan, or stops for the work of the request; the empty request it always takes (`intake_empty`) | proven |
| `machineOfStep` | `eval`, `sweep`, `total` and `explain` return the answers of their laws, or stop for the work of the answer | proven (step 4) |
| `stepRefines`, `stepCursor_proof` | the rule of every place | proven |
| `queryCorrect`, `mustCorrect` | what `query` and `must` return is what `Needed`, `Known` and `Must` say, or they stop for the indices | proven (2026-12-19, `Proofs/Query/Contracts.lean`) |
| `queryWork`, `mustWork` | `query` and `must` do not stop when the machine has the indices of their work, `queryCost` and `mustCost` | proven (2026-12-20, `Proofs/Query/QueryWork.lean`, `Proofs/Query/MustWork.lean`) |
| `Encode.encodeExists` | every representable request has Rust data | proven |
| `faithful_δRust` | the working precision is faithful | proven |
| `determinism` | two answers agree | proven |
| `answersExist` | every request of a plan has an answer of each law | proven |

## When a run completes

Every call either returns the specified answer or stops because the machine has no indices left. The
theorems say when it does not stop: when 64 times the cells of the heap and the work of the call is
below `2^64` (on a 32-bit machine `2^32`). `rustWorks` defines that work for every call: `requestWork`
for `intake`, `machineWork` for `eval`, `sweep`, `total` and `explain`, and the work of `total` plus
`queryCost` or `mustCost` for `query` and `must`.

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
(`ExprRoom.of_platform64`); on a 32-bit machine a program without room is still valid, and the request
stops for lack of room.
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
| `checkedRoots` | proven |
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
