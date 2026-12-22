# Verified Lemma Core: state of the proofs

Lean proves [`answering`](lean/Proofs/Theorems.lean) for the extracted Rust Core on both
32-bit and 64-bit targets. The [contract](lean/Specification/Ir/Answering.lean) covers the answers
and the index checks of planning, preparation and execution. This includes the 32-bit index
width used by WebAssembly. It assumes the host grants allocations. The [completion work](../../PLAN.md)
addresses what happens when the allocator refuses a request.

The table below gives the last complete build after regenerating the Rust translation.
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
existing query coverage law still includes sources of mixed violations.
Compiler lowering awaits the replacement dependency laws.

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
the host grants the requests. [The work charge](lean/Proofs/Machine/Work.lean)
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
resolver of individual values, the mapping of public names to input indices
and unchecked writes inside individual steps remain outside this result.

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
returns the entries and ordered reads specified by `ExplainLaw`.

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
operand and eight bytes per ID. Sharing across chunks remains open.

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
each item in its original position, including repeated values. Checked
delivery of measured amounts, measured ranges and lists containing
these values remains open.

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
these bounds for evaluation and replay. Powers and approximate operations
still need separate allocation proofs.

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
The rounding and dispatch code in `math/approximate.rs` still calls the
direct wrappers. These proofs cover the enclosure functions individually.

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
