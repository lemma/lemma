# Plan: `answering` on every machine, and when a call completes

The five phases below govern work after checkpoint `5ef2af26`. Retain the completed 32-bit proof, including wasm32, and every existing 64-bit return guarantee.
The finished plans are in `archive/`.

**Rules:**

- Specification first, then the Rust, then the proofs. A missing proof is `sorry`, and the axiom check
  stays red on it.
- Preserve all guarantees and tests except for the explicitly approved replacement of query
  coverage and directly conflicting contracts in phase 3, and the explicit all-final
  inspection case of theorem 10. Preserve ordinary propagation, theorem 7 and complete
  ordered explanations. Report any further discrepancy, its impact and status immediately.
- Proofs only. A test case does not stand in for a proof, in Lean or elsewhere.
- [`VERIFIED.md`](engine/verification/VERIFIED.md) says what is proven, at every commit.
- Design one public Rust interface for each capability. Change callers directly when that
  makes the interface clearer. Do not retain compatibility APIs.
- Every commit needs the permission of the user. No push.

## Implementation order

Complete theorem 2 across these phases. For any host decisions, each required growth must carry
the caller's allocation history forward. Before using a denied slot, stop cleanly. Only actual refusal
of required storage or justified index or layout exhaustion permits a stop. With grants and room,
return the specified result, including ordered diagnostics. Keep existing bounds valid throughout.

Follow the [veto design](VETO_RESTORATION_PLAN.md) within phases 2 and 3.
Begin with the outcome specification and proof audit. Finish evaluation safety
and sharing with inspection, then implement the dependency algorithms once
for the full language. Keep the compiler rejection until the Core operation
and dependency rules are verified. CLI work is deferred.

Batch related Rust changes for a single Charon and Aeneas translation.
Use focused Lean checks and targeted Rust tests during development.
Reserve full builds, suites, native and wasm32 Clippy, comprehensive
axiom checks and kernel replay for integration milestones and final
verification. Run an earlier check when a dependency or failure calls for it.

### 1. Planner safety and performance (P1/P2)

Measure parsing, lowering, admission and preparation separately before and after the changes.
Reuse the verified member and annotation indexes throughout planning. Keep the first match
and diagnostic order, including invalid programs. Complete report helpers and payloads, list
validation and preparation, including expression storage, hash slots and growth.

Phase 1 verification passed for the checked Core planner, list validation and
preparation. The compiler's constant validation and the runtime's row and source
indexes use the same checked storage operations. Lean covers the extracted Core
calls. Rust refusal tests exercise the adapters outside extraction. Evaluation
and explanation still need the phase 2 work, including constant evaluation.

#### Planner verification

Keep focused checks during development. For intermediate planner-only integration,
use the current extraction and run the following in `engine/verification/lean` inside
`nix develop`.

```sh
lake build Proofs.Plan.CheckedLoad Proofs.Plan.DiagnosticGrants Proofs.Plan.RowStorage
```

Include any affected modules outside those targets' dependencies. Run full integration
periodically, whenever changes cross subsystem boundaries, and at phase completion.
Keep all final verification, axiom checks and kernel replay.

#### Planner measurements

Release build on the same host, using the generators from `engine/tests/load_scaling.rs`.
For each size (500, 1000, 2500, 5000) run wide, deep and unless in that order. Create a fresh
Engine for each of four runs. Discard the first and take column medians in milliseconds.
Time `Engine::load` separately. Within `Engine::validate` time the bodies of
`Artifact::admit_with` and `Admitted::prepare_with` through return, including any repeated admission. The remainder includes catalog resolution, lowering,
evidence construction and plan teardown. This measures frontend work and does not establish a bound.

| Fixture at 5000 | Build | Parse/load | Lowering and overhead | Admission | Preparation |
|---|---|---:|---:|---:|---:|
| Wide | 5ef2af26 | 21.296 | 63.610 | 3958.981 | 6.295 |
| Wide | Indexed report roots | 21.324 | 66.806 | 2971.369 | 6.677 |
| Wide | Sparse type rows | 21.140 | 63.375 | 412.281 | 6.458 |
| Wide | Indexed ranking | 21.895 | 67.162 | 363.708 | 6.729 |
| Wide | Indexed duplicate labels | 23.708 | 75.051 | 253.420 | 6.749 |
| Wide | Indexed scope | 23.915 | 79.537 | 170.306 | 7.667 |
| Wide | Indexed member inference | 21.728 | 68.034 | 37.519 | 6.789 |
| Wide | Indexed given ranking | 21.800 | 66.788 | 28.852 | 6.513 |
| Wide | Indexed nested checks | 23.764 | 74.711 | 30.862 | 6.742 |
| Wide | Checked artifact indexes | 21.052 | 63.763 | 35.322 | 2.798 |
| Wide | Shared allocator and row indexes | 21.051 | 63.424 | 35.080 | 2.751 |
| Deep | 5ef2af26 | 9.926 | 23.928 | 425.567 | 1.930 |
| Deep | Indexed report roots | 9.739 | 23.123 | 329.245 | 1.885 |
| Deep | Sparse type rows | 10.354 | 23.724 | 41.116 | 1.690 |
| Deep | Indexed ranking | 10.547 | 26.991 | 36.617 | 2.081 |
| Deep | Indexed duplicate labels | 9.871 | 24.333 | 26.776 | 1.982 |
| Deep | Indexed scope | 11.204 | 30.790 | 20.044 | 2.887 |
| Deep | Indexed member inference | 9.965 | 24.930 | 9.525 | 1.876 |
| Deep | Indexed given ranking | 9.998 | 24.218 | 9.308 | 1.730 |
| Deep | Indexed nested checks | 11.151 | 27.027 | 9.841 | 1.950 |
| Deep | Checked artifact indexes | 9.982 | 23.946 | 11.436 | 0.678 |
| Deep | Shared allocator and row indexes | 9.527 | 22.823 | 11.241 | 0.656 |
| Unless | 5ef2af26 | 8.940 | 16.684 | 5.926 | 0.290 |
| Unless | Indexed report roots | 8.878 | 15.688 | 5.958 | 0.292 |
| Unless | Sparse type rows | 9.206 | 16.117 | 6.622 | 0.294 |
| Unless | Indexed ranking | 10.600 | 18.107 | 7.353 | 0.435 |
| Unless | Indexed duplicate labels | 9.312 | 16.715 | 6.649 | 0.300 |
| Unless | Indexed scope | 10.822 | 20.512 | 7.140 | 0.342 |
| Unless | Indexed member inference | 9.263 | 16.611 | 6.730 | 0.323 |
| Unless | Indexed given ranking | 9.130 | 16.176 | 6.434 | 0.295 |
| Unless | Indexed nested checks | 9.964 | 18.337 | 7.150 | 0.623 |
| Unless | Checked artifact indexes | 9.018 | 16.127 | 6.923 | 0.517 |
| Unless | Shared allocator and row indexes | 8.880 | 15.790 | 6.802 | 0.308 |

Type inference now creates a row only when it has a result to record for an expression.
At 2500, wide admission took 741.291 ms with indexed report roots and 99.315 ms with
sparse rows. Ranking uses the same first annotation as report assembly. Label validation
checks the first occurrence of each member. Scope checks use the declaration index for
names, argument labels and projections. Member inference now uses it for the declared
types of names, givens, application arguments and projected members.

At 2500 and 5000 wide rules, admission took 61.782 and 253.420 ms with indexed labels,
44.756 and 170.306 ms with indexed scope checks, and 15.363 and 37.519 ms with indexed
member inference. A separate scope run under load took 269.105 ms at 5000 and also
doubled parsing time. Ranking now resolves givens through the same declaration index. Nested scope, ranking and type checks use that index too. At 2,500 and 5,000
wide rules the corresponding admission times were 15.585 and 30.862 ms.
This run did not improve on the preceding measurement for these fixtures.

With checked artifact indexes, wide admission took 16.313 ms at 2,500 and
35.322 ms at 5,000. At 5,000, admission and preparation together took
38.120 ms for wide, 12.114 ms for deep and 7.440 ms for unless. These
measurements include concurrent frontend changes. All five release
load-scaling tests passed with the existing thresholds.

At 2,500 and 5,000 wide rules, admission with the shared allocator took
16.113 and 35.080 ms. Preparation took 0.957 and 2.751 ms. The same run at
2,500 measured 5.220 and 0.316 ms for deep and 3.422 and 0.151 ms for unless.
The measurements include concurrent frontend changes.

### 2. Evaluation safety and sharing (P5)

Cover intake, shared storage, runtime, evaluation and explanation allocations. Share intermediate
violation sources. Prove preservation of every cause, first occurrence order, deduplication and the
distinction between missing and final requirements.

#### Veto inspection

1. Specify one unary inspection of the operand outcome. A value gives false.
   A violation with only final sources gives true. Any missing source preserves
   the complete violation. Boolean negation gives the other spelling.
2. Prove stability for both polarities under request extension. Limit the
   additional exception in final-source propagation to the direct read of
   an all-final violation by this operator. Preserve the reason for recovery
   in explanations. Check source order, typing, determinism and termination.
3. Reuse the checked source storage and the existing search for a present
   requirement. Inspect only the outer outcome. Do not force list elements,
   instance members, sibling rows or unselected branches. Account for the read,
   Boolean result, work, layout and allocation requests on both widths.
   Preserve planning errors, resource stops and invariant failures.

The Core expression has one operand in its own frame. Lean proves
[the evaluator rule](engine/verification/lean/Proofs/Steps/StepVeto.lean)
and [the checked dispatch](engine/verification/lean/Proofs/Machine/WorkStack.lean).
A memo miss suspends without allocating. A decision can intern one Boolean.
An unresolved inspection reuses the operand's violation id. Replay on an
extended heap and memo can require space for one read.

[The recovery proof](engine/verification/lean/Proofs/VetoRecovery.lean)
locates both the original operand and its guard earlier in the actual answer.
A guard with any missing source returns every source in order and reads no
alternative. Theorem 10 permits an inspection to consume only a direct,
all-final violation. Theorem 7 is unchanged.

[Reachability](engine/verification/lean/Proofs/VetoTrace.lean) equates the
entries of root evaluation, selected family evaluation and explanation with
the paths from their respective requested places. A recovery reaches its
alternative through the choice only on a settled veto. A separate root can
still read that place. An application or list literal adds no child reads.

[Programs without inspection](engine/verification/lean/Proofs/VetoConservative.lean)
cannot reach its step in root, swept or total evaluation. Every read
source still propagates unless a Boolean junction absorbs it. The storage
premise for inspection is vacuous for these programs. The runtime can load
the new expression from an artifact and preserves a pending request, a
final rejection or a successful result on separate calls to the same plan.
Keep compiler lowering disabled until the dependency rules are proved.

The Core inspection change passed the public answering, runtime and full
Lean build. Kernel replay checked the affected modules. The 1,138 axiom
reports used only the permitted axioms. The query theorems at this point
still establish the source coverage law. They do not yet establish the
phase 3 relevance law.

#### Evaluation storage

The checked evaluator reserves the ordered root places, memo entries and initial
index before the first pending place. For each completed place it reserves the next
entry and any replacement index before publishing the entry. The proof follows
the prior events through the root array, pending stack, memo, inspection and
Boolean, text and number literals. A heap hit needs no space. A miss can
grow a cell vector and its index. Text and large numbers reserve their
entire payload before publishing the entry. They can reuse spare space in
the last chunk, including an empty chunk shared with empty text. The
[physical layout bounds](engine/verification/lean/Specification/Ir/LiteralStorage.lean)
apply only at reached literals. The compiler's constant and range checks
use the checked heap, memo and pending stack.

[References and choices](engine/verification/lean/Proofs/Machine/ReferenceStep.lean)
use the same host during evaluation and explanation. Self can intern an
instance. A name can create a frame or record a read. A newly created frame
cannot already have a memo entry. A ready binder has no read. A pending
binder forwards its operand. A choice records the conditions it inspected
and at most one selected branch, including when a later read suspends.
The focused checks covered 37 kernel replays, 1,224 axiom reports, 294
Core tests and 349 runtime tests.

[List construction](engine/verification/lean/Proofs/ExecutionList.lean)
reserves one temporary ID per lazy element. It checks the permanent
range on a miss. A refusal during construction leaves the heap valid
and preserves every earlier ID. A [projection](engine/verification/lean/Proofs/Machine/Projection.lean)
can retain the operand and member, including when its frame is new.
Both paths use the evaluation host during replay. The focused checks
covered 39 kernel replays, 1,235 axiom reports, 296 Core tests and
351 runtime tests.

[Applications](engine/verification/lean/Proofs/ExecutionApplication.lean)
extend the path with the application and the enclosing rows, nearest
first. They walk the original frame links without temporary position
vectors. Each argument keeps its label and a pending thunk in the
caller's frame. The allocation history covers every path segment, the
temporary arguments, their permanent range, the instance and its value.
The focused checks covered 35 kernel replays, 1,244 axiom reports, 297
Core tests and 352 runtime tests.

[Boolean junctions](engine/verification/lean/Proofs/ExecutionJunctionStep.lean)
check each read and outcome as they visit the operands. An absorbing value
ends the walk. Otherwise the [merge](engine/verification/lean/Proofs/ExecutionMergeSources.lean)
keeps the first occurrence of every cause and checks temporary IDs, hash
slots and the final range. The focused checks covered 42 kernel replays,
1,258 axiom reports, 299 Core tests and 354 runtime tests.

[Negation and stated violations](engine/verification/lean/Proofs/ExecutionStrictStep.lean)
check each operand, including reads before a suspension. A mixed violation
keeps every cause through negation. A [stated requirement](engine/verification/lean/Proofs/ExecutionStated.lean)
retains the enclosing rows and argument IDs. Refusal after storing its subject
or its source preserves the earlier heap. The focused checks covered 44
kernel replays, 1,268 axiom reports, 301 Core tests and 357 runtime tests.

[Range construction and membership](engine/verification/lean/Proofs/ExecutionInterval.lean)
use the exact order of the stored scalar values. Bound checks use the
same arithmetic in evaluation and explanation replay. Each large operand
checks two magnitude copies. Computing a cross-product uses at most
2,048 limbs. A refused write stops before the next comparison or output
cell. Endpoint selection reuses the value ID. The focused checks covered
48 kernel replays, 1,281 axiom reports, 302 Core tests and 358 runtime tests.

[Two-operand comparisons](engine/verification/lean/Proofs/ExecutionComparisonStep.lean)
read from the memo without constructing a dependency vector during ordinary
evaluation. Replay retains the two places after both reads succeed. Comparisons
of numbers use the same checked order as ranges. Boolean and text comparisons
read their operands in place. A failed operand takes the ordered source merge.
The focused checks covered 25 kernel replays, 1,287 axiom reports, 303 Core
tests and 359 runtime tests.

[Append](engine/verification/lean/Proofs/ExecutionAppend.lean) reserves one
temporary vector for the two input lengths. List elements keep their thunk
IDs. Each table row may need an instance value and a ready thunk. A refused
write can leave the first of these interned. Both input lengths are bounded
by the work of the reference answer, including a table read twice. The
focused checks covered 34 kernel replays, 1,296 axiom reports, 304 Core tests
and 360 runtime tests.

[Map](engine/verification/lean/Proofs/ExecutionMap.lean) reserves the
body vector for the length of the list in the memo. It keeps the original
operand read, then binds each element at its own one-based position.
[The row proof](engine/verification/lean/Proofs/ExecutionMapItems.lean)
covers partial table selection, binding and thunk creation. The focused
checks covered 37 kernel replays, 1,303 axiom reports, 305 Core tests and
361 runtime tests.

[First and last](engine/verification/lean/Proofs/ExecutionEnd.lean) select
one row. A suspended thunk needs no temporary reads. Success records the
list and, for a pending element, its place. An empty list produces the
same final cause after any successful retry. The focused checks covered
31 kernel replays, 1,309 axiom reports, 306 Core tests and 362 runtime tests.

[Top](engine/verification/lean/Proofs/ExecutionTop.lean) checks an exact
count before allocating result IDs. It reuses the verified prefix of the
append traversal. A whole count larger than the word selects the entire
input. An invalid count records the original value ID. The focused run
checked 41 modules by kernel replay, 1,315 axiom reports, 307 Core tests
and 363 runtime tests.

[Unit sizes](engine/verification/lean/Proofs/ExecutionSize.lean) check the
scale without rounding it. Nonpositive scales store the exact value and the
measure in the cause. The last operand read uses the host state returned
by the cause insertion. Verification covered 49 kernel replays, 1,322 axiom
reports, 308 Core tests and 364 runtime tests.

[Any and all](engine/verification/lean/Proofs/ExecutionQuantifier.lean)
resume at the first missing row. They reserve reads and outcomes only for
the prefix through the deciding row. A refusal preserves IDs already issued,
including those for a partially constructed row. The focused run checked
32 modules by kernel replay, 1,331 axiom reports, 309 Core tests and
365 runtime tests.

[Filter](engine/verification/lean/Proofs/ExecutionFilter.lean) checks every
condition before choosing rows. It retains duplicates and row order. A failure
propagates the ordered causes without constructing a selection. The
[shared row scan](engine/verification/lean/Proofs/ExecutionBodies.lean)
also supports the stopping condition of any and all. The focused run checked
40 modules by kernel replay, 1,339 axiom reports, 310 Core tests and
366 runtime tests.

[Sort](engine/verification/lean/Proofs/Steps/ListsBMerge.lean) reads the same
body prefix as filter. The merge passes keep equal keys in the original order
and reuse the selected thunk IDs. Both directions check each temporary buffer
and comparison. The focused run checked 35 modules by kernel replay, 1,341
axiom reports, 311 Core tests and 367 runtime tests.

[Find](engine/verification/lean/Proofs/ExecutionFind.lean) checks predicate
frames through the first true or failed predicate. A pending selected element
can add one more read. A search with no match checks the storage for its
final cause after reserving the reads. The focused run checked 37 modules by
kernel replay, 1,353 axiom reports, 312 Core tests and 368 runtime tests.

[Input selection](engine/verification/lean/Proofs/ExecutionGiven.lean)
checks a bound argument before looking up a request key. It checks every
new key, forwarded read and single presence cause. A supplied key reuses its
path ID and reaches the value walk with the caller's heap and host unchanged.
The focused run checked 35 modules by kernel replay, 1,355 axiom reports,
314 Core tests and 370 runtime tests.

The supplied-value walk checks its stack before each push, including the
first, and reuses space after a pop. An ill-shaped value still needs the
walk before its shape violation can be returned. Each evaluation step
collects amount IDs once, in item and endpoint order, retaining duplicates.
Both the named-path walk and the read count use those same IDs. The two
increments passed 40 and 37 kernel replays respectively. The second checked
1,367 axiom reports, 316 Core tests, 372 runtime tests, formatting and native
and wasm32 Clippy.

[Path resolution](engine/verification/lean/Proofs/ExecutionPathCache.lean)
now checks the shared path cache and each value's table of named units.
Both use the grants from the amount walk. A duplicate reuses its index.
A miss checks ancestor, slot, entry and row storage before each write.
On failure the private cache may have grown, but the heap is unchanged.
The proof reaches evaluation and explanation replay. All 52 focused modules
passed kernel replay, with 1,383 axiom reports restricted to the permitted
axioms. All 317 Core and 373 runtime tests, formatting and native and wasm32
Clippy passed.

Shape validation borrows the declared type, list element and range endpoint
measure across reads and retries. The evaluator reserves a type copy only
when an owned diagnostic needs it. The planner's dimension checks now also
bound the requests of a local read at the executing machine's pointer width.
The shape change passed 31 kernel replays, 1,394 axiom checks, 317 Core and
373 runtime tests, formatting and native and wasm32 Clippy. The planner
bound passed 16 separate kernel replays.
[Dimension construction](engine/verification/lean/Proofs/F1/Dims.lean)
now uses the planner's checked measure derivation. It reserves a wide
coefficient for each input term of a merge, then narrows only the terms
that survive cancellation. Lean connects both operations to the same
mathematical dimension, including on 32-bit machines. All 57 focused
modules passed kernel replay, with 1,406 axiom reports restricted to the
permitted axioms. All 318 Core and 374 runtime tests, formatting and native
and wasm32 Clippy passed.

[Supplied shape checks](engine/verification/lean/Proofs/ExecutionGiven.lean)
now take the grant history of the named path table. A range checks its
second endpoint only if the first matches. A list stops at its first
mismatch. The proof covers every earlier dimension buffer on either exit
and carries the history into evaluation and explanation replay. All 40
focused modules passed kernel replay. The 1,413 axiom reports used only
the permitted axioms. All 319 Core and 375 runtime tests passed, including
the refusal of each of the 38 requests in the range fixture. Formatting
and native and wasm32 Clippy passed.

[Path reads](engine/verification/lean/Proofs/Machine/ReadsTo.lean) count
the places in a resolved path, reserve one buffer and reverse it in place.
Lean proves the count and the order, including a list followed by its
pending element. A granted walk yields the same resolved table or the same
dependency as direct evaluation. A refusal keeps a valid extension of the
starting heap. The focused run passed 30 kernel replays, 1,421 axiom
checks, 320 Core tests and 376 runtime tests. The [lookup proof](engine/verification/lean/Proofs/Machine/FindStorage.lean)
now covers root instances, frames, the path index and its retained rows.
Each path segment stores zero, one or two places inline. The final read
buffer preserves the list before the selected pending element. A refusal
between index growth and row insertion ends the walk without consulting
that index again. The checked paths passed 36 kernel replays and 1,427
axiom checks. The full Lean build passed 9,751 jobs.

Supplied booleans, numbers and text now check storage before publishing
their values. A shape mismatch checks the expected type and the source of
the violation, including any copied keys. Replaying a hit reuses the
existing value or cause. The two changes passed 29 and 41 focused kernel
replays respectively. All 1,439 axiom checks for the second change used
only the three permitted axioms.

The [row count proof](engine/verification/lean/Proofs/ExecutionRows.lean)
follows both kinds of row list through the same construction. The host
sees each path, instance, value and ready thunk in order. A refusal keeps
all earlier heap entries. The retry test checks every denial in an
18-request trace for each row type. All 28 focused kernel replays and
1,451 axiom checks passed, along with 324 Core and 380 runtime tests.
The full Lean build passed 9,765 jobs.

The [range proof](engine/verification/lean/Proofs/ExecutionRange.lean)
covers numeric endpoints in either order. The
[list proof](engine/verification/lean/Proofs/ExecutionInputList.lean)
covers supplied booleans, text, numbers and numeric ranges. One vector
holds the values and then the ready thunks. The proof covers suspension
and retry from a saved position. The range and list checks passed 29
and 36 kernel replays, respectively. All 1,471 axiom checks for the list
change used only permitted axioms. The 326 Core and 382 runtime tests,
formatting and native and WebAssembly Clippy checks passed.

The [arithmetic proofs](engine/verification/lean/Proofs/Math/Naturals.lean)
cover single digits, multiplication by a digit with a carry and division
by a digit. Each call inherits prior grants. Trimming a quotient requests
only its significant limbs. All 18 kernel replays, 1,476 axiom checks,
328 Core tests, 384 runtime tests, formatting and native and WebAssembly
Clippy checks passed.

[Long division and reduction](engine/verification/lean/Proofs/Math/Naturals.lean)
now preserve the host trace through all quotient and remainder buffers.
Division needs at most seven requests. The greatest common divisor needs
at most two initial copies plus fourteen requests per bit of the second
argument. The 19 kernel replays, 1,481 axiom checks, 330 Core tests,
386 runtime tests, formatting and native and WebAssembly Clippy checks
passed.

[Fraction reduction](engine/verification/lean/Proofs/Math/RationalsMake.lean)
checks both divisions when the common divisor exceeds one. Compact
fractions reduce in registers. Larger results from that path write
each 256-bit magnitude into a single buffer before trimming. All 16
kernel replays, 1,486 axiom checks, 331 Core tests, 387 runtime tests,
formatting and native and WebAssembly Clippy checks passed.

[Exact multiplication and division](engine/verification/lean/Proofs/Math/RationalsArith.lean)
borrow both large operands. When only one operand is compact, conversion
needs at most four requests. Both products and reduction preserve the
host's earlier grants and stop at the first refusal. The result remains
exact when it fits. The 14 kernel replays, 1,487 axiom checks, 332 Core
tests, 388 runtime tests, formatting and native and WebAssembly Clippy
checks passed.

[Supplied percentages and permilles](engine/verification/lean/Proofs/ExecutionRatio.lean)
use a compact unit factor. Conversion stores just the amount on success.
An over-limit result records the subject, the multiplication requirement
and the violation. Refusal preserves the complete prefix for retry.
The focused verification checked 30 modules by kernel replay, 1,493
axiom reports, 333 Core tests, 389 runtime tests, formatting and native
and WebAssembly Clippy.

[Ratio intervals](engine/verification/lean/Proofs/ExecutionRatioRange.lean)
read both endpoints in request order, including a second endpoint after
a first conversion failure. Successful endpoints use the checked order.
Failures retain the ordered, deduplicated sources. The focused run checked
28 modules by kernel replay, 1,504 axiom reports, 334 Core tests and 390
runtime tests.

[Ratio lists](engine/verification/lean/Proofs/ExecutionRatioList.lean)
and lists of ratio intervals share the traversal used for plain inputs.
After a resumed suffix, the full pass reuses the same IDs. Only a
successful strict merge needs ready thunks. The focused run checked 27
modules by kernel replay, 1,509 axiom reports, 335 Core tests and 391
runtime tests. Both runs passed formatting and native and WebAssembly
Clippy. The full Lean build through exact multiplication and division
passed 9,781 jobs. The full build including ratio paths passed 9,793 jobs. Measured
amounts, their ranges and lists still require checked delivery.

[Integer powers](engine/verification/lean/Proofs/Math/RationalsPower.lean)
borrow large operands and convert compact operands only on the path that
needs limbs. A square beyond the exact limit ends the natural power
immediately. A failed numerator skips the denominator. The proof covers
negative exponents and preserves the caller's prior allocation decisions.
The focused run passed 13 kernel replays, 1,514 axiom checks, 336 Core
tests, 392 runtime tests, formatting and native and WebAssembly Clippy.

[Unit factors](engine/verification/lean/Proofs/F1/UnitOut.lean) and
[supplied scaling](engine/verification/lean/Proofs/Steps/GivenCloseSupplied.lean)
now carry the host history through every power and multiplication. The
first arithmetic failure stops the fold with the operator that failed.
Only a complete product can scale the supplied amount. The focused run
passed ten kernel replays, 1,516 axiom checks, 337 Core tests, 393 runtime
tests, formatting and native and WebAssembly Clippy.

The [unit-size reader](engine/verification/lean/Proofs/F1/UnitOut.lean)
checks the number of operands before reserving a rational buffer. It
copies large magnitudes in order and stops at the first missing numeric
value or nonpositive size. The proof covers the exact sequence of
requests through both evaluation and replay. The focused run passed 14
kernel replays, 1,518 axiom checks, 338 Core tests, 394 runtime tests,
formatting and native and WebAssembly Clippy.

[Measured storage](engine/verification/lean/Proofs/ExecutionMeasured.lean)
looks for an existing value before requesting space. For a new value,
the host prepares the dimension, any large magnitude, the cell and its
index before publishing either range. A refusal preserves the old heap
and the complete request history. The focused run passed 18 kernel
replays, 1,524 axiom checks, 339 Core tests, 395 runtime tests, formatting
and native and WebAssembly Clippy.

[Conversion](engine/verification/lean/Proofs/ExecutionConvert.lean)
carries the same history through the size reads, power and product
calculations, and storage of either the amount or the cause of failure.
A missing or invalid size stops before arithmetic. The focused run
passed 21 kernel replays, 1,529 axiom checks, 340 Core tests and 396
runtime tests.

[Size places](engine/verification/lean/Proofs/ExecutionUnitPlaces.lean)
reserve one output buffer. Only an instance needs a frame. Repeated
instances retain each read and can reuse the same frame. The proof covers
arbitrary prior writes and a refusal on the first or a later frame.
The focused run passed 16 kernel replays, 1,532 axiom checks, 341 Core
tests and 397 runtime tests. Both runs passed formatting and native and
WebAssembly Clippy.

[Unit expressions](engine/verification/lean/Proofs/ExecutionUnitStep.lean)
now carry the host history through four factor columns, the read vector,
both gathers, frame interning, strict merge, dimension calculation and
conversion. A missing instance suspends before the size walk. A missing
size suspends before the gathered operands are combined. The evaluator
and explanation replay use the same proof. Focused Lean checks passed
through both callers. The duplicate factor test retained all four reads
and stopped at each refused reservation.

[Supplied amounts, ranges and lists](engine/verification/lean/Proofs/ExecutionMeasuredInput.lean)
use the allocation history left by the named paths. A list resumes at
the first unfinished item. Its collecting pass starts at zero and keeps
each read in order, including repeated unit sizes. Each factor pays for
both visits. A refusal preserves the heap through the last successful
write. The combined translation and focused Lean checks passed through
evaluation and explanation replay. All 40 selected Core tests passed.

[Sums and differences](engine/verification/lean/Proofs/Math/RationalsArith.lean),
[remainders](engine/verification/lean/Proofs/Math/RationalsPower.lean) and
[rounding](engine/verification/lean/Proofs/Math/RationalsRound.lean) preserve
the caller's grant history during conversion, arithmetic and reduction.
The combined translation and focused Lean checks passed through
`LinkExact`. All 13 selected Core tests passed, including denial at each
request of a calculation that starts with compact operands and needs
a wider intermediate.

[Primitive arithmetic](engine/verification/lean/Proofs/Primitives/Families.lean)
now carries one history through division, remainder and rounding. Each
[dimension operation](engine/verification/lean/Proofs/Primitives/Dimensions.lean)
checks its output buffer before the first write. The combined translation
and focused checks passed through `PrimitiveSound`. All 22 selected tests
passed.

[Binary dispatch](engine/verification/lean/Proofs/Primitives/ApplyBinary.lean)
preserves the meaning of every binary operation. Except for powers, Lean
also bounds the dimension and limb requests on one host. A dimension
mismatch or incompatible pair returns undefined without a request. The
focused translation and proofs passed through `PrimitiveSound`, the operand
pair fast path and the stored comparison. All 24 selected Core tests passed,
including refusal after an existing host prefix.

[Operand reads](engine/verification/lean/Proofs/F1/Operands.lean) check the
numerator and denominator before the dimension. Text needs one word buffer.
[Unary dispatch](engine/verification/lean/Proofs/Primitives/ApplyTop.lean)
keeps the existing meaning for every operation. The storage proof covers
absolute value, rounding, numeric conversions, negation and text length.
The last two use no temporary buffers in dispatch. The combined translation,
focused proofs through `PrimitiveSound`, comparison and replay, and 21 selected
Core tests passed.

The [checked evaluator](engine/verification/lean/Proofs/Machine/WorkStack.lean)
now uses the same host for both operand reads, the calculation and publication
of an exact primitive. A failed rounding step can leave one interned value
before the subject, cause and violation. A miss returns before the pair read
vector is allocated. Text length borrows the stored text. The focused Lean
checks passed through evaluation and explanation replay. All 29 selected
tests passed.

[Sum and product](engine/verification/lean/Proofs/ExecutionAggregate.lean)
now carry the host from the body scan through the accumulator and final
publication. A sum starts with the zero of its declared type. An empty
product raises the list requirement. On failure the heap can retain a
published partial result. The first failing row stops arithmetic before
the remaining rows. The focused Lean checks passed through evaluation
and explanation replay. All 31 selected tests passed, including denial
and retry at each allocation.

The [arithmetic request proof](engine/verification/lean/Proofs/Math/ApproximateStorage.lean)
covers the 18 operations used to construct numerical enclosures. A power
of two reserves its final digit vector once. Dropping low limbs reserves
only the suffix. Each operation has a bound on the number of requests and
the largest buffer. The numerical proofs passed through `LinkApproximate`
and all 30 focused tests passed.

[Root calculations](engine/verification/lean/Proofs/Math/ApproximateRootStorage.lean)
now preserve the incoming history through Newton iteration, bisection and
the final square or power check. Every bracket carries its width test.
A refused reservation stops the calculation, including when a successful
calculation would have returned no exact root. The numerical proofs passed
through `LinkApproximate` and all 19 selected tests passed.

[Series evaluation](engine/verification/lean/Proofs/Math/ApproximateSeriesStorage.lean),
[angle reduction](engine/verification/lean/Proofs/Math/ApproximateEnclosureStorage.lean)
and [logarithmic and exponential scaling](engine/verification/lean/Proofs/Math/ApproximateScaleStorage.lean)
now preserve the incoming history through all nine enclosure entry points.
A refused request stops the series or scale change before the next operation.
The focused Lean checks passed through `LinkApproximate`. All 22 focused
Rust tests passed, including denial at each reservation in both series
and repeated squaring. The next step is to pass the caller's host through
the rounding decisions and dispatch in `math/approximate.rs`.

The runtime passes one host through selection, input delivery, intake and the
root and family runs. The input path covers temporary name and version choices,
row replacements, offsets and duplicate destinations. Empty heap creation and
individual path insertions have separate proofs. A prefix hit reuses its id.
A miss checks one cell and any replacement index before publishing the id.
Checked intake preserves acceptance and rejection, including duplicate entries.
It completes if its writes fit and the host grants them. Refusal tests replay
each request through the selected versions and the intake path.

After intake, the runtime reserves the instance cell, its empty argument
header, a frame per distinct root member and room for all index doublings.
The proof counts the actual input cells, including unused paths. Reserving
space leaves the logical heap unchanged. Every frame fits and the final
cell and slot counts are exact. `checkedEvaluation` links intake, those
reservations and root evaluation to the same history. `checkedEvaluation_returns` proves
return when the work and layouts fit and all requests are granted. A
request with unused paths pays once for cells beyond the initial allowance.
The original work bound still suffices for an encoded request.

When the ordered violation sources already occupy the end of the last ID
chunk, a new cell shares that range. Lean proves the suffix check and the
contents of the result for both sharing and copying. In the regression, a
chain of 256 missing and final causes stored 256 IDs across all intermediate
sums. Reading a cause again preserved the order in the explanation.

The explanation walk keeps each memo index and the reads obtained by replay.
The output stage sorts indices in two reusable buffers and moves each read
list once. Only a permutation of two or more entries requires a second
sorting buffer. Lean proves the first refusal of each output buffer and
that every unvisited read list survives each move. [Checked traversal](engine/verification/lean/Proofs/Machine/ExplainResume.lean)
starts from the host state of the last evaluated root. Stack slots, the
visited memo, inspection and the two retained vectors use one history.
Each retained vector grows at its own observed capacity. On success the
trace follows the same explanation law. A refusal during traversal or
output identifies a failed event after the successful prefix. The bounds
apply to the checked buffers. Replay inside other operators remains open.

For a selected root, [the family proof](engine/verification/lean/Proofs/Machine/FamilyResponse.lean)
starts at the host returned by the first root pass. The member index and
memo identify the selected instance. The cleared root buffer can have
spare capacity. A frame hit keeps its id. A miss checks the cell and
the index before publishing the id. The member pass extends the original
memo in place. Its answers agree with total evaluation, and explanation
replay continues from its terminal state. The proof assumes the selected
root denotes an instance and its definition is present. The compiler
and artifact metadata must establish that property.

[Input delivery](engine/verification/lean/Proofs/ExecutionDeliveryCalls.lean)
starts with the caller's history. Up to 32 path IDs fit on the stack. Larger
tables require a buffer before heap creation. The proof follows every suffix
from its parent, including unused paths, aliases and the first invalid index.
Binding order and the first-entry index agree. A duplicate reports the supplied
index. The accepted request and the resulting host state reach intake through
`checkedInput`. The runtime's nonallocating value resolver must supply values
with the stated meaning. Both widths have a return proof when layouts fit and
requests are granted. The focused run checked 32 modules by kernel replay
and 1,190 axiom reports, 288 Core tests and 343 runtime tests.

Continue with shared heap writes, operands, reads, temporary source merges and
sharing beyond contiguous ranges. Check number conversion and remaining runtime
temporaries separately.

### 3. Conditional dependencies and storage (P3/P4, theorems 3 and 4)

**Decision.** Query discovers potentially relevant inputs across possible evaluation paths.
Must identifies inputs required by every successful evaluation. A missing input whose only
possible effect is to change the explanation of an unavoidable final failure is excluded from
Needed. Evaluation and explanation retain all sources, including missing sources alongside
final causes, in their original order. This replaces the requirement to cover every present
source in every extension.

[The semantic distinction](engine/verification/lean/Proofs/VetoDemand.lean)
is proved for observations of existing places. Inspection takes the union
of keys enabling a value and keys enabling an established failure. The
corresponding mandatory sets intersect. A settled intermediate answer
cannot change to the other decision under extension. The [witness proofs](engine/verification/lean/Proofs/VetoWitnesses.lean)
cover the two possible Booleans and unresolved outcomes in the abstract
record. The public dependency algorithms still need this case.

Keep explanation inputs available in both analyses. Carry the local
simulation, branch selection and mandatory input proofs through the public
algorithms, with their work bounds and Rust correspondence. Check the
same failed total both directly and under inspection. Only the comparison
needs the missing quantity. Prove that a secondary price is mandatory
when the primary always gives an established veto and the secondary is
the only way to obtain a price.

Before any further query or must implementation or verification, change the semantic
specification in Lean. Define relevance independently of either analysis. A missing key has a witness when some extension reports it as missing and a further
extension yields a value, while every intermediate request omitting the key fails to
yield any value. Include the current request among extensions. This lets a row count enable a
whole family of inputs without treating an invalid request with orphan rows as a witness. Distinguish the need to
supply an operand from variation of the resulting value. Check this criterion against partial
inputs and the structural fragment before using it. Audit all dependent statements and
algorithms in both worlds, including the treatment of Known, Done, graph representations,
empty requests, public answering and runtime correspondence. Separate outcome guarantees
from guarantees about identical explanations. Replace only conflicting claims. Remove
superseded definitions, proofs and algorithms. Implement once in verified Core without
postprocessing or a separate public API.

The audit already identifies three conflicts in `Specification/Ir/Query.lean`. With b
supplied as true, `x + stop` retains both the missing x and the final cause. Supplying x
changes the source list but cannot produce a value. Consequently:

- Covering must protect relevant inputs. Keep the complete source coverage theorem for
  the broader set of inputs consulted along possible paths.
- Done must express that there are no remaining relevant input requests. Prove what
  emptiness implies for values and permanent failure, including when a present source
  remains in the explanation. Keep the result that an already complete evaluation
  needs no additional data.
- Irrelevance must preserve the value or absence of a value under agreement on Needed
  and Known. Retain equality of the complete ordered outcome under agreement on
  explanation dependencies. Prove the required scope of that agreement independently.

The empty-request theorem must cover later relevant inputs separately from explanation
sources. At concrete sites, a pending input is necessary for query membership but does
not by itself suffice. Retain the equivalence for explanation inputs.
Prove Shrinking across extensions even for already resolved guards. Audit the consequences
for dependent runtime shortcuts, explanations, caching and serialization. Report any
further conflict before revising the affected guarantees.

Accumulate matching instances incrementally for missing lookup keys and prove equivalence to
the joins. Share growing must sets or traverse strict chains, preserving All and key order.
Integrate checked allocation into the final paths. Validate the following design before relying on it.

1. Define SemanticMust by universal supply across accepted requests yielding a value, including
   vacuous necessity when CanValue fails. Define SemanticNeeded by relevance as above. Both definitions use actual evaluation.
2. Prove OldMust ⊆ SemanticMust and SemanticNeeded ⊆ OldNeeded.
3. Prove consistent outcomes for shared conditions across references, nested expressions,
   equivalent expressions with identical bindings, concrete rows, paths and arguments. Abstract
   row identity alone cannot identify two elements.
4. Restrict a world by one repeated condition at a time, including violations. Resolve fixed
   outcomes first. Identify repetitions on the shared graph, recompute affected dependants
   only and reuse storage. Never enumerate joint assignments.
5. For must intersect across outcomes and union across conditions. For needed union across
   outcomes and intersect across conditions. Prove OldMust ⊆ NewMust ⊆ SemanticMust and
   SemanticNeeded ⊆ NewNeeded ⊆ OldNeeded unconditionally. Prove relevance-based Covering, Shrinking,
   Irrelevance, Done and Unavoidable, retaining known evidence and extension-compatible splits.
   Refine only proven concrete keys or corresponding graph regions. Avoid graph products.
6. Prove both equalities on an independently defined structural fragment. Start with independent
   Boolean inputs, nested choices, shared references and strict total operations with at most
   one repeated independent condition per region. Construct witnesses for missing conditions
   and successful evaluations. Check independent realisability explicitly.
7. Prove counts for analyses and affected places, storage reuse, representation, merging and
   completion. Check the target O(G × W) extra work and O(S + N) storage for G conditions,
   base work W, storage S and graph size N. Include graph and merge costs separately.
8. Implement in Rust and prove correspondence and termination without heuristic cutoffs.
   Check the entire Lean build, allowed axioms, kernel replay, Rust and runtime-only regressions,
   WebAssembly, formatting, Clippy and scaling.


Include both regressions in `engine/tests/missing_data_exact.rs`
with no inputs. Every strict operand variant of `an_open_branch_that_is_a_veto_anyway_rules_out_its_data`
and the indirect reference in `a_branch_below_that_is_a_veto_anyway_rules_out_its_data` expect only
`["b"]`. Core replay also reports `x` or `y`, respectively. Treat unavoidable final violations separately
from repeated conditions. Check whether present sources can coexist with final causes under extensions,
reconcile the result with `Covering` and the other proofs, and report any semantic conflict. Preserve
the assertions and include both cases in verification.

**Why coverage changes.** The focused Lean proof `strict_coverage` composes `strict_final`
and `source_coverage`. If an extension evaluates a strict operator with both a present source and
a final source, the answer retains both and the explanation dependencies must include the present key.
With `b = true` the first five direct cases report both missing `x` and stated `stop`.
With `b = false` the indirect case reports both missing `y` and stated `stop`. The two
no-input assertions currently fail. The sixth case, `(x + y) * stop`, now infers the
veto type from its numeric sum. The selected branch reports missing `x`, missing `y`
and stated `stop` in order. With no inputs it reports `["b", "x", "y"]`. All six direct
variants and the indirect case were exercised separately. The public `needed().paths()`
enumerates paths from the Needed graph returned by query. Keep both failing assertions unchanged.
Verify the six variants and the indirect case in Core and through the public engine.

Lean checked the independent semantic definitions, the unrestricted bounds,
`SemanticNeeded.shrinks`, the successful completion witness, `irrelevant_of_failed_paths`
and `SemanticMust.needed`. The focused build passed 5,392 jobs and 15 axiom checks.
`SemanticNeeded.choose` proves that a relevant key of a single conditional comes
from the guard or a viable alternative. `NoCompletion` propagates through stated
violations, strict operands, references, failed guards and branches selected by
a stable Boolean read. Kernel replay and seven focused axiom checks passed.
The unrestricted Rust query still includes the explanation-only keys. Connect the
viability proofs to the widening traversal and its returned graph.

Additional acceptance cases include partial inputs, repeated conditions, references, isolated
rows, and viable alternatives. With no inputs, `x unless b then y` needs b, x and y, with
only b mandatory. For `1 unless b then x + stop` with a final stop, only b is needed.
For `x - x`, x is required even though every successful evaluation gives zero.

#### Compiler and explanation integration

After Core verification, restore all four comparison spellings and the
historical inspection cases. Check type inference for a standalone veto,
typed and lazy operands, diagnostics, expression formatting, direct and
serialized execution and recovered causes in explanations. Keep query and
must consistent across the compiler and runtime. Revisit the CLI separately.

#### Core list restoration

Keep the current planner work in progress. For each task, recover the positive and negative
0.11.5 regressions, specify semantics and admission in Lean, prove the affected guarantees,
implement Core in Rust and prove correspondence. Integrate compiler resolution, lowering,
artifact validation and diagnostics once Core admits the feature.

1. **Recursive row arguments.** At `rows_list` in `engine/src/core/eval/given.rs`, the owner
   currently passes an empty argument vector. Bind lazy expressions in the immediate list
   owner's scope when constructing each child. Each child reads only its own inputs. Preserve
   sibling isolation, single assignment, key restrictions and constraints. An ordinary recursive
   `Apply` would break acyclicity. Prove termination by descent through finite supplied rows,
   preserve the application graph invariant and reject a dependency on descendants that supply
   their own input. No parent lookup, depth cutoff or precomputed request values.
   Restore `own_rows_get_a_rule_of_the_row_above` in `parent_bindings.rs`. With root depth 1,
   `uses folder -> with depth: next_depth` and `next_depth: depth + 1`, children receive 2
   and grandchildren 3. Check missing owner inputs and their explanation paths, siblings,
   inherited rates, imported and deep trees, overrides, written and computed rows and a true cycle.
2. **Composite keys with multiple ranges.** Extend definition validity, typing, uniqueness,
   indexed lookup and diagnostics beyond a single trailing range. A match requires equality
   of every exact component and containment in every range dimension. A conflict requires
   equal exact components and overlap in every range dimension. Prove the index equivalent to
   the specification for declared and computed keys, static and supplied rows, converted units,
   empty intervals and missing or invalid operands. Preserve the zero- and one-range fast paths.
   Restore `composite_uniqueness_allows_disjoint_ranges` and the freight case in
   `list_worked_examples.rs`. A 4 kg, 1 litre shipment costs 6.95 EUR. Test adjacent bands,
   overlap in only one dimension versus all dimensions, boundary points, permuted components,
   mixed exact and range keys, and three range dimensions.
3. **Recursive totals.** Recover structural descent when a recursive aggregate also
   reads a global or a bound instance. Trace the projected child type through resolution
   and lowering before extending Core. Keep genuine self-dependencies illegal. Both
   0.11.5 fixtures currently fail planning with a circular dependency.
   - [Global factor](https://github.com/lemma/lemma/blob/cca55a762b8ac306bb52c7517d8a32ef8237c2f7/engine/tests/global_uses.rs#L1159).
     An empty sheet returns zero for `overall` and `line_count`. With nested parts,
     multiply each amount by the shared factor exactly once. Show and query must agree
     on the missing factor at the global input, outside the row schema.
   - [Bound child list](https://github.com/lemma/lemma/blob/cca55a762b8ac306bb52c7517d8a32ef8237c2f7/engine/tests/slot_bound_through_slot_to_rule.rs#L279).
     With no rates, report `trunk.part.rate` and `leaf.part.rate`. With both nodes
     running 50 metre laps at 100 kcal per lap, `tree_total` is 4 kcal per metre.
     Verify named-row inheritance and explicit row overrides separately.

For all three tasks verify deterministic ordering, violations and source order, explanations,
query and must, work and storage bounds, checked allocation and 32-bit completion. Run Lean
and axiom checks, native and WebAssembly regressions, direct compilation and runtime-only
replay of serialized artifacts. Repeat requests on one plan and measure deep-tree and
multidimensional lookup scaling. Keep the tests explicit until all three sets of cases pass.

#### Selective evaluation

Carry the caller's requested rules through [response construction](engine/src/runtime/mod.rs)
to the [checked evaluator](engine/src/core/eval/mod.rs), including temporal families.
Evaluate only requested roots and their dependencies. Share memoized work across later
reads. Preserve full responses, stable ordering and the allocation and completion proofs.
Requesting another rule must leave each earlier value, violation and explanation unchanged.

Run the [language benchmarks](engine/benches/scaling/language.rs) in release mode
at 100, 1,000 and 5,000 rules on the same host against 0.11.5 and the pre-fix revision.
At 5,000 rules one independent result took 6,294 µs versus 133 µs in 0.11.5.
Demonstrate removal of the selective regression while retaining late-match dispatch,
preparation and full-response gains. Check answers before timing. Report median, spread,
load and causes of remaining regressions. Keep existing scaling thresholds.

### 4. Catalog reuse (P6)

Review concurrent catalog changes first. Reuse construction, resolution and validated preparation
only when inputs and dependency selections agree. Check scaling, version selection, diagnostics
and invalidation on edits.

### 5. Final size proofs and verification (P7)

Tighten missing-key lookup first. Charge candidates where encountered, avoiding every row at
every place. Prove useful work and storage bounds in Lean by program and request size for final
eval, query and must, including refinement and graphs. Separate frontend measurements from
Core guarantees. Run full Lean builds, axiom checks, kernel replay, Rust nextest including both
regressions and runtime-only replay, WebAssembly, Clippy, formatting and scaling. Report all failures.

#### Language migration verification

- Repeat CLI JSON evaluation of the 0.11.5 engine fixtures without supplied data
  after each migration. Retain the source identities, migration steps and outcomes.
  Reconcile the original 200 rejections by cause, including the one-source difference
  between baseline runs. Keep invalid currency-to-mass conversions rejected. Include the
  17 violation-inspection cases from the veto design.
- Compare successful answers too. Check units, defaults, required paths, row identity,
  serialized results and the eight changes in violation status. Verify query and must
  for the shared clock, inherited inputs and recursive paths, including both strict
  failure regressions in [missing_data_exact](engine/tests/missing_data_exact.rs).
- Exercise source compilation, repeated and out-of-order dates on one plan, saved
  artifacts without the compiler, native and WebAssembly execution. Check Show,
  explanations and diagnostics through HTTP, MCP and SDKs. Defer CLI work. Update documentation
  and the changelog for changed behavior.
- Run `nix develop -c cargo nextest run --workspace` and `nix develop -c cargo precommit`
  alongside the P7 Lean build, axiom checks and independent kernel replay. Record the
  revision, regression tests, benchmark results, proof evidence and any failures here.

## Theorem 1: `answering` on 32 bits

The goal is to prove `answering` without `Platform64`. On every machine each call returns the
specified answer or stops because the machine has no room. Every return guaranteed on 64 bits
remains guaranteed.

1. **Specification.**
   - `Works.plan`: the work of planning, linear in the sizes of the program and its evidence.
   - `plan` and the list check ask for the room of that work, where their contract was `free`.
   - The work of `intake` and of the answers is at least the work of planning.
   - A theorem that on 64 bits every program of the data format has this room, so that nothing that
     was promised there is lost (`plan_returns64`).
2. **Rust.** `plan`, the list check and `Prepared::new` first count the room of the program
   (`plan/room.rs`) and stop without it.
3. **Proofs.** What followed from "64 bits" follows from the room.

Done when: `Platform64` is in no premise of `answering` or of the theorems about the runtime, no
`sorry` is left and the axiom check passes.

## Theorem 2: completion

### Memory

Now: `rustMachine` grants every allocation. The runtime can report refusal for the counting
buffers of planning, list validation and preparation, the definition headers, roots, traversal stacks and occurrence outputs
in the report pass, application storage, argument labels, member flags, graph rows and edges,
the sealing workspace, report locations, scope and ranking reports and their paths, the declaration index,
expression nodes and replacement slots during size interning,
the runtime row and source indexes, and the work stack and memo of `try_eval_with_roots`.
Ordinary allocations elsewhere can still abort the process.

Becomes: `answering` for a machine that may refuse any allocation. A refusal is a clean stop. A run
stops for memory only when an allocation that it needed was refused, and returns when all are granted.

Before calling Core, the runtime validates the expression and annotation tables.
Reserve the two size vectors, index only distinct unit identities and annotation
targets, and check storage for rebuilt expressions and dimensions. Repeated
declarations must still count separately. Reject duplicate or unused targets before
reporting a bad declaration root. On refusal propagate the storage stop through
`LoadError::Room`. This runtime boundary lies outside the extracted implementation.

### Size

Now: up to what size `query` and `must` return is worked out from the formulas outside Lean.

Becomes: an explicit upper bound on the work of `eval`, `query` and `must` in the size of the program
and of the request, proven in Lean. First the formula of `query` for a lookup is made tight: it counts
every row of a table as an outcome of every place when a key is missing. A bound that is proven but
loose is not finished.

## Progress

Theorem 1 is proved. `answering` and the runtime theorems have no `Platform64` premise.
The planner counts program items and expanded annotation trees. Successful admission establishes
the room needed for preparation. `plan_returns64`, `preparation_room64` and `intake_empty64`
preserve the return guarantees on 64 bits.

Theorem 2 is open. The checked reserve, append, request supply and stack operations now have
proofs for arbitrary host decisions. `checkedRoots_growth` uses the answer work to bound both
the number of stack entries and their byte layout. These proofs cover the checked buffers only.
The planner's first count bounds the required byte layouts of the annotation sizes and every
prefix of the member index, including insertions that find a duplicate label (`IndexPrefix.layouts`).

The runtime uses checked reservations for the three counting buffers before each of the
planning, list validation and preparation calls. After its room check, planning reserves one
vector header per definition. `try_room_spec` and `shared_loop_for` bound the writes to these
buffers. `preparation_grants` relates the three calls to one allocation history.
The compiler also uses checked preparation when it validates range constants.
`try_intern_same` and `checked_sizes` preserve each size ID across repeated declarations and
stop before inserting a node if its vector or the replacement index cannot grow.
`preparation_grants64` proves that both layouts fit on 64-bit targets for the runtime representation.
List validation and preparation retain the annotation index from counting. List validation
allocates a declaration index only when a list needs a site check. The checked declaration
table gives the same first matching member after size interning. The bound on the number
of new size nodes is one per declared row. The count used for admission includes those rows.
`unit_counts_spec` counts the measure tables, unit rows and size nodes before allocation.
`indexed_capacity` proves that every insertion fits the reserved entries and hash slots,
including duplicate keys. `checked_units` connects the four indexes, including the annotation
ranks, to list validation and preparation in the same host history. The integrated Lean build passed
9,198 jobs and all 469 axiom reports used only the permitted axioms.
Application discovery and place collection now read operands by position. The positional operand lemmas passed focused checks. Application discovery checks the initial index, visit marks, stack,
name entries, replacement slots and application records. The refusal tests cover the
first denied growth, retained stack slots and duplicate names. Lean checks the same ordered growth requests for each host through member walks,
table rows and all definitions. The stack and both application vectors fit on both
word widths. Replacement slots are charged only on crossing half occupancy.
The preparation proof now connects initial allocation and these walks to both list
validation and preparation. The focused build passed 7,830 jobs and the 21 axiom
reports contain only the three permitted axioms. The 20 planner modules passed individual
kernel replay before the change to successor rows.
The successor change passed the public build and 491 axiom checks.
`site_edges_layout` bounds the list-validation graph reservations on both word widths.
`site_counts_exact` proves that counting and filling agree in every row, including
duplicate edges. The traversal marks definitions on insertion, so the count vector
can serve as the queue. `checked_sites` and `checked_calls` preserve each refusal and
the first diagnostic through list validation. The runtime passes the same host through
admission and preparation in `Artifact::load`. `Transfers.identity` covers this case.
The proof also permits distinct policies when the transfer preserves the history.
The two searches have independent capacities. The focused Lean checks passed through
`checkedPreparation`. All 735 library tests passed.

The occurrence walk uses an independent output policy for each definition and an
independent stack policy for each root. At a push, require the capacity observation
only for the current grant prefix, length and represented contents. In the child
loop, the active prefix followed by the remaining children in reverse order determines
the contents at each append. Overwritten stale slots require no allocation.

Distinguish the output and the work stack at layout observation. Their contents can
be identical at one grant prefix. The stack can require a new slot while the output
has spare capacity. The Rust host reads the physical vector's capacity. The type
parameter on the storage operation identifies which of the two buffers is being
observed in the translation. A growth uses the same allocation history for both.
The focused proof passes through the refusal case and root traversal.
Check the integrated public entry after regenerating the diagnostic helpers.

Application discovery uses one growing stack, one application vector and one name
entry vector of different element types. Its slot tables and visit marks are reserved
when empty. The expression index has one growing node vector and fresh replacement
slots. Check that the assumptions on the host cover their actual writes and fallback
to exact reservation.

The checked planner reuses the counted member index for each definition. It reads the stored
occurrences to find applications. `indexed_walk` proves that the choice of index preserves the
walk. `counted_roots` proves the exact number of member and unit-row roots. `collect_checked`
follows the allocation history through the definitions in order, including empty definitions
and a refusal at any definition. `checked_calls` preserves the verdict and ordered diagnostics.

The planner appends directly to one output per definition. Each root uses its own stack.
`checked_children`, `checked_visits` and `checked_roots` follow its writes through a
suspension of the allocation sequence at any required growth. A pop leaves the slot available
to the next child. Positional operand access removes the need to allocate temporary vectors for
parts and children. `children_view` proves agreement with the language even before validation,
including unequal operand and annotation lengths.

`application_storage` proves that every intermediate application write fits the exact count.
A program with no applications requests no application storage.

The successor graph uses the traversal queue to count destinations before reserving
each source row. Two equal-length vectors may have different spare capacity. Counting
each row separately removes the need to predict that capacity. `ac_counts` and
`ac_write_fits` cover every occurrence, including duplicates. An invalid target is
excluded from both passes. The host history through `checked_facts` and
`checkedPreparation` passed the 7,830-job focused build. Nine modules passed kernel
replay and all 13 axiom checks used only the permitted axioms. The 734 engine library
tests passed. The two query regressions above remain open.

Sealing and cycle detection share a queue and marks array. `ac_reached_history` bounds
every queue prefix. `spot_capacity_spec` and `spot_prefix` cover report locations, including
the scan for repeated sizes. `declaration_storage` bounds member entries and hash slots,
including duplicate labels. The annotation and member tables use the same checked reservation.

Scope, typing, ranking and report checks read operands in place. `operand_view` and
`operand_at` give the operand count and indexed child. Type inference keeps only the
count in each frame. `Growth.append_checked` distinguishes a vector layout overflow from a
host refusal even when the new index itself fits.

Preparation interns each unit size as it visits the row, in definition and table order.
`intern_rows_spec`, `intern_tables_spec` and `intern_sizes_spec` preserve the expression
table prefix and uniqueness across repeated measure and unit pairs. No temporary list of
pairs is needed. Both expression storage and replacement hash slots use checked
growth during preparation. Check the physical capacity assumptions as described above.

Scope diagnostics borrow the path during the predicate and duplicate checks. Only the
first occurrence of a reason at its spot owns a copy. The event order for a new
diagnostic is path storage, then the report slot. The runtime checks the report
layout against 128 bytes at compile time. `reports_layout64` bounds all distinct
reports of a representable program and `report_prefix_layout64` applies it to
each prefix returned by the translated Rust planner. The scope writer checks report
growth for both refusal and layout overflow. On 32 bits the latter can arise before
the report count reaches the index bound. A rejected request must stop before any
copy or push that needs the denied slot. The duplicate and false-predicate cases
skip both grants, and a root reason skips the path grant. `Writer.Through` preserves
each write across the three diagnostic kinds. `reports_checked` connects this
sequence to the translated traversal. `checkedPlan` accounts for the suffix on
rejection, and `checked_accepted` proves that successful admission needs no
diagnostic buffer observations. For a 64-bit target, `report_writes_layout64`
bounds scope and ranking paths and the shared report buffer. `diagnostic_grants64` proves that
the checked planner returns the complete ordinary verdict exactly when the host
grants its recorded allocations. The scope and ranking writers check path copies and report slots.
Ranking merges repeated failures in place, retaining the first path and combining
the flags from all rows. `tracks_ranking` includes the pathless unit-rank reason.
The typing pass transfers each discovered failure path into the member or unit-size
report. Only the consumed slot changes. A duplicate unit-size path leaves the first
report in place and combines its secondary flag with that of the later failure.
The typing writer checks growth through the same host. `tracks_typing` covers the five
kinds of spot. `ReportPrefix` records occupancy independently of the secondary flag of
a size failure. The direct proof still checks the exact final flags. A merge consumes
no additional grant, even in a full vector. The focused Lean checks reached
`CheckedPreparation` and `DiagnosticGrants`. The integrated build passed 9,308 jobs and all 568 axiom checks for these writers.
The scope walk reads only the common prefix of operands and annotation children.
Each size diagnostic checks the unit rows in place with one annotation. Scope,
typing and ranking use that same check. A failed row cannot discard a separate
ranking reason. The typing queue moves paths out of consumed slots and retains
the relation to the unread suffix.

The layout proof covers position vectors and child paths on both widths. Rust
checks the position size at compile time. The checked walk reserves each full
child path before copying the parent and then requests the next queue slot.
The new refusal test covers the root and both child writes of a binary expression.
The checked admission proof composes queue writes with subsequent diagnostic
writes. Each queue uses the growth policy at its own starting history. The
trace retains temporary positions even when duplicate reasons leave the output
unchanged. Accepted programs require neither scope queues nor report slots. The focused
proofs, all 746 library tests, formatting, Clippy and the wasm32 runtime check
passed. The 21 affected proof modules passed independent kernel replay.
The public Lean build completed all 9,324 jobs and all 588 axiom reports
used only the permitted axioms.

The typing checks now scan matching unit rows in table order without a pair
vector. The cursor advances to the row after a match. Its Lean invariant
counts exactly the matches before the first unread row. The focused scan
and duplicate tests and all 747 library tests passed, including on the
independent rank failure. Rust formatting, Clippy and the wasm32 runtime
check passed. The extracted cursor and all five consumers passed the focused
Lean checks through checked admission. All 12 changed modules passed kernel
replay and all seven axiom reports used only the permitted axioms.

The ranking queue transfers each consumed node and its buffers. A new
failure takes ownership of its path. Joining rows transfers new paths and
merges secondary flags in place on duplicates. All seven ranking tests and
747 library tests passed, including ownership checks for both cases.
Formatting, Clippy and the wasm32 runtime check passed. The cursor invariant
for unread entries now applies to both typing and ranking. The focused checks reached
checked admission. All five modified modules passed kernel replay.

The discovery trace records pending entries and failed leaves in order.
The Lean prefix proof counts each queue entry and transfer and bounds the
64-bit layouts by the annotation size. The temporary typing queue checks
the root, each child path and queue slot, and each transfer to the vector
of failures. The refusal test covers all seven growths of two occurrences
of one missing name. All 748 library tests, Clippy, formatting and the
wasm32 runtime check passed. The first extraction rejected early returns
inside two loops. The conditional writes now have separate helpers.
Extraction passed. The checked admission and preparation proofs now include
the discovery writes and the effects of earlier requests on later grants.
All 35 changed modules passed independent kernel replay, as did checked
preparation. The 20 focused axiom checks used only the permitted axioms.
The public build completed 9,346 jobs. All 1,400 proof files were reachable
and all 614 requested axiom checks used only the permitted axioms.

The ranking decision and the diagnostic traversal now share one check.
It borrows the root and moves each queued item once. Eight modules passed
independent kernel replay. The checked ranking walk reserves each queue
slot and failure slot before use. The Lean proof follows these operations
through members and repeated unit rows to checked admission and preparation.
All 18 focused axiom checks, 749 library tests, Clippy, formatting and the
wasm32 runtime check passed. The failure test denies each successive growth.
All 27 ranking discovery modules passed independent kernel replay.

The cross-row merge requests a slot only on the first occurrence of a path.
Duplicates update the original secondary flag in place. The proof follows
each reservation through admission and preparation, including refusal after
earlier successful insertions. All 20 focused kernel replays, 24 axiom
checks, 750 library tests, Clippy, formatting and the wasm32 runtime check
passed. The integrated Lean build completed 9,362 jobs. All 638 axiom checks passed.

Ranking appends children to the checked queue directly in part order. The
new suffix determines which children to test before reporting the parent.
A body without an inferred element type requires no child slot. The proof
covers path and slot denial separately. The regression denies each of six
successive growths. All 23 kernel replays and 42 axiom checks passed.

Typing diagnostics borrow each pending scope and use the member index for
operand and unit-size checks. Only enqueued children and body scopes need
their own binders. The focused proof through admission and preparation
passed 27 kernel replays and 46 axiom checks. All 751 library tests, Clippy,
formatting and the wasm32 runtime check passed.

Scope, ranking and member validation now reuse
the first-member index for type inference, projection ranks, size checks
and declaration checks. Standalone checks use the same semantics without
a supplied index. All five scaling tests passed. The two strict-veto query
cases still return the additional x and y, respectively. All 38 modules
in the member validation check passed kernel replay.

The shape check and its diagnostics inspect key member types in place.
No key-part vector or copy of a dimension is needed to validate a declaration.
The regression checks missing labels, duplicate labels, unsuitable types,
misplaced ranges and a valid key in full diagnostic order. All 752 library
tests, Clippy, formatting and the wasm32 runtime check passed. The scan agrees
with Program.KeyOk and preserves diagnostic order. Twenty modules passed
kernel replay and 63 axiom checks used only the permitted axioms.

Ranking diagnostics reserve inherited and new rank and layer pairs together
before copying the path and appending a child. An empty copy requests no
storage. The refusal test checks all six requests across two children.
All 753 library tests, Clippy, formatting and wasm32 passed. The checked
traversal through admission and preparation passed 34 kernel replays and
64 axiom checks.

Ranking children now acquire binder storage before the operator pairs.
The child test covers all eight requests. A separate refusal test covers
nested dimensions, instance identifiers and key parts. All 754 library tests,
Clippy, formatting and the wasm32 runtime check passed. The checked scope copy through
ranking, admission and preparation passed 68 kernel replays and 72 axiom
checks. The combined build passed 9,384 jobs and its axiom audit.

Typing now reserves a scope for each child entering the queue. Both
diagnostic walks check a list body by adding its nearest binder to the
typer directly. All 755 library tests passed, including denial of each
nested child allocation. The typing walk passed 29 independent kernel replays and 74
axiom checks through checked preparation. The inference memo is separate.

The diagnostic name walk owns its scope. It moves the inherited types
without copying their buffers and asks for one new slot only on entering
a typed list body. All 757 library tests, Clippy, formatting and the
wasm32 runtime check passed. The name walk passed 25 independent kernel replays
and 80 axiom checks through checked preparation.

Diagnostics use the element of an already inferred list without constructing
a second type cache. This passed 757 library tests, the wasm32 runtime check,
Clippy, formatting, 14 kernel replays and 81 axiom checks. The combined build
for both earlier diagnostic walks is running.

The inference memo builds a row before publishing its index. Existing
expressions grow only their scope results. The checked write agrees with
the direct write on success and preserves the original rows and index
on refusal. Both the initial and replacement indexes use checked growth.
The row proof passed 22 kernel replays, 87 axiom checks and 759 library
tests.

The inference loop now passes its host to the memo, its active frames and
the parent operand vectors. A completed child leaves a reusable frame.
The refusal regression visits two distinct children and a repeated one,
then reads the cached root. All 764 library tests, Clippy, formatting and
the wasm32 runtime check passed. Lean proves the history through each
turn and the loop, including refusal before a subsequent turn. The loop
passed 19 kernel replays and 112 axiom checks.

The caller now passes its host through creation of the memo, installation
of inherited binders and the optional nearest binder, and the first frame.
All 765 library tests, Clippy, formatting and the wasm32 runtime check
passed. The caller proof passed 22 kernel replays and 124 axiom checks.
It includes refusal while copying a type on a scope hit. Extending an
inherited scope with a separate nearest binder makes the same requests
and returns the same result as installing the entire scope at once.

Inside a list rule, inference now asks the host before copying the element
and before inserting a new scope. The list rule passed 28 kernel replays
and 132 axiom checks. The integrated frame proof built all 9,406 jobs.
The combined list and scope build passed all 9,418 jobs and the axiom audit.

Given, name, binder, choice and violation rules borrow candidate types and
reserve the result only after acceptance. The focused Lean checks passed
through diagnostics and preparation with 147 axiom reports and 31 kernel replays. Instance,
application and projection now reserve their definition vectors through
the host. Subtyping reads the keyed definition set in place. A projected
row has its instance supertypes but cannot retain a local row type.
The compiler still uses the owned callee type when building evidence.

The twelve list rules use checked copies of list bases and result elements.
Operand inspection borrows the element. The list constructor reuses the
checked element for its result. All 771 library tests, Clippy, formatting
and the wasm32 runtime check passed. The instance, subtype and list proofs
passed 45 separate kernel replays and 161 axiom checks in the focused build.

Range formation and endpoint extraction request space only for accepted
dimension copies. Membership compares the borrowed measure. All 772 library
tests, formatting, Clippy and the wasm32 runtime check passed. Lean verified these rules against the translated Rust.

The lookup rule compares the scalar type of each operand to the declared
part and uses the checked list base for the result. A mismatch requests no
result storage. Validation compares a declaration to the expected key in
order without constructing a second key. The 774 library tests, Clippy,
formatting and the wasm32 runtime check passed. The focused build through key validation
passed 46 individual kernel replays and 179 axiom checks. The public build through key validation
passed all 9,420 jobs and the axiom audit.

For unique and index, the planner now requests space for the first
definition’s key and checks every definition against those parts. All
776 library tests, Clippy, formatting and the wasm32 runtime check passed,
including refusal of each request, an incompatible second definition and
a missing label before the last dimension of a local row key. The focused
Lean build passed 50 kernel replays and 198 axiom checks.

Append uses checked list bases and reserves the sum of the two definition
counts for a sorted merge. Equal scalar elements reuse the first value.
Three checks for instance types inspect the element directly. All 777
library tests, Clippy, formatting and the wasm32 runtime check passed.
Lean proved that the merge reservation fits the index type and bounds
the union. The focused build checked the calls through diagnostic delivery,
with 55 kernel replays and 213 axiom checks.

Unit typing borrows instance sets, checks row definitions and reserves
the factor pairs after validation. The 778 library tests passed. Primitive
typing uses local arrays for one or two operands and checks nested copies.
All 779 library tests passed, including refusal on the second operand.
Clippy, formatting and wasm32 passed for both changes. Lean proved
the factor and operand calls through the diagnostic paths. Unit checks
passed 55 kernel replays and 221 axiom checks. The primitive checks
passed 55 kernel replays and 228 axiom checks. The public build through operand handling passed all 9,424 jobs and 820 axiom checks.

Arithmetic type inference borrows both dimensions. When the result needs
storage, it checks the copy, merge or scale buffer. The 780 library tests,
Clippy, formatting and wasm32 passed. The focused Lean build proved
the operation results and host decisions through checked preparation.
All 65 kernel replays passed. The 244 axiom checks used only the permitted axioms. The unit dimension and caller proofs are covered below.

Unit size validation compares the multiplicities of borrowed factors,
including repeated measures with signed exponents. It no longer needs a
vector of pairs or a vector of flags. All 781 library tests, Clippy,
formatting and wasm32 passed. The loop proofs passed 10 kernel replays and nine axiom checks.

The initial walk retains one end offset per member and unit row. Scope and
`given` checks borrow the exact slice for each declaration. All 782 library
tests, Clippy, formatting and wasm32 passed. The slice correspondence and storage
proofs passed 37 kernel replays and 20 axiom checks in isolation.

Planning checks application names in one index per definition. It counts
occurrences, including repeated uses of one expression, and reuses that
count for application storage. A definition with fewer than two applications
requires no index. The refusal test counts both new reservations. All 783
library tests, formatting, Clippy and wasm32 passed. The checked index and
its integration with the shared walk passed 27 kernel replays and 29
axiom checks. The public integration build exposed a planner and query declaration name collision. The planner uses `DefinitionWalkRep`. The public build passed 9,436 jobs and 860 axiom checks. The preceding
dimension and multiplicity changes passed the public build and 845 axiom
checks.

The shape of the evidence is equivalent to agreement on operand count at
every paired occurrence, including the root. Lean checked this equivalence.
The planner uses the shared walk for scope decisions and member diagnostics.
The 783 library tests, Clippy, formatting and wasm32 passed. The member and scope proofs passed 41 kernel replays and 34 axiom checks.
Unit diagnostics now use the same declaration slices. A reverse pass over the
existing diagnostic queue marks whether all paired children fit before the
forward pass emits faults. The nested mismatch regression checks both sibling
paths and reuse of the queue storage. All 784 library tests, Clippy, formatting
and wasm32 passed. Unit diagnostics passed 18 kernel replays and 36 axiom checks. The reverse
pass passed 43 kernel replays and 42 axiom checks.

Type inference now derives the 64-bit layout bounds of its recorded requests
from admission, operand counts, active paths, distinct expressions and scopes.
The checked inference proof passed 15 kernel replays and 33 axiom checks.
Scope diagnostics ask the caller for space before inferring the list operand.
The refusal tests cover every prefix, including the final binder reservation
for a typed list. All 785 library tests, Clippy, formatting and wasm32 passed.
The proof that these requests occur at the correct diagnostic prefix passed
23 kernel replays and 41 axiom checks. Member inference now records temporary storage
on successful admission. List validation and preparation inherit that history
even with zero reports. The proof covers all intermediate type copies on
64-bit machines and checked layout on narrower hosts. The focused run
replayed 16 proof modules and the audit module with 57 axiom checks.
The two unit-size scans now use the same checked inference in Rust. A
refusal test exercises every prefix across duplicate rows in both scans.
The five unit-size proof modules and their audit passed kernel replay,
including eight axiom checks. All 786 library tests passed.
Discovery now asks before inferring each ordinary operand, list operand and
nested body. The two exact refusal tests cover all 17 and 56 requests,
respectively, retaining their failure paths and secondary flags. The library
suite, Clippy, formatting and wasm32 passed. The Lean proof tracks temporary
inference separately from slots for queued children and discovered failures.
The combined unit and discovery checks passed 23 kernel replays, including
the audit module, with 16 axiom reports. Ranking now checks operand inference
before appending a list body, including a failed operand that yields no
child. The two ranking tests check all seven and fourteen requests. The
correspondence proof passed eight kernel replays, including eleven axiom
checks. Secondary classification now checks projection, unit, keyed and
list-body inference, preserving the caller's history when a request fails.
The ranking proofs passed 14 kernel replays and 20 axiom checks.

The planner now transfers an inferred set of definition IDs directly to its
consumers and keeps the single ID of a row inline. A projected member with
strictly lower rank needs no type inference for the same-rank row rule.
The library and 32 focused list and branch tests passed. The instance
proofs passed 23 kernel replays and a further five after consolidation,
with 32 axiom reports. The preceding unit and discovery integration
passed 9,446 build jobs and 887 axiom checks.

Scope diagnostics and untyped leaves now check unit-factor inference
through the name check. The proof follows the precise destination scope
and includes temporary inference before a failed leaf is recorded.
The factor loop stops at the first invalid measure, absent size or
refusal. All 788 library tests, Clippy, formatting and wasm32 passed.
The focused Lean checks passed 20 kernel replays and 21 axiom reports.

The combined inference and instance checks passed 9,456 build jobs and
887 axiom checks. The scope decision now checks root and child queue
entries, binder copies and body inference. The member, table and unit
proofs carry each prefix through early returns and diagnostic delivery.
The focused run passed 19 kernel replays, 21 axiom checks, 789 library
tests, Clippy, formatting and wasm32. Full integration passed 9,464 jobs
and all 895 axiom checks.

The unit name and scope-factor build passed 9,460 jobs and all 890
axiom checks. The ranking queue now checks each inherited scope, operand
copy and insertion with the caller's host. Diagnostics include the
initial decision, every child check, and the check at the current path.
The successful case also carries a history when no diagnostic is written.
The focused proofs passed through preparation. The 790 library tests,
Clippy, formatting and wasm32 passed. All 32 changed proof modules and
the focused audit passed kernel replay with 25 axiom checks.
Avoid rechecking every descendant for each ancestor while
preserving the original innermost failures and their order.

For an own measure, admission and diagnostic generation check growth
as each definition holding a table is discovered. The connectivity search
reserves one slot per holder. All 791 library tests, Clippy, formatting
and wasm32 passed, including denial of each reservation. The proof through
preparation passed 12 kernel replays and 16 axiom checks.

Derived measures now use the same reachable declarations to detect a
return to the root and compute the dimension. The queue checks each
growth. Validation stops on a cycle through the root. Diagnostics
finish the walk to report dimension errors as well. The prefix invariant
and its cycle criterion passed Lean. All 792 library tests, Clippy,
formatting and wasm32 passed. The translated walk and both callers
passed 13 kernel replays and 17 axiom checks. The combined planner
integration for the ranking queue, connectivity and derived measures
passed all 8,120 jobs and 26 axiom checks.

Dimension rounds now alternate two checked outer tables and move out
the result. The 793 library tests, Clippy, formatting and wasm32 passed.
The proof covers success and refusal through admission and diagnostics.
All ten kernel replays, 20 axiom checks and 8,120 planner jobs passed.

Natural conversion, addition, subtraction and multiplication have a
checked path through every working buffer and shorter normalised copy.
The proofs include the caller's prior allocations, denial at either
reservation and index exhaustion before a request. Four kernel replays,
nine axiom checks, 794 library tests, Clippy, formatting and wasm32 passed.
The public integration build passed all 9,472 jobs. All 1,459 proof files
were reachable and the 932 axiom checks used only the permitted axioms.

Dimension terms use those checked operations. Cancellation skips the
term write. The translation, focused proofs through both callers and
15 kernel replays passed. The 36 axiom checks used only the permitted
axioms. The four-round regression exercised refusal at each growth.
The shared planner check includes the unit-size diagnostic below.

The unit-size diagnostic now requests storage for the expected dimension,
including its final coefficients. All 794 existing library tests and the
additional refusal test passed. The diagnostic writer now carries the checked result. Nine kernel replays
passed. Integration through the site vector caller passed 8,128 jobs
and 46 axiom checks.

Unit expression inference now checks each factor and its dimension, including
the result buffer. Cancelling terms need no storage for the cancelled output.
All 796 library tests, Clippy, formatting and the wasm32 check passed.
The focused planner build on the new extraction passed 8,128 jobs and
63 axiom checks. The expression and append proofs passed kernel replay.

A host may grant spare capacity for one vector and only the exact size for
another of the same length. The inference proof now uses the capacity at
each write, from scope insertion through the operand, frame, result and
memo buffers. Diagnostic discovery passes the actual history into each
inference call. A fixed schedule remains valid. With observed capacities,
the diagnostic writer requires the history to determine the live host
state. The focused builds passed 8,128 jobs each. The successive audits
covered 75, 91 and 101 declarations with only the permitted axioms.
Kernel replay passed for the affected proof modules.

Preparation now requires the node capacity only on a miss after the
actual preceding declarations. The proof splits the allocation history
at each row, table and definition. The focused build passed 8,128 jobs,
113 axiom checks and seven kernel replays.

The runtime uses checked storage while validating expressions, annotations,
source locations, unit bases and dimensions. Rejected programs reserve
diagnostic slots and copy each file name through the same host. Runtime
validation lies outside the extracted Core. Both generated Lean files
are byte-identical after making the checked dimension call crate-visible.

`checkedLoad` composes the checked Core operations for an ordinarily successful
load. It keeps the final live host state on success. A stop identifies both the
returning call and the first unsuccessful required event. `checkedValidationTables`
covers the compiler's separate annotation, declaration, unit and application
indexes. Search observes capacity at reached writes, including the point after
a slot-table replacement. The diagnostic proof accepts distinct spare capacities
for stack frames, operands, memo entries, rows and results.

Runtime preparation builds row metadata with checked key tables, grouped vectors,
sorted selection and sealed-path indexes. The same host covers source bases and
intermediate buffers. Refusal tests compare the complete prefix at every denied
allocation and verify that failed index insertions preserve earlier values.
The Lean results concern the extracted Core. `RowAligned.hit`, `checkedRowAdd`
and `rowIndexFull` cover the dense buffer and its key index, including the first
slot allocation and later replacements. The Rust tests check the runtime adapter.

Program and input validation enforce the numeric representation used by the
proofs. A small fraction cannot be supplied under a large-number tag.
`large_form_iff` proves the tag check for well-formed parts. Validation tests
exercise both numerator and denominator at 2^127 and one below it.

The focused planner build passed 8,134 jobs. Fresh extraction and the full
Lean build passed 9,497 jobs. All 1,017 distinct axiom reports used only the
three permitted axioms. All 1,468 proof modules are reachable from the public
targets. The final planner checks included 25 independent kernel replays.
Formatting, recursion checks, Clippy, wasm32 runtime checks and build, packaged
layer builds and the five release scaling tests passed. The full engine run
passed 4,252 of 4,254 tests with none skipped. The two phase 3 veto cases
still return an extra `x` or `y` in the query. Their assertions are unchanged.

Execution and explanation still require work. Every required growth must preserve
the caller's history, and refusal must stop before any use of the new slot.
Keep the existing index proofs and the all-granted result. The separate size proof starts
with the missing-key lookup bound.
