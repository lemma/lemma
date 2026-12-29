# Plan: `answering` on every machine, and when a call completes

The five phases below govern work after checkpoint `5ef2af26`. Retain the completed 32-bit proof, including wasm32, and every existing 64-bit return guarantee.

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

Implement the restored veto inspection within phases 2 and 3.
Begin with the outcome specification and proof audit. Finish evaluation safety
and sharing with inspection, then implement the dependency algorithms once
for the full language. The compiler now lowers inspection after the focused Core dependency
checks and kernel replay. CLI work is deferred.

Start from Rust patterns already translated by Charon and Aeneas. Use
separate scans, shared references and single-row helpers to keep fallible
loops and borrows simple. Check unfamiliar constructs in the smallest
meaningful extraction before extending them or writing downstream proofs.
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
calls. Rust refusal tests exercise the adapters outside extraction. Phase 2 covers evaluation, constant validation and explanation below.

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
The compiler lowers all four forms of veto inspection. Public dependency
proofs cover relevant inputs, including the distinction between changing
the result and changing only the explanation of a permanent violation.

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
and repeated squaring.

[Arithmetic dispatch](engine/verification/lean/Proofs/Math/ApproximateDispatchStorage.lean)
now carries the caller's allocation history through rounding and all ten
approximation functions. Each numerical theorem uses the checked call,
including exact roots, domain failures and undecided rounding. The
focused build passed through `LinkApproximate`. The 20 focused axiom
reports used only the permitted axioms. All 25 selected Rust tests passed.
[Primitive application](engine/verification/lean/Proofs/ExecutionArithmeticCall.lean)
now carries those requests through evaluation and explanation replay.
An amount raised to a whole power checks its dimension before its
magnitude. Failures for domain and precision retain the ordered operand
IDs. Exact operations and folds keep their narrower bounds. Lean checked
the affected modules through family evaluation and replay. All 22 focused
axiom checks used only the permitted axioms. The explanation test now
checks the retained read buffers for both additions. All 359 Core tests passed.

[Indexed lookup](engine/verification/lean/Proofs/Steps/KeyedLookup.lean)
now compares the original value IDs. The proof covers failed groups,
binary searches, containment and exact matches. On every successful
allocation history the search selects the same stored instance or the
same miss. [Checked execution](engine/verification/lean/Proofs/ExecutionLookup.lean)
keeps the table first in the read list and copies only the keys into
the diagnostic. The focused Lean build reached family evaluation and
explanation replay. The 18 focused axiom checks used only the permitted
axioms. All 360 Core tests passed.

[Key reads](engine/verification/lean/Proofs/ExecutionKeyRead.lean)
for unique and index carry the same host through forcing a list element,
interning a key frame and appending each matched place and outcome. A
memo miss stops the scan before either append. The optional initial read
shares the same buffer as the fields. Distinct key frames bound the
partial scan on both machine widths. The direct step and cursor proofs,
14 focused axiom checks and 360 Core tests passed.

[Both passes](engine/verification/lean/Proofs/ExecutionReadKeys.lean)
now preserve the incoming allocation history through the first missing key,
the cursor retry and the complete read. The second pass keeps repeated
instances in order and reuses their interned cells. Refused writes leave
a valid heap that extends the starting heap. All 360 Core tests and the
13 focused axiom checks passed.

[Row parsing](engine/verification/lean/Proofs/ExecutionKeyRows.lean)
and [empty key ranges](engine/verification/lean/Proofs/ExecutionKeyParts.lean)
carry the allocation history through each row, each exact comparison
and each empty field. Parsing stops at the first malformed row. The
ordered result retains the original IDs. All 37 focused Rust tests and
11 focused axiom checks passed.

[Validated spans](engine/verification/lean/Proofs/Steps/KeyedShape.lean)
supply their stored endpoints to the binary search. Reading a kept
span no longer compares its endpoints again. New spans, comparisons
against sweep boundaries and [scalar fields](engine/verification/lean/Proofs/Steps/KeyedHash.lean)
use checked arithmetic. The heap extension proof, both keyed
operations, lookup and the cursor passed focused Lean checks. All
14 focused axiom checks used the permitted axioms. The large-number
test refused each growth in turn, including probes on both boundaries.

The [conflict sweep](engine/verification/lean/Proofs/Steps/KeyedSweep.lean)
and [group marks](engine/verification/lean/Proofs/Steps/KeyedGroups.lean)
carry the allocation history through sorting, endpoint comparisons and
per-kind buffers. All 38 targeted Rust tests and 14 axiom checks passed.

[Candidate collection](engine/verification/lean/Proofs/ExecutionKept.lean)
preserves the incoming history through scalar checks, retained positions
and range marks. The range index and the violation-source index share
checked insertion. A row can add one mark per range position. The total
number of marks is bounded by the number of key values. A test
replays each refusal across 48 rows and 24 key lengths. The 362 Core tests
and 12 focused axiom checks passed.

Conflict detection and lookup indexing use the same
[collision search](engine/verification/lean/Proofs/Steps/KeyedConflict.lean).
A successful hit compares the exact fields of the first matching group.
A miss excludes every group in the chain. The checked search and range
position vector preserve allocation history. All 39 targeted tests and
11 focused axiom checks passed.

The [conflict scan](engine/verification/lean/Proofs/ExecutionKept.lean)
carries the same history through group headers, members, collision
links, marks, sort buffers and the final row vector. Successful scans
return exactly the conflicting positions in input order. All 39 targeted
Rust tests and 13 focused axiom checks passed.

The [diagnostic loop](engine/verification/lean/Proofs/ExecutionKeyIssues.lean)
creates the subject once, visits empty fields before conflicting keys
and keeps the first occurrence of each source. A refused write preserves
the earlier heap and the exact allocation history. All 41 targeted Rust
tests and nine focused axiom checks passed.

The [lookup builder](engine/verification/lean/Proofs/ExecutionLookupIndex.lean)
carries the same history through both hash tables, group links, members,
range positions and stable sorting. It skips empty ranges. Lean checked
the direct and storage-aware results, including seven focused axiom
reports. All 47 targeted Rust tests passed.

[Table publication](engine/verification/lean/Proofs/ExecutionTablePublish.lean)
now reserves the two payload columns, registry, cell and mapping before
publishing the table. On refusal the logical heap is unchanged. On success
the ID, heap and lookup index agree exactly with direct execution. All
48 focused Rust tests and 11 focused axiom checks passed.

[Checked dispatch](engine/verification/lean/Proofs/ExecutionKeyStep.lean)
now carries one history through suspension, collection, strict violations,
diagnostics and publication for `index` and `unique`. Collection from row
zero certifies the skipped prefix on resume. The bound uses the operand
length times the declared key width plus one per row. Focused Lean checks
reached evaluation, family results and explanation replay. All 11 focused
axiom checks and 49 Rust tests passed, as did Core Clippy and formatting.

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
return through the last evaluated root when the work and layouts fit and
all requests are granted. The extracted entry reserves the root heap
before interning, including when a caller invokes it directly. The
returned host and stack carry the complete history of those visits. A
request with unused paths pays once for cells beyond the initial allowance.
The original work bound still suffices for an encoded request.

When the ordered violation sources already occupy the end of the last ID
chunk, a new cell shares that range. Lean proves the suffix check and the
contents of the result for both sharing and copying. In the regression, a
chain of 256 missing and final causes stored 256 IDs across all intermediate
sums. Reading a cause again preserved the order in the explanation.
When a single operand carries a violation and its source IDs increase
strictly, the checked merge returns the original cell without allocation.
[The proof](engine/verification/lean/Proofs/ExecutionSourceReuse.lean)
uses distinct IDs to establish distinct sources. Other orders and duplicates
go through the first-occurrence merge.

Runtime delivery uses the caller's storage when comparing fractional date
endpoints before storing their offsets. The regression checks every refusal
with reversed endpoints whose denominators exceed the compact representation.

[The evaluation loop](engine/verification/lean/Proofs/Machine/RunBody.lean)
now uses the stack's checked storage for each retained read vector. It
extends the history left by memo publication. A hit adds no vector and
ordinary evaluation does not retain one. The loop proof accepts the same
storage contract as explanation replay.

[Rule expansion](engine/verification/lean/Proofs/Machine/PlaceChecks.lean)
now carries one allocation history through the retained reads and the
expression parts in the current frame. The distinct places fit the number
of memo entries plus the number of framed parts. Repeated places keep
their first position and need no extra slot.

[Value traversal](engine/verification/lean/Proofs/Machine/ScanChecks.lean)
now carries the caller's storage history through the three indexes,
the pending place and instance rows and the stack of ready values.
The proof bounds each row by heap cells. A pop keeps its allocated
slot for the next push. Focused extraction and translation passed,
as did the loop and caller checks, eleven axiom reports, runtime Clippy
and 31 focused tests. The refusal test checks every requested growth in
400 traversals against the search order.

[Member and size expansion](engine/verification/lean/Proofs/Machine/SweepCalls.lean)
preserves the incoming allocation history through frame interning and
ordered place insertion. A repeated member reuses its frame and index.
All named unit sizes for one instance share an anonymous frame. The
checked helper proofs cover refusal before each growth.

[Body traversal](engine/verification/lean/Proofs/Machine/BodyCalls.lean) checks
each row binding and ordered insertion. [The value sweep](engine/verification/lean/Proofs/Machine/SweepHistory.lean)
returns its original instance IDs alongside the member places. Heap
extension preserves the meaning of those IDs for unit expansion, so one
scan supplies both consumers. The direct sweep and total proofs passed
alongside the checked helper proofs.

[Total evaluation](engine/verification/lean/Proofs/Machine/TotalResponse.lean)
starts from the heap and allocation history left by the evaluated roots
or selected family. It interns the program root, builds its ordered member
vector and uses that vector as the queue. The processed index, retained
reads, visits, rule expansion, list elements and merged member and size
walks share one history. Under the physical storage contracts,
[checkedTotal](engine/verification/lean/Proofs/Runtime.lean) gives a total memo
covering every root evaluation, a work stop or a failed resource event.
The runtime publishes the replacement memo only on success.
For a total answer with work W given by `workFromCells`, `TotalRoom`
requires the index, step and buffer layouts to fit, including
`(3 * W + 2) * 96 < 2^(bits - 1)`. The sweep counts distinct member and
unit origins in the answer. Under those hypotheses and the storage
contracts, `checkedTotal_space` traces a stop to an actual refusal
after the response prefix. With all such requests granted,
`checkedTotal_returns` proves return and root coverage. The memo and
terminal host come from the same call to `total_with_host`. Any entry
can be explained from that state. If the replay layouts fit and the
host grants extensions of the prefix, the result satisfies `ExplainLaw`
and carries the history through the final output buffers. [AnswerLimit](engine/verification/lean/Proofs/Bounds/AnswerLimit.lean)
bounds evaluation, sweep and total from the program and request.

[Exact microseconds](engine/verification/lean/Proofs/Microseconds.lean) characterises
the signed 64-bit results of converting a well-formed rational in seconds.
The denominator must divide one million. The numerator and denominator
then fit the compact representation for every in-range result. The runtime
checks the compact components without allocating or rounding. The theorem
covers the arithmetic criterion. The Rust runtime is outside extraction.

[Trace paths](engine/verification/lean/Proofs/ExecutionTrace.lean) traverse the heap from
a represented path or frame. Each link attempts one append under the
caller's allocation history. Lean proves path order, nearest-first row
positions, the first refused write and return when all writes fit and are
granted. The storage bound uses the actual number of links. The runtime
uses these walks for source paths and traces. Its origin indexes, typed
value copies and formatting are outside extraction. The runtime tests
exercise refusals during nested traces and typed result delivery.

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
apply to the checked buffers. Both initial and replacement memos support
replay through the checked step dispatch.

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

Nested result traversal uses checked row selection, reads a pending thunk
without allocating a dependency vector and finds the existing member frame.
Runtime get and trace use the same host for nested resolution and result
copies. A range retains its checked pair in a vector. Consumers borrow
the two endpoints or take ownership with `into_pair()`. Root and nested
violation lookups both report allocation failure through `RequestError`.
The compiler maps raw outcomes privately. Caller-built data and compiler
formatting remain outside the checked runtime evaluation path. Query and
must storage follows in phase 3.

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
record. [The returned graph and key laws](engine/verification/lean/Proofs/Query/PublicLaws.lean)
connect coverage, shrinking, irrelevance, empty graphs and necessity to
the returned sets. Repeated concrete guards are analysed one at a time.

[Conditional regions](engine/verification/lean/Proofs/Query/ConditionalRegions.lean)
now bound relevant keys between semantic demand and explanation demand. The
[decision schedule](engine/verification/lean/Proofs/Query/DecisionSchedule.lean)
takes two passes per guard, including the target. Each pass considers only
surviving patterns. The schedule proof counts visits to patterns.
[Checked widening](engine/verification/lean/Proofs/Bounds/WideStorageRun.lean)
bounds decision slots and reverse-edge traffic, including skipped tests.
[Accepting traffic](engine/verification/lean/Proofs/Bounds/GuardTraffic.lean)
charges active probes against the existing solver budget. The direct
strict veto variants and the indirect reference have Lean proofs of sole
demand for `b`. Both Rust regressions pass with the selected starting places.
The translated ordered set operations now carry the host through union,
intersection and copies. A duplicate requests no storage. A failed
insertion preserves the first refused request and all preceding grants.
The checked public `must` call now connects initialization to the solver.
The graph builder has checked operations for pattern and edge storage,
terminals and path attachment. Focused refusal proofs cover initialization,
patterns, edges, terminals and complete key insertion through shared
prefixes. The pruning proof covers both adjacency scans, scratch storage,
renumbering and writing the edges and ends in order, preserving prior
grants through a refusal. The checked Needed graph composes initialization,
the Pending scan, shared paths and pruning. Its focused checks cover supplied
and defaulted keys and refusal after any previous grant. The Known entry
scan also carries the history through outgoing edges, node sets, cached
prefixes and matching chains, including repeated keys. The checked row-key
walk covers the initial stack, nested lists, both endpoints of ranges,
amount factors and the shared prefix index. Its loop uses the same decreasing
request cost as the row coverage proof. The shape check, selection of
fallback keys and unit discovery share this history across the full
consultation loop. The checked site walk preserves the trie language.
The runtime routes queries through one host from total evaluation to both
output graphs. The focused Lean checks connect world creation, Pending,
Needed, Reaches, Reach and Known under the stated buffer and room bounds.
The public result is the specified pair or a refusal after the preceding
grants. [The slot bounds](engine/verification/lean/Proofs/Query/DependencySpace.lean)
derive the required row, walk, edge, arity and mark counts after total
evaluation from the semantic program and request under the host layouts.
A resumed response carries its excess heap cells into both counts. The
checked traversal supplies the actual memo and the host after its grants.
Verify these changes with the full extraction and kernel replay
before exposing inspection to the compiler.

[Public demand](engine/verification/lean/Proofs/Veto/PublicDemand.lean)
proves that the inspection of a discontinued price times an open quantity
needs the quantity. The base accepting analysis gives no keys for the probe.
[InspectionScan](engine/verification/lean/Proofs/Query/InspectionScan.lean)
proves that a reverse scan from the requested memo entry gives exactly
the refined inspection set, and the semantic set on the inspection fragment.
The Rust scan returns the quantity with and without a supplied value.
The [public result](engine/verification/lean/Specification/Ir/InspectionScan.lean)
uses the inspection set for both `is veto` and `is not veto` and the
accepting set elsewhere. [Negation](engine/verification/lean/Proofs/Query/InspectionReported.lean)
preserves every mandatory key. The mixed-failure test checks both
polarities before and after supply, including each allocation refusal. The
[direct proof](engine/verification/lean/Proofs/Query/InspectionReturn.lean)
counts only memo entries in frames reachable from the inspected place.
Their number fits the existing accepting allowance. The checked proof
keeps the previous allocation history through the mark vector, frame
lookup, key interning and deduplication. The price and product themselves
retain their empty queries and vacuous mandatory results. The public contract and replay cover these cases.

The public fragment proof compares both results with semantic witnesses
and with every guard refinement. It covers root inspections of numeric
literals, Boolean and numeric inputs without defaults, references,
strict primitives, stated violations and nested inspections. The secondary
price is mandatory when the primary always gives an established veto
and the secondary is the only way to obtain a price. Keep explanation
inputs available in both analyses.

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

Missing lookup keys now accumulate matching instance IDs in one ordered
set across all tables. The [row proof](engine/verification/lean/Proofs/Query/RustLists2LookRows.lean)
establishes equivalence to the joins and existence of every instance ID.
The candidate loop leaves the heap unchanged. Its ordered index and
result buffers inherit the incoming host. The [checked scan](engine/verification/lean/Proofs/Query/LookupWrites.lean)
also threads that host through scalar comparisons in row order, including
repeated key positions. The [key-input proof](engine/verification/lean/Proofs/Query/DecisionInputs.lean)
covers copying the sets of outcomes up to the first empty or missing
place. A missing place suspends with the accumulated allocation history.
Carry the host through concrete search after lookup dispatch.

The [key position proof](engine/verification/lean/Proofs/Query/LookupPositions.lean) covers
growth of the distinct places and the position of each key, including
duplicates. List operations borrow the ordered list IDs.
The [read pass](engine/verification/lean/Proofs/Query/GatherReads.lean) starts with
the existing host history. It preserves the first occurrence of each
place and checks the index before the ordered buffer. With sufficient
layout space every stop identifies an actual refusal.

The [lookup decision](engine/verification/lean/Proofs/Query/LookupDispatch.lean) connects key
positions, input copies, ordered reads and matching rows to one host
history. The checked call either returns the direct decision, including
a suspension or handoff to search, or stops on a refused allocation under
the layout hypotheses. The public caller still uses the direct host.

[Opening a search choice](engine/verification/lean/Proofs/Query/ChoiceWrites.lean) checks
each witness, the place, its span and selection, then publishes the
first witness in the memo. Under the layout hypotheses a refusal
leaves the incoming memo unchanged. With all grants, the proof recovers
the frame and memo invariants in the existing search order. The
enclosing search still uses the direct host.

[Witness creation](engine/verification/lean/Proofs/Query/WitnessWrites.lean) checks the
missing and final sources, both Boolean cells of a condition and the
ordered outcome buffer. Under the layout hypotheses every granted run
returns the specified witnesses and adds at most five heap cells.
A denial identifies the first refused request in the inherited history.

[Outcome joins](engine/verification/lean/Proofs/Query/DecisionJoin.lean) preserve the allocation
history across all three component sets. When the result includes every list,
the join starts with an empty list index and skips the discarded list entries.
The checked join returns the same representation as the direct join or
stops on the first failed growth. The checked caller supplies the
size and storage hypotheses.

[Outcome classification](engine/verification/lean/Proofs/Query/OutcomeWrites.lean) bounds the
range traversal stack by the heap length and checks both endpoint writes.
[Gathering](engine/verification/lean/Proofs/Query/SearchGatherWrites.lean) covers a single
outcome with its reads, another result with its reads, and an outcome set
alone. Under the stated layout and storage hypotheses a successful call
agrees with the direct result. A failed call includes the preceding writes
in its history and the caller must discard the unfinished result.
[Search setup](engine/verification/lean/Proofs/Query/SearchResumeWrites.lean) checks
the initial memo, each fixed entry and the remaining missing places
against the caller's allocation history. Backtracking replaces the last
outcome in place. The hash index depends only on places, so it remains
valid without a new allocation. Exhausted choices still pop in order.
The shared search loop passes the host through each operation.
[Search boundaries](engine/verification/lean/Proofs/Query/SearchStart.lean) prove that
every startup reservation precedes the first branch and that backtracking
to exhaustion returns the specified result or stops at a denied write
of a remaining need. The direct specialization retains its semantic and
work proofs. The [checked loop](engine/verification/lean/Proofs/Query/SearchTurns.lean)
terminates given a decreasing transition at each active branch. The
[missing](engine/verification/lean/Proofs/Query/SearchMiss.lean),
[completed](engine/verification/lean/Proofs/Query/SearchDone.lean) and
[represented](engine/verification/lean/Proofs/Query/SearchWitness.lean) cases prove those
transitions after a successful checked step, under their layout and
representation hypotheses. Empty witness sets advance without a push.
A failed growth preserves the allocation history through the refusal.
[Branch dispatch](engine/verification/lean/Proofs/Query/SearchBranch.lean) connects
these cases to the loop and charges distinct reads, including prefixes
with duplicate inputs. [Checked resumption](engine/verification/lean/Proofs/Query/SearchCheckedStep.lean)
preserves both size checks around the operation. [Given inputs](engine/verification/lean/Proofs/Query/SearchGiven.lean)
use the path lengths checked by Rust at the tighter step allowance.
At any reachable search cursor the supplied and local cases preserve
the host history through successful delivery or the first denial,
given space for the program, request index, heap and supplied value.
[Ordinary operations](engine/verification/lean/Proofs/Query/SearchOperator.lean)
use the evaluator's checked writes at the current search memo.
[Checked search](engine/verification/lean/Proofs/Query/SearchChecked.lean) composes both
paths from the fixed memo to the last join. The [prefix proof](engine/verification/lean/Proofs/Query/SearchPrefix.lean)
counts the visited nodes and the next step against the rule's work.
[Search space](engine/verification/lean/Proofs/Query/SearchBudget.lean) derives branch
bounds from entry limits, including the actual memo and witness pool.
[Checked lookup](engine/verification/lean/Proofs/Query/LookupBudget.lean) carries the
decision's allocation history into that search. Only a pinned table
needs a row bound. The shared rule budget supplies it. The caller still
owes the entry byte limits and host storage invariants. Public query
and must still use the direct entry.

[Strict folds](engine/verification/lean/Proofs/Query/FoldBudget.lean) carry the same history through
the initial indexes, optional value search, join and distinct operand reads.
The search returns a bound on the heap it actually built. That bound pays
for the join. [Operand construction](engine/verification/lean/Proofs/Query/FoldOperandWrites.lean)
starts from the actual node, preserves duplicates and selects the unit
row in the owning instance. The first reservation can stop the call.
On success its cost precedes every fold reservation. Public dispatch
still uses the direct host.

[Member projection](engine/verification/lean/Proofs/Query/ProjectChecked.lean) borrows
the instance IDs and builds one vector of member places. The checked
helper carries the caller's allocation history through frame creation,
missing members, joins and distinct reads. On suspension it returns the
first missing member and appends the remaining misses in order, including
repeated rows. For layouts that fit, refusal identifies the allocation
and the prefix the host accepted. The enclosing search and projection
pass that history through their combined dispatch.

[Ordered demand](engine/verification/lean/Proofs/Query/SearchResumeWrites.lean) stops at
the first empty set of outcomes. Earlier missing operands remain in
encounter order, including duplicates. The [distinct operand
index](engine/verification/lean/Proofs/Query/DistinctWrites.lean) uses both frame and
expression. Its first allocation, index growth and output writes follow
the caller’s history. The enclosing list and Boolean rules use direct
storage until the checked dispatch reaches them.

The [decision scans](engine/verification/lean/Proofs/Query/RustDecide.lean) count readable
operands backwards without allocating a suffix table. Both the abstract
step and the pending-element walk reuse that count for `find`. A position
can supply the result exactly when it lies in the readable prefix, its
condition can be true and its element can be forced. This removes a scan
of every preceding condition at each position. The bound concerns this
decision over already gathered conditions.

For `and`, `or`, `any` and `all`, the [junction scan](engine/verification/lean/Proofs/Query/JunctionScan.lean)
records each readable operand in order. It joins each possible Boolean
only once. Two [violation flags](engine/verification/lean/Proofs/Query/RustLists1Join.lean)
suffice for the abstract closure. The evaluator still preserves the
individual causes. The [operand copies](engine/verification/lean/Proofs/Query/JunctionWrites.lean)
and [Boolean writes](engine/verification/lean/Proofs/Query/JunctionPayment.lean) each preserve
the caller’s allocation history. The [complete junction call](engine/verification/lean/Proofs/Query/JunctionChecked.lean)
also covers the optional list read, an empty scan and publication of the
joined result. It agrees with direct execution or identifies the first
refused allocation under the declared layout bounds. The [Boolean dispatcher](engine/verification/lean/Proofs/Query/AndOrChecked.lean)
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

The [guarded fragment](engine/verification/lean/Proofs/Query/GuardedExact.lean) proves exact
relevance and necessity at empty input for one repeated root guard with
independent choices. The [strict cases](engine/verification/lean/Proofs/Query/GuardedRegressions.lean)
also cover partial requests. [Inspection](engine/verification/lean/Proofs/Query/InspectionExact.lean)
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
accepting world. Both distinguish an empty set of keys from an impossible
value. The six strict cases and the indirect reference case expect only
the guard. Both public entries carry the history of checked allocations under the
host contracts. Both algorithms now split on repeated concrete guards one at a time.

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
growing both visited ways and result places. The checked query and must
callers preserve refusal through the traversal.

A supplied row now uses one host for the request path, row instance,
possible outcomes and the final record join. A failed tree-size check
retains the request value that failed. The direct-host proofs for the
element rules cover projections, picks, first and last, find conditions,
and records read in a later round. The enclosing computation also passes
the host to the row-path check and the final family insertion.
[FamilyChecked](engine/verification/lean/Proofs/Query/FamilyChecked.lean)
proves that a refused path extension or family insertion stops there.
The demand stack threads the same host through suspended operands.
[PushLoop](engine/verification/lean/Proofs/Query/PushLoop.lean) checks the operand
batch and each push, including duplicate moves and growth of the link vector.
[CompareChecked](engine/verification/lean/Proofs/Query/CompareChecked.lean) covers
the reads and late operands scheduled by an accepting comparison.
[OpenChecked](engine/verification/lean/Proofs/Query/OpenChecked.lean) covers
copying each made record and scheduling its place for the next round.
[AdvanceChecked](engine/verification/lean/Proofs/Query/AdvanceChecked.lean)
connects comparison to publication of a finished record, conditional on
the checked computation and its space bound. [WorldStart](engine/verification/lean/Proofs/Query/WorldStart.lean)
and [FirstWay](engine/verification/lean/Proofs/Query/FirstWay.lean) cover
initialization and read expansion. [EnsureChecked](engine/verification/lean/Proofs/Query/EnsureChecked.lean)
connects interning, stack visits, late dependencies and accepting retries.
[ReturnChecked](engine/verification/lean/Proofs/Query/ReturnChecked.lean)
covers copying the returned record, including cache hits. The stored
record size is at most four times the world and heap count.
[NamedByChecked](engine/verification/lean/Proofs/Query/NamedByChecked.lean)
connects supplied path lookup, memo extension, shape checking and unit
walks in the computation of a place. A refused write stops at its actual
position in the history. The checked scan preserves the direct path IDs
and order, including repeated factors and empty unit lists.
[UnsettledChecked](engine/verification/lean/Proofs/Query/UnsettledChecked.lean)
covers path-cache growth and shape checks when deciding whether an input
can still change. [GivenRowsChecked](engine/verification/lean/Proofs/Query/GivenRowsChecked.lean)
covers the elements of supplied rows, including keyed rows.
[FallbackChecked](engine/verification/lean/Proofs/Query/FallbackChecked.lean)
covers fallback recall, suspension and both set merges. A refusal during
the family merge preserves the earlier element writes.
[GivenRulesChecked](engine/verification/lean/Proofs/Query/GivenRulesChecked.lean)
combines those checks with [supplied outcomes](engine/verification/lean/Proofs/Query/SupplyChecked.lean)
for both settled and unsettled inputs. The scan covers both possible
outcomes and checks the row allocation before constructing the instance.
[ForceChecked](engine/verification/lean/Proofs/Query/ForceChecked.lean)
covers ready and pending list elements. [LateElementsChecked](engine/verification/lean/Proofs/Query/LateElementsChecked.lean)
carries the host history through their previous-round reads and merges.
[ElementRulesChecked](engine/verification/lean/Proofs/Query/ElementRulesChecked.lean)
and [PickRulesChecked](engine/verification/lean/Proofs/Query/PickRulesChecked.lean)
cover element binders and picks. Widening collects missing elements before
forcing them. A refusal while copying the remaining requests retains the
earlier place and buffer allocations.
[BodyRulesChecked](engine/verification/lean/Proofs/Query/BodyRulesChecked.lean)
and [KeyRulesChecked](engine/verification/lean/Proofs/Query/KeyRulesChecked.lean)
cover pending operand and frame writes, product reads, map thunks,
possible instances, and each key-field read for `unique` and `index`.
[PassElementsChecked](engine/verification/lean/Proofs/Query/PassElementsChecked.lean)
and [MemberElementsChecked](engine/verification/lean/Proofs/Query/MemberElementsChecked.lean)
cover pass-through reads and projection of each possible instance.
[PickedElementsChecked](engine/verification/lean/Proofs/Query/PickedElementsChecked.lean)
and [EndVisitChecked](engine/verification/lean/Proofs/Query/EndVisitChecked.lean)
carry the allocation history through pending picks, `first` and `last`.
[FindVisitChecked](engine/verification/lean/Proofs/Query/FindVisitChecked.lean)
checks the condition, mask and thunk buffers and selected pending reads in `find`.
[LateTraversalChecked](engine/verification/lean/Proofs/Query/LateTraversalChecked.lean)
covers previous-round elements from binders, picks and projected members,
including partial traversals and refused row-path and frame allocations.
[AllElementsChecked](engine/verification/lean/Proofs/Query/AllElementsChecked.lean)
composes these checks for the entire `World::elements` call. A successful
sequence has exactly the direct result, heap, world and collected elements.
Every later refusal includes the earlier allocation history.
[FinishRulesChecked](engine/verification/lean/Proofs/Query/FinishRulesChecked.lean)
connects element, pick, body and key rules to that traversal, family
insertion and the final record.
[RecordAfterStep](engine/verification/lean/Proofs/Query/RecordAfterStep.lean)
starts at the abstract step result and threads the checked host through
representative copies, read insertion, supplied values and the remaining
rules. [ComputeBudgetChecked](engine/verification/lean/Proofs/Query/ComputeBudgetChecked.lean)
connects the supplied path walk and the rules to the translated
`World::try_compute`. It charges only the newly met paths and the additional
operands asked for within `computeLen` and its two variable allowances.
The accepting projection retains the exact direct heap, world and result.
[WorldAStepRun](engine/verification/lean/Proofs/Query/WorldAStepRun.lean)
and [RetryChecked](engine/verification/lean/Proofs/Query/RetryChecked.lean)
carry state agreement through the retry loop. Each retry that reaches
another dispatch has asked for at least one additional distinct place.
[SearchChecked](engine/verification/lean/Proofs/Query/SearchChecked.lean)
now proves exact agreement for the complete search, including memo initialization,
suspension, witness selection and backtracking.
[DispatchHost](engine/verification/lean/Proofs/Query/DispatchHost.lean)
carries this through plain expressions, supplied inputs and list element
reads. The same agreement holds for strict folds, Boolean junctions,
`lookup`, `unique`, `index`, `first` and `last`. Keyed operations carry the
direct state through field creation, candidate selection, witness collection
and the search. End selection includes partial list traversals. Projection
preserves the frames, ordered misses and merged member reads on the direct path.
[DispatchChecked](engine/verification/lean/Proofs/Query/DispatchChecked.lean)
proves agreement for the complete dispatcher, including all eight list body
operators. [RuleStepChecked](engine/verification/lean/Proofs/Query/RuleStepChecked.lean)
uses that agreement for the ordinary and late branches. A successful checked
computation therefore reproduces its direct call without a replay assumption.
[DispatchAllowance](engine/verification/lean/Proofs/Query/DispatchAllowance.lean)
bounds the operator buffers from the search allowance and record contents.
A keyed scan charges rows only when the list is fixed. Each row pays for
the instance alternatives available at its operand.
[RoundPass](engine/verification/lean/Proofs/Query/RoundPass.lean) covers a growing
list of late reads and every reached stack prefix, including previous records.
[VisitBudget](engine/verification/lean/Proofs/Query/VisitBudget.lean)
derives `VisitWork` for `World::try_ensure` from the storage laws and a numerical
allowance. Widening uses its unspent single pass. Accepting pays for the
passes permitted by table growth. For global unit reads,
[child copies](engine/verification/lean/Proofs/Query/GlobalCopiesChecked.lean),
[edge registration](engine/verification/lean/Proofs/Query/GlobalIndexChecked.lean),
[initial marks](engine/verification/lean/Proofs/Query/GlobalOwnChecked.lean),
[marked edge reads](engine/verification/lean/Proofs/Query/GlobalEdgesChecked.lean)
and [cache writes](engine/verification/lean/Proofs/Query/GlobalCacheChecked.lean)
preserve allocation history and direct results under their individual storage
bounds. A child already in the index still contributes the reads of each
incoming edge. The [checked instance walk](engine/verification/lean/Proofs/Query/GlobalStartChecked.lean)
now carries one allocation history through unit sizes, applications, row
declarations, dependency retries, local read sets and all incoming edges.
Each retry finishes another place and uses the remaining widening allowance.
[Site discovery](engine/verification/lean/Proofs/Query/GlobalSiteChecked.lean)
shares the planner's checked construction of the edge table. The
[unit read proof](engine/verification/lean/Proofs/Query/GlobalPlacesChecked.lean)
follows one host through site flags, root construction, the instance walk,
parent marking and the two read collection loops. Its hypotheses include
the layout and visit bounds and an already selected slice of units.
[Candidate selection](engine/verification/lean/Proofs/Query/UnitSelection.lean)
carries site discovery into the declaration, table and row scans. Each unit
keeps its first index. A refusal after registration stops before appending
the unit. [Vector construction](engine/verification/lean/Proofs/Query/UnitVectorsChecked.lean)
carries that same allocation history through sparse dimensions, distinct
columns, dense rows and the target. It uses the native inference layout,
declared table row allowance and measure bounds.
[Global reads](engine/verification/lean/Proofs/Query/GlobalCallChecked.lean)
connect integer span testing, the cache and the instance walk under one host.
Derive the buffer layouts and numerical
allowances at both public entries and carry the checked host through the
outer machines and graph producers.

[Composite keys](engine/verification/lean/Proofs/ListRestorationKeys.lean)
and [recursive totals](engine/verification/lean/Proofs/ListRestorationTotals.lean) now have Rust implementations. The combined correspondence
proof is in progress. Recursive rows capture owner members as lazy
arguments. Each sibling keeps its own input path. Concrete and wildcard
rows need separate proofs because the latter can denote different rows.

The [path test](engine/verification/lean/Proofs/Query/PathRounds.lean) intersects each
source pattern with the candidate path directly. It avoids enumerating
combinations of wildcard positions. Different places can witness
different rows. [PathDemand](engine/verification/lean/Proofs/Query/PathDemand.lean)
covers relevant inputs, shrinks under extension and preserves agreement
on values. Lean proves exactness for the scalar trees and both strict
veto cases. The [graph proof](engine/verification/lean/Proofs/Query/SelectedGraph.lean)
requires correct per-place summaries and selection by the test.
[Conditional decisions](engine/verification/lean/Proofs/Query/ConditionDecision.lean)
derive both tests from the pending paths and mandatory answers for each
place in a total answer. The empty key identifies the universal mandatory
result. [Forwarding flags](engine/verification/lean/Proofs/Query/ConditionFlags.lean)
follow names and actual bindings once in memo order. The flags stay valid
when the request changes. Each guard decision uses a reverse index.
[The queue](engine/verification/lean/Proofs/Query/PatternBudget.lean) issues a place
at most once and counts duplicate arguments separately. Its waiting and
processed entries together fit the number of places. Each exclusion pass
sends at most one notification per indexed edge.
[The checked mandatory loop](engine/verification/lean/Proofs/Query/ConditionMandatory.lean)
proves the Rust decision for one key across a list of guards. It requires
correct starting bits and guard indices, the total memo and the stated
host and layout hypotheses. Success preserves the heap and continues
the paid allocation history. Refusal identifies a denied allocation.
[Candidate coverage](engine/verification/lean/Proofs/Query/ConditionCandidates.lean)
proves that testing the empty path and the keys of finite answers suffices.
[Column construction](engine/verification/lean/Proofs/Query/ConditionColumn.lean)
derives the starting bits from indexed accepting sets.
[The accepting solution](engine/verification/lean/Proofs/Query/ConditionSolved.lean)
supplies a region closed under mandatory reads. [Collection](engine/verification/lean/Proofs/Query/ConditionCollect.lean)
returns All or an ordered selection of distinct keys, preserving earlier
allocation decisions. [The schedule bound](engine/verification/lean/Proofs/Bounds/ConditionStorage.lean)
allows at most `2 × (C + 1) × (G + 1)` passes for C candidate keys and
G guard identities. Each pass visits at most the registered reverse edges.
Both public Rust mandatory calls use the finished rows and split on
repeated conditions. `must_call` proves the direct result represents
`RequiredKey` and preserves the earlier 64-bit completion bound.
`MustHost.public_must` and `must_after_total` also cover the checked call.
The host supplies fresh bitmaps and vectors of reverse row headers.
The proof derives their capacity from the existing memo and solver bounds.
It preserves the exact key order on success and the prefix of host requests
through the first denied allocation on refusal. The checked continuation starts from the actual total memo.
Both Rust query entries retain the widening solution from Pending. They
exclude a label only when the solution rules out its contribution, with
separate cache entries for root inputs and row inputs. The filter keeps
the order of the surviving graph paths. Focused correspondence checks
cover the guard passes, cache and in-place compaction. Integrated checks
of the public callers and their space guarantees are pending.

Share growing must sets or traverse strict chains, preserving All and key order.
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
`["b"]`. Core replay returns just `b` in all seven cases. Treat unavoidable final violations separately
from repeated conditions. Check whether present sources can coexist with final causes under extensions,
reconcile the result with `Covering` and the other proofs, and report any semantic conflict. Preserve
the assertions and include both cases in verification.

**Why coverage changes.** The focused Lean proof `strict_coverage` composes `strict_final`
and `source_coverage`. If an extension evaluates a strict operator with both a present source and
a final source, the answer retains both and the explanation dependencies must include the present key.
With `b = true` the first five direct cases report both missing `x` and stated `stop`.
With `b = false` the indirect case reports both missing `y` and stated `stop`. The sixth case, `(x + y) * stop`, infers the veto type from its numeric sum.
The selected branch reports missing `x`, missing `y` and stated `stop` in order.
The public `needed().paths()` enumerates paths directly from the graph returned by query.
All seven checks return only `b` with no inputs. Both original assertions are unchanged.
Verify the six variants and the indirect case in Core and through the public engine.

Lean checked the independent semantic definitions, the unrestricted bounds,
`SemanticNeeded.shrinks`, the successful completion witness, `irrelevant_of_failed_paths`
and `SemanticMust.needed`. The focused build passed 5,392 jobs and 15 axiom checks.
`SemanticNeeded.choose` proves that a relevant key of a single conditional comes
from the guard or a viable alternative. `NoCompletion` propagates through stated
violations, strict operands, references, failed guards and branches selected by
a stable Boolean read. Kernel replay and seven focused axiom checks passed.
The query now selects starting places using widening viability. The proof of the switch is in progress.
Extend selection to repeated conditions and prove the stronger fragment results for
the resulting traversal.

Additional acceptance cases include partial inputs, repeated conditions, references, isolated
rows, and viable alternatives. With no inputs, `x unless b then y` needs b, x and y, with
only b mandatory. For `1 unless b then x + stop` with a final stop, only b is needed.
For `x - x`, x is required even though every successful evaluation gives zero.

#### Compiler and explanation integration

All four comparison spellings now lower to the verified operation. The
[comparison tests](engine/tests/veto_status_comparison.rs) include imported
veto providers in either position and the original inspection cases.
Recovery propagates type evidence across connected veto-only providers
in either declaration order. It preserves the source of each violation
and introduces no additional runtime read.

The 0.12 migration sweep uses 1,762 sources from 0.11.5 (`cca55a76`).
At `7d1b1678`, 1,760 compiled. The two rejections convert currency to mass.
All 2,457 named empty-request results matched runtime-only replay, including
ordered violations. List lengths and instance kinds do not establish equality
of every nested field. All 17 veto inspection fixtures now compile. Both
execution paths report only `b` for all seven strict and indirect veto cases.

Compared with 0.11.5, 18 results changed between value and violation.
Eight now have values through exact amounts, a wider numeric range or lazy
evaluation. One now requires the booking date and nine veto inspections
preserve missing inputs. Of 150 changed result strings, five reflect scalar
corrections to zero-day intervals, frequency arithmetic and effective instants.
The rest concern presentation, units and precision. Of 55 changed input sets,
40 historical sets still match the immediate missing sources. These include
four empty-table lookups where supplying the search key cannot yield a row.
The other changes concern canonical paths, dynamic units and alternatives.

The earlier 1,763-source review recorded 200 first diagnostics across local
clocks (128), veto inspection (17), row serialization (12), global syntax
(11), recursive arguments (6), multiple ranges (3) and other cases (23).
It retained no source identities for successful calls. The extra source
cannot be identified from these counts. The reproducible 1,762-source run
had 48 rejections, reduced to 29 by source migration. Restoring ten list
fixtures and the 17 inspection cases leaves the two dimensional errors.

Release checks on `7d1b1678` with the Mint 1.12.2 lock and corrected Core
consumer passed. Fresh extraction, Lean, the audit of 88,151 declarations
and kernel replay passed. The full gate passed 6,178 workspace tests, the
allocation check, 80 Elixir tests, coverage and five fuzz targets. The
instrumented catalog test initially exceeded 15 seconds under concurrent
builds. It passed with three coverage workers and took 7.68 seconds in the
regular suite. Both packaged crates built independently. All three engine
layers gave the same tax result. The [benchmarks](cli/documentation/reference/benchmarks/engine.md)
record timings and allocation counts for this revision.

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

Single-root evaluation and nested reads now use the requested dependencies.
Full iteration batches the remaining roots. Explanation IDs follow dependency
order so sibling requests cannot change an earlier explanation. Independent
siblings can receive different numeric IDs from those in a full memo trace.

Release measurements on the same host used ten samples after checking both
inputs. Times are median ± median absolute deviation in microseconds.
Load averages ranged from 3.29 to 5.32 on 0.11.5, 1.62 to 2.69 before
the change and 11.94 to 11.15 on the final run.

| Case | 0.11.5 | Before | Selective |
| --- | ---: | ---: | ---: |
| One of 100 rules | 5.25 ± 0.08 | 61.33 ± 0.54 | 3.77 ± 0.04 |
| One of 1,000 rules | 19.99 ± 0.08 | 579.55 ± 3.99 | 4.32 ± 0.03 |
| One of 5,000 rules | 74.99 ± 0.28 | 3641.82 ± 181.13 | 6.40 ± 0.03 |
| All 5,000 rules | 9116.88 ± 109.85 | 5949.86 ± 101.29 | 5440.21 ± 55.94 |
| Sum of 5,000 rows | 7217.15 ± 258.21 | 10199.82 ± 223.09 | 8721.79 ± 76.48 |

The sum still reads every contributing row and remains slower than 0.11.5.
The shipping fixture now takes 37 allocations over each of 200 runs.

### 4. Catalog reuse (P6)

Review concurrent catalog changes first. Reuse construction, resolution and validated preparation
only when inputs and dependency selections agree. Check scaling, version selection, diagnostics
and invalidation on edits.

A successful full validation now marks the immutable snapshot. Every edit
starts with the marker clear. Validation failures retain their diagnostics
and never mark success. The merged compiler passed 193 focused checks.
With 2,000 keyed rows and 40 consumers, the median repeated validation
fell from 7.05 microseconds to 12 nanoseconds over five paired release
samples. Cold validation still took 9.68 seconds on the loaded host.
Distinct roots still require separate admissions. The profile preceded the
recursive template filter, which the tariff fixture does not exercise.

### 5. Final size proofs and verification (P7)

Tighten missing-key lookup first. Charge candidates where encountered, avoiding every row at
every place. Prove useful work and storage bounds in Lean by program and request size for final
eval, query and must, including refinement and graphs. Separate frontend measurements from
Core guarantees. Run full Lean builds, axiom checks, kernel replay, Rust nextest including both
regressions and runtime-only replay, WebAssembly, Clippy, formatting and scaling. Report all failures.

#### Integration checks on 24 December 2026

The [verified Core](engine/verification/VERIFIED.md) passed fresh extraction,
11,901 Lake jobs and full kernel replay. All 3,196 named reports and
the independent audit of 83,250 declarations used only the permitted
axioms. The working tree based on `40a5f353` passed 5,090 tests across the
engine, extraction crate and build tools. A focused rerun after fixing
declaration order passed 273 tests, including the recovery chain with
two veto-only providers. The isolated Core and runtime configurations
passed 444 and 508 tests respectively. The native compiler supplied the
artifact for the WebAssembly runtime check. The allocation-count test,
formatting, recursion check, native and WebAssembly Clippy, Elixir, Node,
TypeScript fixtures, Zed, both Cargo package lists and cargo-deny passed.

The full `cargo precommit` gate passed. All 5,603 workspace tests ran
and passed, including documentation formatting and execution. The
[shared input adapter](cli/src/evaluation.rs) passes the enclosing
replacement lists to input resolution. CLI, HTTP and MCP tests confirm
that replacing a list can supply a name sealed on the original row.

The VS Code packaging gate checks images and SVG markup using the
[HTML parser](cli/packages/vscode/vendor/vsce/out/package.js) directly.
The clean npm install and audit reported zero vulnerabilities. The three
packaging tests, VSIX build and publishing-tool smoke checks passed.

#### Integrated release measurements

The [scaling benchmark](engine/benches/scaling/language.rs) ran with
Criterion in quick mode on 24 December while Lean was building. The
numbers are point estimates. Preparation loads source into a new engine
and creates the plan. Selected evaluation reuses it and reads `total`.

| Items | Prepare independent | Read independent | Read chain | Sum rows | Replace with one row |
|---:|---:|---:|---:|---:|---:|
| 100 | 1.64 ms | 5.27 µs | 86.5 µs | 166 µs | 11.0 µs |
| 1,000 | 10.6 ms | 5.17 µs | 746 µs | 3.02 ms | 9.63 µs |
| 5,000 | 63.8 ms | 9.11 µs | 4.72 ms | 14.1 ms | 10.8 µs |

Alternating temporal selections took 20.2 µs. Both 5,000-rule load
thresholds and both 10,000-level recursive component tests passed. These
measurements describe frontend and runtime execution. Lean bounds Core
work and storage independently of wall time.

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

The direct `answering` theorem uses `rustMachine`, which grants allocations.
The [checked path](engine/verification/lean/Proofs/Bounds/CheckedAnswer.lean)
starts at a represented input heap, threads the caller's history through
intake and root evaluation and resumes on the resulting stack host.
[Dependency continuations](engine/verification/lean/Proofs/Bounds/CheckedSpace.lean)
cover preparation of the total memo, query, must and explanation. Under
the byte and storage contracts, a refusal is tied to a denied allocation.
[Granted continuations](engine/verification/lean/Proofs/Bounds/CheckedGrants.lean)
return all three specified results if the host grants allocations extending
the caller's prefix. The checked path still assumes the ABI and host laws.
These claims do not include process-wide memory exhaustion outside Core.

Before planning, the runtime calls the extracted structural validator. Its
two size vectors, sparse unit and annotation indexes, expression slots and
dimension operations use the caller's storage. Repeated declaration uses
count separately. The runtime maps a refusal to `LoadError::Room`. Decoding
the artifact and mapping the result remain outside extraction.

### Size

[The retry bound](engine/verification/lean/Proofs/Bounds/Retry.lean)
counts the instances asked for at each place in both the accepting solver
and the widening traversal. Checked visits use the same per-place charge.
[The comparison](engine/verification/lean/Proofs/Query/StableWideQueryCost.lean)
retains the previous allowance and quantifies the saving for a lookup
with fewer candidates in each world. The focused checks include both
public query paths. Verify the integrated build and kernel replay.

[Dispatch space](engine/verification/lean/Proofs/Bounds/DispatchBytes.lean)
derives the operator limits for all reachable places from a single
round capacity and byte bound. The focused checks cover both worlds.

Prove explicit bounds on work and storage for `eval`, `query` and
`must` in terms of program and request size, including refinement and graph
construction. Check the useful range of the resulting completion guarantees.

## Progress

### Admission and execution integration

* Keep the planner input independent of synthetic unit reads. Preparation
  supplies those reads to execution. Count shared annotation children at each
  use in a declared tree. Only the encoder requires disjoint trees.
* Tie structural admission to the extracted validator and the item count that
  precedes a planner verdict. The number, expression identity and annotation
  target proofs check independently. The annotation proof counts each use
  of a shared subtree and checks all three target tables. The [admission bridge](engine/verification/lean/Proofs/Admission/Bridge.lean)
  now derives the representation from the extracted checks and a planner
  verdict under the host laws. The full verification gate passed, including
  the admission bridge, declaration audit and fresh kernel replay.
* Check the deferred Engine sequence separately from the eager Core call.
  The trusted adapters are listed in [VERIFIED.md](engine/verification/VERIFIED.md).
* The [checked mandatory entry](engine/verification/lean/Proofs/Query/MustEntryHost.lean)
  carries the history from world creation through the returned keys.
  Under the host, layout and work hypotheses it returns the specified keys
  or identifies the refused allocation. The runtime shares one host with
  total evaluation. The complete extraction, Lean build and kernel replay
  cover this entry, lookup after heap extension and direct reads of settled
  solver positions in both worlds.
* [Pending selection](engine/verification/lean/Proofs/Query/PendingComplete.lean)
  has a checked closure proof. Connect both closures, graph generation and
  the inherited allocation history to the public query call.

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
tests passed. Both query regressions passed in phase 3.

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
passed 4,252 of 4,254 tests with none skipped. The two veto cases that failed at the planner checkpoint pass in phase 3.

Execution and explanation still require work. Every required growth must preserve
the caller's history, and refusal must stop before any use of the new slot.
Keep the existing index proofs and the all-granted result. The separate size proof starts
with the missing-key lookup bound.
