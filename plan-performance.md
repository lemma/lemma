# Performance plan for the core

## Historical plan and implementation review

The plan below records the design of 2026-12-04. Its timings describe the earlier implementation. Use [the proof index](engine/verification/VERIFIED.md) for guarantees at the verified checkpoint `445a940f`.

| Step | Evidence in the checkout |
|---|---|
| 1. Arithmetic | [Rational](engine/src/core/math/rationals.rs) uses small and large forms. Small operands can still produce a large result. |
| 2. Heap | [Heap](engine/src/core/eval/heap.rs) interns cells through an index and keeps variable-length data in shared storage. |
| 3. Resumption | [The machine](engine/src/core/eval/machine.rs) saves the cursor when it pushes a missing dependency. |
| 4. Memo | [Memo](engine/src/core/eval/outcome.rs) indexes place and outcome pairs. [Explanation](engine/src/core/eval/mod.rs) reconstructs reads on demand. |
| 5. Reuse | [Prepared](engine/src/core/eval/context.rs) holds program tables across requests. [Request](engine/src/core/eval/request.rs) indexes keys. |
| 6. Conflicts | [Key checks](engine/src/core/eval/keyed.rs) report conflicting keys in row order. [Requirement](engine/verification/lean/Specification/Ir/Values.lean) holds one key per conflict source. |
| 7. Other hot paths | [Lists](engine/src/core/eval/lists.rs) use stable merge sort. Table lookup, [source deduplication](engine/src/core/eval/outcomes.rs) and [expression interning](engine/src/core/ir/program.rs) use indexes. |

The plan is retired as an implementation sequence. Keep the following as measurement targets when evaluating changes. Check million-row workloads against current admission limits, measure allocations on the small-number path and check temporary buffers on long scans. The proof of semantic correctness alone establishes none of these performance targets. In particular, [operand conversion](engine/src/core/eval/cells.rs) still materializes owned values and [heap reads](engine/src/core/eval/heap.rs) copy large rational limbs. The original zero-copy and single-scratch-buffer goals should not be assumed.

## Original proposal

## Requirements

- Lists of about a million rows evaluate (decision of 2026-11-24). Today a rule over a list of n rows costs about O(n³), so this is impossible now.
- Explanations are opt-in (decision of 2026-11-24). Today every evaluation pays for them.
- No guarantee becomes weaker. The level 2 specification (`Specification/Ir`) and its theorems are not changed, but for the sources of `index` (step 6, decided by the user).
- Memory is not a problem: the plan is about time.
- All of `engine/src/core` still translates with Charon and Aeneas, with nothing opaque. So:
  - no `std::collections::HashMap` (Aeneas does not translate it): indexes are our own tables on `Vec` buckets with a fixed hash;
  - no custom allocator: Aeneas models the global allocator only (`Aeneas/Std/Alloc/Alloc.lean:1`, `Vec α` has no allocator parameter), so the arena is one built on indexes inside plain `Vec`s;
  - no recursion, no depth limits.
- Evaluation stays deterministic: the fixed hash and every iteration order are independent of addresses and of anything random.
- Every change to a definition in `Specification/Link` is shown to the user before it is made (rule 4).
- No measuring against the old engine or its benchmarks.
- The gate runs once at the end, with one commit, not per step.

## What costs what today

Growth in the data (n rows, E request entries):

| Cost | Where | Growth |
|---|---|---|
| Interning searches every cell | `eval/heap.rs` `Heap::find`, `Heap::intern` | O(cells) per cell made |
| Equal numbers compared by cross multiplication during that search | `heap.rs` `same_number` → `math/rationals.rs` `compare` | big-integer products per cell searched |
| Memo lookup searches every entry | `eval/outcome.rs` `Memo::index_of`, used by `reads::get` and `machine::run_place` | O(entries) per read |
| The request is searched entry by entry | `eval/request.rs` `Request::lookup`, called by `given.rs` `step_given` for every `given` of every row, by `classify`, and by `intake.rs` `rows_made` | O(E) per `given`: O(n·E) for a table |
| Intake compares every entry with all earlier ones | `eval/intake.rs` `intake` (`shadowed`) | O(E²) |
| List rules restart from element 0 after each `Need` | `eval/steps_lists.rs` `element_reads`, `junction_elements`, `step_find`, `step_keyed`; `given.rs` `reads_top` (list items); `machine.rs` `run_place` | O(n²) element visits per rule |
| `unique` and `index` compare every pair of rows | `eval/keyed.rs` `conflict_pairs` | O(n²) always |
| A frame per element copies all binders | `eval/cells.rs` `frame_extend` | O(depth) per element |
| Every cell with variable length owns a `Vec` | `heap.rs` `Cell::List`, `Keyed`, `Text`, `Frame`, `Instance`, `Subject`, `Req` (id lists, and a whole `Ty` in `Req::Shape`), the dimension of `Cell::Amount`; `math/naturals.rs` `Natural.limbs` | one allocation or more per cell |
| Copies of what is read | `reads.rs` `gather` (`copy_outcome`), `cells.rs` `as_list`, `operand_of` (a primitive copies the number, dimension or text of every operand; a sort does so for every comparison), `keyed.rs` `lookup_out` (all rows), `given.rs` `instance_at` (the whole list of rows to take one), `copies.rs` | allocation per read |
| A fold stores every partial result | `eval/lists.rs` `fold_out` (`sum`, `product`): each step interns its accumulator | one cell per element that nothing reads |
| Reads stored for every entry | `machine.rs` `run_place` pushes `Entry { reads }` | memory per entry |
| Sort by insertion | `eval/lists.rs` `sort_thunks` | O(n²) |
| Lookup scans the rows | `eval/keyed.rs` `lookup_out` | O(rows) per lookup |
| Sweep bookkeeping by linear search | `machine.rs` `run` (`processed`), `add_place`, `add_id`, `absorb`; `scan_value` run twice in `with_value_places` | O(n²) |
| Source lists without duplicates by linear search | `eval/outcomes.rs` `dedup`, `all_sources` | O(s²) |
| Every number on the heap, small or not | `math/naturals.rs`, `math/rationals.rs` `ratio` (`gcd` and long division on every result) | allocation and division per result |

Growth in the program, paid per step or per request:

| Cost | Where | Growth |
|---|---|---|
| The `sizeOf` expression of a unit is searched in the whole table of expressions | `eval/context.rs` `size_of_expr` → `ir/program.rs` `Exprs::find`, called by `units.rs` `size_place` for every `unit(…)` step and every supplied amount | O(expressions) per amount: O(n·expressions) for a column of amounts |
| An application is searched through the expressions of a definition, with a fresh `seen` vector as long as the table of expressions | `context.rs` `application_in`, `application`; called by `site`, `sealed`, `instance_at`, and so by intake for every entry and by every supplied amount | O(members·expressions) per call |
| Members, ranks and unit rows are searched by label | `context.rs` `member_index`, `member_rank`, `unit_rank`, `size_row` | O(members) or O(annotations) per step |
| A context is built for every request | `context.rs` `Ctx::new` takes the program by value and interns a `sizeOf` for every unit by linear search | O(units·expressions) per request, and a copy of the program |

The level 1 proofs that name these functions directly:

| Function | Proof files |
|---|---|
| `Heap::find` | `Proofs/Heap/Intern.lean`, `Proofs/Steps/GivenIntern.lean` |
| `Heap::intern` | `Proofs/Heap/Intern.lean`, `Proofs/Machine/Intern.lean`, `Proofs/Encode/IntakePaths3.lean`, and in `Proofs/Steps`: `ListsAAppend`, `KeyedCell`, `ListsFound`, `KeyedOut`, `ListsFrame`, `PureIntern`, `ListsIntern`, `StepKeyedOut`, `StepStrict`, `KeyedRaise`, `GivenIntern`, `StepRaise`, `GivenReadsPure` |
| `Memo::index_of` | `Proofs/Steps/ListsMemo.lean`, `PureReads.lean`, `GivenMemo.lean`; `Proofs/Machine/Reps.lean`, `RunBody.lean` |
| `element_reads` | `Proofs/Steps/ListsBReads.lean`, `ListsBRun2.lean` |

## What stays unchanged

- `Specification/Ir` and every level 2 proof, apart from step 6: determinism, provenance, type soundness, the bound, units, stability, `listKeys`, `finalIsFinal`, `explains`. The laws (`Answers.lean:61`) ask only that every place has at most one entry and that a rule reads places with earlier entries; they fix no evaluation order.
- What `StepAt` (`Link/Steps.lean:118`) says of `step` as a rule: sound, complete, and the place it needs is the first one it reads that has no entry. Its clauses on the growth of the heap do change (step 2).
- Hash-consing of every kind of cell, values included (`WfHeap`: one id per Lean value). It is made cheap, not removed.
- What an answer holds. `EvalLaw` asks that every entry is a root place or is read by a later entry (`ReadLater`), so no step may evaluate a place that no rule reads.

## Steps

The order matters: each representation is rewritten once. Step 1 comes first because step 2 fixes the cell of a number; steps 2 and 4 each rewrite one representation in one go.

The measure of every choice below is the best design, not the least work.

### 1. The i128 fast path

Rust:
- `Rational` holds two `i128`s when numerator and denominator fit, and digit vectors otherwise. A binary gcd on `u128` for the small form. Every result in lowest terms, as now.
- It needs only `engine/src/core/math` and `Proofs/Math`, and nothing of the later steps. The cell of a number follows in step 2.

Link (to the user first): the representation of numbers (`Rational.Valid`, `same_number`).

Proofs: `Proofs/Math` (`Faithful δRust`) for both forms and the change between them; the proofs that go through the rationals.

Done when: arithmetic on numbers that fit `i128` allocates nothing.

### 2. The heap: layout and interning

Rust:
- Every `Cell` is fixed-size and holds ids only.
- Variable-length parts (the thunks of a list, rows and keys, text, number digits, the id lists of a `Req`, the arguments of an instance, the enclosing elements of a subject, the dimension of an amount, the type of `Req::Shape`) live in one shared `Vec` on the heap, or are an id of a table of the program; a cell holds (start, length) or that id.
- A frame is a cons cell, `Frame(parent, bind)` plus the instance and owner, as the Lean list of binders (nearest first) is. `frame_extend` is O(1) and allocates nothing.
- An interning index: our own hash table on `Vec` buckets, with a fixed hash over the fields of a cell and its range in the shared `Vec`. `find` looks in one bucket.
- The cell of a number, written once: a small number (step 1) is held in the cell, the digits of a large one are in the shared `Vec`. A primitive reads a small number from its cell and allocates nothing.
- A rule writes its reads into the scratch buffer of the machine, so a rule allocates nothing for them whether they are kept or not (step 4).

Link (to the user first):
- The `Rep` relations of `Link/Heap.lean` for the new cell layout (`FrameRep` as a cons, the relations of lists, rows, texts, instances, subjects, sources).
- `WfHeap` gains one condition: the index agrees with `cells`. Its uniqueness conditions stay. The docstring of `CellValid` (`Heap.lean:286`) changes, since interning no longer compares every number.
- Room and size: `HeapRoom` (`Link/Steps.lean:55`) and `CellsSmall` (`Link/Functions.lean:76`) speak of `heap.cells` and of the vectors inside `List`, `Keyed` and `Frame` cells. They are restated for the shared `Vec` (its length stays below `usize`) and for frames as a cons. The clauses of `StepAt` that bound the cells a rule adds (`Steps.lean:142`, `146`) gain the bound on what it adds to the shared `Vec`.

Proofs:
- `Proofs/Heap` and `Proofs/Encode` for the layout.
- The new `find` and `intern` prove the same `heap_intern_spec` (`Proofs/Heap/Intern.lean:87`). The proof files above that unfold `find` or `intern` instead of using that lemma are moved onto the lemma first.
- The proofs in `Proofs/Steps` that read cells, for the layout.
- `Proofs/Machine`: the heap accounting (`Cost`, `PlaceCost`, `PairsBound`) for the shared `Vec`.

Done when: interning costs O(size of the cell) and no cell owns an allocation.

### 3. List rules resume

A rule cannot be helped by evaluating its element places ahead: `find`, `any` and `all` stop at the first element that decides, and an entry that no rule reads breaks `EvalLaw`. `unique` and `index` read the key places of an instance only once the element has a value. So the rule itself resumes.

Rust:
- A rule that reads the elements of a list takes a cursor: the number of elements it has read without stopping. `Need` returns the place and the cursor. The machine keeps the cursor on its stack with the place, and passes it back when it steps the place again.
- With the cursor k the rule starts at element k. When no element is missing it makes one pass over all elements to build its reads and its outcome.
- This holds for `filter`, `sort`, `sum`, `product`, `find`, `any`, `all`, `unique`, `index`, and for the items of a supplied list in `given.rs` `reads_top`.

Link (to the user first):
- A statement for the rule with a cursor: when the memo has an entry for every element below the cursor and none of them stopped the rule, it gives what `step` gives. `StepAt` for `step` (cursor 0) stays.

Proofs:
- The statement above for each family with a cursor (`Proofs/Steps` lists, keyed, given).
- `Proofs/Machine`: the run loop keeps the cursor valid (the memo only grows, and `determinism` fixes the outcomes below the cursor); termination and the cost accounting (`Cost`, `PlaceCost`, `Run*`).

Done when: a list rule over n elements visits each element a constant number of times.

### 4. The memo: index, optional explanations, no copies

Rust:
- An index on (frame, expression) for `Memo::index_of`, of the same kind as the heap's.
- `eval` and `sweep` store the place and the outcome only. `step` still returns `Done(reads, o)`; the machine drops `reads`.
- An explanation on request is a walk with a stack from the place: `step` on the finished memo gives the reads of each place (it never returns `Need` there, since every place read has an earlier entry), and the places not yet visited are pushed. Its cost is the size of the explanation.
- `total` keeps storing reads, or recomputes them in `with_rule_places` the same way.
- An outcome is fixed-size: a value id, or the range of its sources in the shared `Vec` of the heap. A rule that passes a violation on passes the range; `gather` and `get` copy nothing.

Link (to the user first):
- `MemoRep`: a memo without reads stands for the entries whose reads are those `step` gives on that memo, plus the condition that the index agrees with the entries. The relation of outcomes for sources as a range.

Proofs:
- The step from stored to recomputed reads, from `explains` (`Proofs/Explains.lean`) and the completeness of `StepAt` for every larger memo.
- `Proofs/Machine` where it uses `MemoRep` (`Reps`, `RunBody`, `Run*`, `Explain`); the five files that name `index_of`.
- The explanation walk refines `ExplainLaw`.

Done when: a read costs O(1), an evaluation without explanation stores no reads, and an explanation costs its own size.

### 5. The request and the context

Rust:
- The request has an index from a key (the id of its path) to its first value. `Request::lookup` is O(1); `Request::supply` keeps the index.
- `intake` finds an earlier entry of the same key through that index.
- What depends on the program alone is computed once, when the plan is made, and shared by every request: the `sizeOf` expression of each unit, the application with a name in each definition (owner and expression), the member with a label in each definition, the ranks of members and units, the row of a unit in a table. `Ctx::new` borrows it and no longer interns anything.

Link (to the user first):
- `RequestRep` (the index agrees with the entries; the first entry of a key is its value, as now).
- `CtxRep`, `WfCtx` and `NewRefines` for the tables.

Proofs:
- `Proofs/Encode` (`NewRefines`, `IntakeRefines`, the encoding of requests).
- Each accessor of `context.rs` proves the specification it has now, from the table.

Done when: a `given` costs O(1) in the size of the request, intake costs O(E), and no step searches the program.

### 6. One source for each conflicting key of `index`

Decided by the user on 2026-12-04. It changes level 2; its statements go to the user as they are written.

Today `index` raises one source for every pair of rows whose keys conflict (`Req.keysDistinct` of two keys, `conflictPairs`). A table whose keys all conflict costs n² by that meaning, and `plan` has `indexLimit` for it: a program whose `index` expressions can find more than 2^40 pairs is rejected (`plan/bound.rs` `INDEX_LIMIT`, `Static.lean:323`; one `index` over 2^20 rows is exactly 2^40, two of them are `TooManyIndexPairs`).

Specification:
- `Req.keysDistinct` holds one key. `index` raises one source for every key that conflicts with the key of another row, holding that key, in the order of the rows. At most n sources; which keys conflict with which follows from the keys the sources hold.
- `indexLimit`, `Program.indexPairs` and the `TooLarge` clause go (`Static.lean`), with the report `TooManyIndexPairs`.
- `pairsMade` goes from `StepAt` (`Link/Steps.lean:77`, `143`).

Rust: `heap.rs` `Req::KeysDistinct`, `keyed.rs` `keyed_rows`, `plan/bound.rs` and `plan/size_reasons.rs` (the limit and its report).

Proofs: `listKeys`, `provenance`, `sourcesTidy`, the bound and the reports are proven for the new sources; the pairs accounting of the machine (`PairsBound`, `PairsLocal`, `PairsNodes`) goes.

Done when: a program with any number of `index` expressions over lists within `longest` plans, and `index` costs O(n log n) whatever its keys.

### 7. The remaining O(n²) spots and the temporaries

Rust:
- `sort_thunks`: a stable merge sort without recursion (bottom-up), the same order as Lean `sortThunks`.
- `unique` and `index`: the keys that conflict with the key of another row, found by sorting the keys, in O(n log n) in every case; one source for each (step 6), in the order of the rows.
- `lookup_out`: the rows read in place, through an index on the keys built when the table value is made. A key has at most one range part (decision of 2026-11-24); the index is exact on the other parts and ordered on the range part.
- `fold_out`: the accumulator stays a number; only the result is interned.
- A primitive and a comparison read their operands in place, without a copy of the number, dimension or text.
- The sweep: `processed`, `add_place`, `add_id` and `absorb` through an index; `scan_value` once per place.
- `dedup` and `all_sources`: membership through an index, the order of first read kept.
- The temporaries of `Parts`, `Scan`, `as_list`, `instance_at` and `reads` go into one scratch buffer owned by the machine and passed as `&mut`, or are read in place.

Link: none expected. Fewer cells than the bounds of `StepAt` allow is within them.

Proofs: the refinement of each changed function against the same Lean definitions (`sortThunks`, the conflicting keys of step 6, `lookupOut`, `foldOut`, `Sources.dedup`).

Done when: no evaluation path is quadratic in the number of rows.

## Dry run

Read against the code on 2026-12-04, with this program: a root with `rows`, a supplied list of n rows of a definition with two supplied members `amount` and `qty` and a member `line = amount * qty`; and `total = sum(rows, r → r.line)`. The request has E = 2n + 1 entries.

What the evaluation does, and the step of the plan that makes it constant:

| Phase | Work today | After the plan |
|---|---|---|
| Intake of E entries | `shadowed`: E²/2 comparisons; `rows_made`: a search of the request per entry; `site` per entry | O(E) (step 5) |
| `rows` | one search of the request; 4 cells interned per row, each a search of the heap | 4 table operations per row (steps 2, 5) |
| `total` reads its n elements | restarts from element 0 after every element: n²/2 visits, each an intern and a memo search | one visit per element (steps 2, 3, 4) |
| Per row: `r.line`, `amount * qty`, two `given` | 7 entries, each several memo searches; 2 searches of the request of E entries; about 10 cells interned by search | 7 entries, about 20 table operations (steps 2, 4, 5) |
| The fold of `total` | n additions, each interning its partial sum by search | n additions, one interned (step 7) |

The first version of this plan missed the search of the request: with it the example stayed O(n·E), quadratic. It also missed `conflict_pairs`, the searches of the program per amount, and that evaluating element places ahead is not allowed for `find`, `any` and `all`. With steps 2 to 7 as they are now, nothing in this example, nor in the other list operators, grows faster than n log n.

Memory is not a problem (the user, 2026-12-04): nothing is freed during an evaluation, and the plan does not change that.

## To settle at the start

- Settled 2026-12-04: Aeneas translates a function that returns a slice borrowed from the shared `Vec` (`&heap.slab[start..start + len]`, also inside `Option`); a shared borrow becomes a `Slice` value, with no backward function. Reads in place are used, not copies. Checked with Charon and Aeneas of the flake (`2e3d448`) on a crate of that shape: everything translated, nothing opaque, and `lake env lean` in `engine/verification/lean` accepts it. `engine/src/core` already does it (`outcomes.rs` `sources_of`, `premises.rs` `labels_of`).
- How many of the proof files listed for `intern` and `index_of` unfold the function instead of using its specification lemma.
