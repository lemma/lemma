# Plan: no limits, proven

Archived on 2026-12-20, done but for the loading-time tests. [`PLAN.md`](../PLAN.md) is the current plan.
Section 6 (decisions) and section 8 (what to report) still count. The three earlier plans are in `archive/` and are not followed anymore.
Section 7 says which parts of them still count.

## 1. Goal

The Lemma IR was implemented and proven in Lean. One change is being made on top of that:

**No limits.** One plan evaluates any finite request. No size limit on steps, rows, nesting,
list lengths or storage. A program has fewer than 2^32 expressions (section 6).

Done means: the statement "the Rust core does what the specification says" is proven in Lean
again, for a specification without limits.

**Not part of this plan: exact arithmetic through algebraic simplification.** Decided on
2026-12-18. Arithmetic on fractions is exact. `sqrt`, `log`, `exp`, `sin`, `cos`, `tan`, `asin`,
`acos`, `atan` and powers give their exact value when it is rational (`sqrt 16` is 4), and otherwise
the nearest multiple of `10^-28`, as the specification says (`Primitives.lean`, `approximate`).
`exp(log(5))` is `4.9999999999999999999999999999`, and `sqrt 2 * sqrt 2` is not exactly 2. The reason: no user can predict where
simplification stops, so it would make it unclear when a result is exact.

## 2. How the work is done

These rules exist because each one was broken on 2026-12-18.

1. **Specification first.** A change of meaning is written in
   `engine/verification/lean/Specification/Ir` before any Rust changes. Lean then fails against
   the Rust until the Rust and the proofs follow. That failure is wanted.
2. **The specification is not a proof.** "Core first, then proofs" never means "Rust before
   specification".
3. **One branch, one directory.** All work is in `~/Projects/lemma-core`, branch `lemma-core`.
   No copies, no worktrees, no second repository, no parked versions of the code.
4. **Statements are never weakened.** A theorem is stated in full. Where the proof is missing,
   its body is `sorry`. The axiom check stays red on every `sorry`.
5. **One list of what is open.** `engine/verification/VERIFIED.md` lists every top-level theorem
   as proven or open. A status report is which lines of that list changed.
6. **Tests are not the measure for the core.** They matter for what the theorems do not cover:
   lowering from source, export of values, JSON, schema, formatting. Do not run or edit tests to
   decide whether a step of this plan is done, unless the step says so.
7. **One step at a time, in the order of section 5.** A step is finished before the next starts.
   Each finished step leaves a state that can be committed. Commit only when asked.
8. **This file is kept current.** When a step is done, tick it here. When something is decided,
   write it in section 6.

## 3. What must be true at the end

For every valid program and every finite request that belongs to it:

1. **Existence and uniqueness.** There is exactly one answer.
2. **Correctness.** Every answer the Rust core returns agrees with the specification.
3. **Safety and termination.** The Rust core never reaches a `BUG` panic, never reads an
   invalid index and never loops forever.
4. **Completion.** For a representable call with enough machine resources, the Rust core returns
   the specified result. An implementation that always stops does not meet this.
5. **Query.** `needed` and `known` agree exactly with the specification, also for rows that
   contain themselves. `must` keeps its guarantees and its precision.

## 4. Where we are (2026-12-20)

| Layer | State |
|---|---|
| Specification | Done |
| Rust | Done |
| Proofs | Done: `answering` and the theorems of the runtime calls are proven, with no `sorry` |
| Full gate | Run on 2026-12-20: green but for the loading-time tests (section 8) |

The four size bounds that were left (2026-12-19, step 7): `RequestRepresentable` has no count any
more; `Program.Counted` asks the indices of the machine (`partRoom`) instead of `2^28`;
`Value.DimBounded` and `Reason.dimensionTooLarge` stay, with the reason in their text (section 8).

The symbolic evaluator that was merged on 2026-12-18 is taken out again. The tag `staged-evaluator`
(`5e60e3c`) still holds it, with its 109 Lean files, in case exact arithmetic is taken up later. It is not used by
this plan.

## 5. Steps

### Part A: make everything fail in the right place. No proof work.

- [x] **1. Extraction.** (2026-12-18: the new extraction differs from the old one only in `tree_room`, the `WorkStack` method names and `operand_len`.)
   `cargo run -p xtask -- translate`, copy the generated files. No edits
  by hand. Done when: `Generated` is the current core.
- [x] **2. Contract.** (2026-12-18: builds; 12 of the 553 theorems in the axiom report are open.)
   Every top-level theorem in `Proofs/Theorems.lean` stated in full against
  the specification without limits, with `sorry` where the proof is missing. Done when: the
  statements are written and `Proofs/Theorems.lean` builds with its `sorry`s.
- [x] **3. One full build.** (2026-12-18: 1,091 of 1,654 modules build; 548 of the 560 theorems in the axiom report are proven; the list is `engine/verification/VERIFIED.md`.)
  `lake build Proofs` once. Done when: `VERIFIED.md` lists every
  top-level theorem as proven or open, and every module that does not build. Then stop and
  report.

### Part B: resolve the list.

- [x] **4. Evaluation proofs** (`eval`, `sweep`, `total`, `explain`) against the new extraction.
  (2026-12-18: `machineOfStep` proven; `total` and `explain` also from the heap that an evaluation
  leaves (`Proofs/Machine/Extend.lean`), so the runtime theorems need only `listsRefines` and
  the query. 2026-12-19: `listsRefines` is proven, see step 6.)
- [x] **5. `must` in the specification.** Show that its set exists with rows that contain
  themselves, or change the definition so that it does. A change of what `must` promises is
  asked first.
  (2026-12-18: definitions unchanged. `MayBePresent` is monotone in the places that may change
  in a world whose request supplies nothing (`ChangesMono.mbp_mono`, `Proofs/QueryChangesMono.lean`),
  so the operator of `World.IsFix` has a least fixpoint (Knaster-Tarski), which is `chOfA`:
  `QueryDepthW.Fix.fix_existsA`. With it `unavoidable`, `optional_row`, `Answering.optional_row`,
  `sim_mayOut_accepting` and `Must.preserved` are proven; 10 of the 579 theorems in the axiom
  report are open. The `never` clause of `MustFor` is covered: `Step.canValue` shows that an entry
  with a value may have one (`CanValueFor`) at every related place.)
- [x] **6. Proofs of the Rust `query` and `must`, and of the list check.** Written once, against
  the final core. The list check (`listsRefines`) is here because its proof
  (`Proofs/Plan/ListFallback.lean`) goes through the same query modules. `rootDependencies`
  (`Proofs/Runtime.lean`) is `query` and `must` on the heap that the runtime keeps.
  (2026-12-18: `QueryCorrect` and `MustCorrect` follow from six contracts of the functions they
  call (`Proofs/Query/Contracts.lean`, on the state of the Rust as `WorldRep` and `ClosedRep` of
  `Proofs/Query/WorldRep.lean`): `step_room_spec`, `world_new_spec`, `close_spec`,
  `needed_graph_spec`, `known_graph_spec`, `must_spec`. They are open. Order: the first two, the
  two graphs, then `ensure` and `record` (`ARec.Rep` of every record), `close`, `must`. The old
  proofs of the query were written for the Rust with `canon`, depths and limits; of its functions at
  `093fec61`, 214 are unchanged, 109 changed and 90 are gone, and 59 are new. The proofs of the
  unchanged ones are kept; the rest are written again.)
  (2026-12-18: `step_room_spec`, `world_new_spec` and `needed_graph_spec` are proven. For the
  last, `needed_graph` checks room for its heap and its closure and returns `Stop::Index`
  without it (`graph.rs`); the keys of pending `given`s have their rows at sites
  (`Proofs/Query/NeededSited.lean`). `open_round` in `world.rs` also resets the walk cache.)
  (2026-12-18: `known_graph_spec` is proven. The two loops over the `given`s of `reach_graph` and
  `known_graph` are one function `givens_rows` in `graph.rs`, with `Ends` saying which own keys
  join; `own_end` always reads the path facts, `consults_rows` is split into `supplied_rows`,
  `chain_keys` and `open_units`, and `nameable_units`, `member`, `known_paths`, `shape` and
  `unsettled` return `Stop::Index` without room. Its proof is one loop invariant `RowsInv`
  (`Proofs/Query/GraphGivensLoop.lean`).)
  (2026-12-19: `close_spec` is proven (`Proofs/Query/CloseLoop.lean`) from four contracts of the
  calls on the world (`Proofs/Query/CloseCalls.lean`): `id`, `supplies`, `global_reads`, `record`.
  `id` (`Proofs/Query/WorldId.lean`) and `supplies` (`Proofs/Query/WorldSupplies.lean`) are
  proven; `global_reads` and `record` are open. Rust: `World::id` and `add_way` check room before
  they add; `visit` checks room after `record`; the loop body of `visit_ways` is the function
  `way_step`. `WorldRep` holds the room of the places and the ways, and a walk holds the path and
  instances it stands for, so that it is kept when the heap grows (`Proofs/Query/WorldRepMono.lean`).)
  (2026-12-19: `listsRefines` is proven (`Proofs/ListsRefines.lean`). The bodies of
  `Answering.list_dependencies` and `Answering.needed_at_key` are written in
  `Proofs/Theorems.lean` and were compiled as copies in a separate file; `Theorems.lean` itself
  still has to be built, when the query modules that it imports build.)
  (2026-12-19: the five outdated query tests are ready as a patch, not applied. It also adds a test
  that compares `must` with the accepting world without cuts (`World::new_whole`). In `world.rs` it
  adds only `#[cfg(test)]` code and comments.
  With it 243 of the 244 core tests pass. The one that fails,
  `query_reads_the_path_of_each_nested_part_once`, is a real slowdown: `follow_alone` walks the
  same paths again.)
  (2026-12-19: `must_spec` is proven, and with it all six contracts: `queryCorrect_holds` and
  `mustCorrect_holds` (`Proofs/Query/Contracts.lean`) have no `sorry`. Found on the way: with rows
  that contain themselves, the records that `must` reads depend on each other, so one pass over
  the places gives a wrong set. The Rust now computes `must` in rounds (`prev`, `later`, `changed`
  in `World`): a late read takes the record of the round before, until no record changes
  (`Proofs/QueryCut*.lean`, `Proofs/Query/WorldRounds.lean`). A panic of `must` on a stop in the
  middle of its loop is fixed (`project_set`, `member_places`, `lacking`).)
  (2026-12-19: the contracts hold on any heap that holds the memo of `total` (`QueryInputs`,
  `Proofs/Query/Contract.lean`), so `rootDependencies` is proven from them and from the two works.)
  (2026-12-19: the slowdown of `follow_alone` is fixed: the world of the query keeps what it found
  of the paths and the entries met on them (`World.named`, `World.met`), so a path is followed once.
  Proven in `Proofs/Query/FollowAlone.lean` (`met_on_spec`, `NamedOk`). The outdated query tests of
  the patch are corrected, without its second accepting world (`World::new_whole`): `must` is
  proven, so nothing is left to compare. 243 of 243 core tests pass.)
  (2026-12-20: `queryWork` and `mustWork` are proven (`Proofs/Query/QueryWork.lean`,
  `Proofs/Query/MustWork.lean`) for `queryCost` and `mustCost`, formulas of the places, frames,
  instances and runs that the rules can make (`Specification/Link/Works.lean`). The first formula
  that was proven was too loose: with units an invoice of 1,000,000 lines did not fit. The final
  one covers it 29 times over. The table is in `engine/verification/VERIFIED.md`.)
- [ ] **7. Close.** Define `rustWorks`. Remove or justify the four remaining bounds. Top-level
  theorems, axiom audit (`propext`, `Classical.choice`, `Quot.sound` only), then the full gate
  once: `nix develop -c cargo precommit` and `cargo run -p xtask -- verified`. No fuzz.
  (2026-12-19: 372 old proof files import, directly or not, a file that no longer exists, so they
  can not compile, and nothing that `Proofs/Theorems.lean` or `Proofs/Runtime.lean` imports needs
  them. Remove them after `must_spec`, `queryWork` and `mustWork` are proven, and only after a
  commit: 156 of them have changes that are not committed and 1 is not in git. Make the list again
  first; 78 more are imported by nothing, but their own imports exist.)
  (2026-12-19: the four bounds are done.)
  (2026-12-20: `rustWorks` is defined, without parameters. The axiom report has 311 theorems, all
  with only Lean's three axioms. The 428 old proof files are removed, after commit
  `52d452ff`, which has them. The gate has run: `verified`
  passes, and everything in `cargo precommit` passes but the loading-time tests of section 8. This
  step stays open for those.)

## 6. Decisions

- 2026-12-19: step 7 comes before `queryWork` and `mustWork`, as an exception to the rule that a
  step is finished before the next starts (section 2, rule 7). The two theorems stay `sorry` until
  the works of `query` and `must` are defined by a real formula and it is proven that the Rust stays
  below them. They are not to be proven with a number chosen only because it exists. The old proof
  files (step 7) stay until then.
- 2026-12-19, decided by the user: a bound that is too loose does not count as finished. The measure
  that the agents made of it: on 64 bits the works of `query` and `must` cover an invoice of
  1,000,000 lines that is fully supplied, and the same with one price missing.
- 2026-12-18: no exact arithmetic through algebraic simplification (section 1).
- 2026-12-19: `sqrt` gives a number again, like `log`, `exp` and `sin`. Commit `a6648994` had made
  it an exact root with its own rules. With `side` = 2 these then had no value, only a violation:
  `(sqrt side) * 50%`, `(sqrt side) ^ 3`, `sin (sqrt side)`, `sqrt (sqrt side)` and a sum of three
  different roots. The line "Square roots stay as they are in the last commit", which stood in
  section 1, was written by the agent and was not a decision of the user. Accepted cost:
  `sqrt 2 * sqrt 2` is not guaranteed to be exactly 2.
- 2026-12-19: `search` of the query goes on with a rule at the read where it stopped, not at the
  first read again. Before, the work for a long list was quadratic. The meaning does not change.
- 2026-12-19: a program stays below 2^32: its expressions, expanded occurrences and evidence (what
  the data format numbers; the Rust refuses more when it loads). "No limits" is about requests and
  evaluation.
- 2026-12-18: a run that reads a supplied value too large for one step stops at the step that
  reads it, not at the start. The test `more_rows_than_a_step_can_index_stop_the_run` says so.
- 2026-12-18: three Rust changes in the core that are not about arithmetic stay:
  `Request::tree_room` does not allocate for a value with no value inside it; `operand_len` in
  `machine.rs` (clippy); the methods of `WorkStack` are `is_idle` and `take`, so that
  recursion-check does not see `PlaceStack` call itself.

- 2026-12-18: on the heap that the runtime keeps after an evaluation, `total`, `explain`, `query`
  and `must` may stop for the cells that heap already holds plus the work of their answer (the
  room checks of `storage.rs` count the cells of the heap). The runtime theorems say so; before,
  they had a premise that the heap is below `2^40` cells.

## 7. What still counts from the archived plans

Read these parts as the reference text until they are in Lean:

- `archive/REMOVE_LIMITS_PLAN.md`: "Requirement", section 1 (the theorem), section 2 (rows that
  contain themselves), section 3 (what goes and what stays), section 5 (done when).

Do not rely on:

- `archive/EXACT_ARITHMETIC_PLAN.md` as a whole. Its goal is dropped. Its section "What is
  guaranteed today" describes a "staged evaluator" that was never in this tree.
- "Order of work" and "Implementation findings" in `archive/REMOVE_LIMITS_PLAN.md`, and every
  mention of exact arithmetic or of joint milestones in it. Section 5 above replaces them.
- Links inside the archived files. They are written from the repository root.

`archive/LANGUAGE_ANALYSIS_PLAN.md` is about a different subject (read-only analysis of a
validated plan) and is not part of this work.

## 8. To report when the work is done

Keep this list. It is what the final report must name.

- **Changes to the specification made on 2026-12-18, with reasons:** `World.Rows`,
  `Evidence.AtSite`, the arguments of `GoodI`, `Supplied` over the world, `Ctx.RowsSited` in
  `Needed`.
- **Change to the specification made on 2026-12-19, with reason:** the world of the requests that a
  plan may accept covers rows at every depth (`World.more`, `World.deeper`, `World.IsDeepFix`,
  `chOfA` in `Specification/Ir/QueryWorld.lean`). Before, the places in rows nested deeper than the
  request were not among the places that may change.
- **Changes to the specification made in step 7 (2026-12-19), with reasons:**
  - `Ctx.RequestRepresentable` asks that a request is finite and that its names and numbers fit
    (`Key.Named`, `ReqVal.Named`). The counts of keys, path prefixes and values, the lengths of
    keys, texts, lists and amounts, the positions and the numbers of rows are no limits any more.
    What a request asks of the machine is its work, `Ctx.requestWork` (the paths that it names, its
    distinct values, and the largest number that it holds in an index).
  - `Works` has the work of `intake` (`request`), and the contract of `intake` in `Answering` is
    `demand (W.request c)`: before, `intake` never stopped, for requests below the limits. Every
    request below those limits is still taken on 64 bits, and the empty request on every
    machine (`intake_empty`). `machineWork` contains `requestWork`.
  - `Program.Counted`: an expression has at most `partRoom` parts and a program at most `partRoom`
    expressions, a sixteenth of the indices of the machine, instead of `2^28`. On 32 bits these are
    the same numbers. On 64 bits only the `2^32` of the data format is left (section 6).
    `CellSmall` of an instance cell and `StepSide.positions` follow it.
  - `Sc.Valid`, `CellSmall` of a text, `Helper.factorsDim` and `ReqValRep.rows` have no count.
  - Kept, with the reason in their text: `Reason.dimensionTooLarge` (exponents of a derived measure
    within 1,024) is a rule of the types of programs that `plan` reports; no request and no
    evaluation can meet it. `Value.DimBounded` (`2^40`) is a premise of the rules that follows from
    it; no theorem about a call speaks of it.
- **How far the proof reaches (2026-12-20):** the table in `engine/verification/VERIFIED.md`, "When
  a run completes". It is worked out from the proven formulas outside Lean.
- **Two checks removed from the Rust (2026-12-19), with reasons:** `Request::step_room`, which
  refused a request with a large value even when no step read it (now the step that reads it stops);
  and the check in `known_graph` that the entries of the request fit, because a key of the request is
  a cell of the heap and the check of the heap already covers it. `world_new_spec` and
  `known_graph_spec` are proven without them.
- **Theorem brought back (2026-12-20):** `Answering.mandatory_inputs`: every key that `must` returns
  is supplied in every request that gives the place a value.
- **Theorems dropped with the exact roots (2026-12-19):** 317 of the 591 in the axiom report, among
  them `Answering.exact_reconstruction`. None of them was in the report before commit `a6648994`.
- **Internal contracts restated on 2026-12-19:** `QueryCorrect`, `MustCorrect`, `QueryWork`,
  `MustWork` speak about any heap with the memo of `total`; the works count the cells of that heap,
  and `rustWorks` adds the work of the answer of `total` (`QueryContract.totalWork`).
- **Theorems deleted because they are false or unprovable for the accepting world:**
  `RKA.twin_acc`, `RKA.answer_good_accepting`, `ranked_accepting`, `answer_good_accepting`,
  `Fix.fix_existsA`, `Fix.fix_uniqueA`, `fin_accepting_of_branch`, `fin_stepReads_accepting`,
  `fin_stepSkel_accepting`, `fin_chainLen_accepting`, `fin_chains_accepting`, `finW_branchA`,
  `reach_finiteA`, `inst_finiteA`, `elem_finiteA`, `list_finiteA`, `keys_finiteA`,
  `pinned_uniqueA`, `famW_accepting`, `family_unobserved_accepting`. Step 5 restored
  `Fix.fix_existsA`, proven by monotonicity instead of the ranking `μ`. Step 6 decides whether the
  Rust proofs need a replacement for any of the others.
- **Theorems deleted because they only spoke about a depth or a limit:** `Key.Gen.kinds`,
  `Key.Gen.rows`, `Key.rows_of_kinds`, `p3_junction_depth`, `p4_endOut_depth`, `p4_or_depth`,
  `p5_noValue_depth`, `p5_present_depth`, `p5_product_depth`, `hasPresent_depth`,
  `depth_noValue`, `wcov_depth`, `junction_depth`, `Ctx.Intake.rows_le_of_req`, `valTyW_mono`,
  `valTyW_len`, `within_inv`, `occ_within`, `occ_longest`, `zip3_mem`, `occ_self`, `keyOf_rows`,
  and the modules `QueryRename*`, `QueryDepth`, `QueryDepthW`, `QueryDepthRel`,
  `QueryDemandRegion*`, `QueryDemandCanon`.
- **Statements of supporting lemmas that were narrowed:** `QueryEmpty.bounds`, `all_requests`,
  `static_union` (reach part under `RowsSited`); `fin_reach_pattern`, `fin_known_pattern`,
  `reach_pattern`, `known_pattern`, `finP_place_pattern` (carry a row bound); depth parts dropped
  from `junction_some`, `lookup_exact`, `OpRule`, `fold_top`, `out_iff`, `reads_iff`,
  `witness_sufficient_*`, `pinned_iff`, `filter_exact`, `sort_exact`, `sum_exact`,
  `product_exact`, `map_exact`, `lookup_rows`; `p8_given_list`, `p8_given_elem`, `p8_row_path`
  (conclude a disjunction); `FamWorld.rhyp`; `finARows`, `GivenRows.supplied`. Checked on
  2026-12-19: every top-level theorem that uses them is proven in full (`covering`, `shrinking`,
  `irrelevance`, `done`, `unavoidable`, `queryCorrect`, `mustCorrect`). The reach parts of
  `EmptyQuery.*` keep the premise `RowsSited`: a key without it is a key of no request, and `needed`
  and `known` never hold one.
- **Tests removed because the requirement `exp(log(x)) = x` is dropped:**
  `distinct_logarithms_with_zero_previews_recover_their_own_arguments` (was in the last
  commit), and four that were never committed:
  `logarithm_inversion_recovers_each_argument_in_every_order_and_row`,
  `requesting_a_logarithm_preview_keeps_the_exact_result`,
  `distinct_logarithms_with_equal_previews_compare_unequal`,
  `approximate_result_is_distinguishable_from_the_same_fraction`.
- **Test expectations changed for the same reason:**
  `nested_identity_elim_keeps_inner_fold_in_explanation` expected `5` in the last commit and
  now expects `4.9999999999999999999999999999`; an uncommitted `assert_eq!(*result, 5)` is
  taken out of `exp_of_log_keeps_domain_veto`.
- **Test expectation changed for the limits:** `more_rows_than_a_step_can_index_stop_the_run`
  expects 4 heap cells (the root instance and its frame exist when the run stops), not 2.
- **The 74 tests of commit `093fec61` that no longer exist by name** (from the diff), by the
  requirement that went away:
  - Planning rejected a program or host by the number of steps, the rows, the number of frames or
    the length of lists. A program has none of these any more. (13)
    `direct_plan_checks_admission_and_preserves_explanations`,
    `a_body_has_the_total_of_its_operand_and_the_frames_of_its_scope_as_frames`,
    `a_bound_above_the_steps_is_a_steps_rejection`, `a_length_above_longest_is_a_size_rejection`,
    `a_length_that_is_too_small_is_a_lengths_rejection`,
    `a_list_that_a_request_supplies_has_the_length_and_the_total_of_the_limit`,
    `counts_saturate_at_the_cap`, `frame_counts_keep_the_fuel_limit_for_unsettled_applications`,
    `frames_and_the_bound_follow_the_applications`,
    `index_expressions_over_lists_within_longest_are_not_too_large`,
    `a_body_over_a_list_that_may_change_counts_a_frame_of_its_scope`,
    `a_request_makes_twice_the_rows_of_a_definition`,
    `host_policy_and_core_admission_are_both_required`.
  - Planning computed how much room `query` and `must` need (`plan/room.rs`) and rejected what did
    not fit. That module is gone: the query stops when the machine has no indices left, and
    `queryWork` and `mustWork` say when it does not. (31)
    `member_indexes_preserve_first_declarations_and_annotation_order`,
    `request_room_includes_total_replay_and_query_storage`,
    `supplied_read_budget_preserves_labels_and_limits_each_site`,
    `the_room_holds_just_inside_with_the_renamer_cells`, `the_room_of_a_given_and_a_sum_by_hand`,
    `the_room_of_a_map_by_hand`, `the_room_of_a_region_by_hand`,
    `the_room_rejects_by_the_renamer_cells`,
    `a_given_with_a_fallback_holds_its_fallback_and_the_row_within_the_record_bound`,
    `a_long_chain_of_delegates_through_rows_is_within_the_record_bound`,
    `a_lookup_of_an_index_of_many_lists_reads_within_its_record_bound`,
    `a_lookup_of_an_index_of_many_tables_is_within_the_place_ids`,
    `a_pick_of_a_choose_of_many_lists_is_within_the_place_ids`,
    `a_pick_of_a_map_over_a_changing_list_is_within_its_concrete_count`,
    `a_program_without_unit_rows_and_without_reads_has_zero_read_maxima`,
    `append_and_top_search_within_the_planned_leaves`,
    `chains_of_delegates_through_more_rows_are_within_the_record_bound`,
    `evidence_that_is_no_ranking_is_rejected_without_a_room`,
    `record_families_of_the_list_forms_within_member_counts`,
    `record_families_within_member_counts`,
    `same_rank_delegation_chains_obey_the_planned_record_bound`,
    `supplied_amount_reads_from_distinct_unknown_row_lists_fit_the_record`,
    `supplied_amount_reads_through_nested_rows_and_applications_fit_the_record`,
    `the_keys_below_the_root_at_a_given_are_within_the_planners_charge`,
    `the_paths_of_edges_across_regions_are_within_the_planners_charge`,
    `the_places_a_supplied_amount_needs_are_within_the_reads_of_its_given`,
    `the_room_rejects_records_that_grow_with_the_rows`,
    `the_runs_of_a_step_reach_the_planned_factor`,
    `the_steps_of_a_global_walk_are_within_the_planners_count`,
    `the_sum_over_a_million_rows_is_planned`,
    `the_synthetic_size_visited_by_reaches_fits_the_record_maximum`.
  - The query followed rows only to a depth, and a step gave nothing deeper. There is no depth any
    more (`table.rs` `DepthTable`, one graph node for each depth). (8)
    `an_elementwise_step_with_no_outcome_reads_nothing`,
    `one_recursive_list_has_two_n_plus_two_nodes_and_three_n_plus_one_edges`,
    `two_recursive_lists_have_two_n_plus_two_nodes_and_five_n_plus_two_edges`,
    `recursive_rows_unsupplied`, `a_depth_is_made_only_for_the_cells_asked_about`,
    `a_reached_cell_that_stands_for_nothing_is_a_bug`, `depths_follow_depth_le`,
    `global_reads_grow_polynomially_in_the_rows_limit`.
  - The query renamed the rows of one definition into each other to share their records
    (`query/canon`, classes of roots). That code is gone: one unknown row stands for all rows of a
    definition. (12) `a_renamed_table_with_keys_has_its_index`, `cells_swap_and_swap_back`,
    `keys_swap_below_either_root_and_stay_elsewhere`, `roots_of_a_key`,
    `two_lists_of_one_class_share_their_nodes`, `global_swap_below_an_unread_list`,
    `a_root_reached_through_an_unreached_owner_is_a_class_of_its_own`,
    `a_root_that_is_not_reached_is_a_class_of_its_own`,
    `only_the_final_images_of_a_materialized_place_get_ids`, `roots_of_one_class_share_a_record`,
    `the_global_reads_are_a_set_the_swap_maps_onto_itself`,
    `the_global_walk_reuses_the_first_row_instance_without_renaming_cells`.
  - The runtime refused a request or an artifact by its size, or started `total` again on a small
    heap when the first heap was too large. There is no such size, and `total` goes on in the heap
    of the evaluation (`Proofs/Machine/Extend.lean`). What two of these tests also checked is still
    tested: a value that points to itself or to nothing, and a value of the wrong type. (10)
    `expanded_values_and_distinct_keys_share_the_request_budget`,
    `full_path_table_allows_shared_prefixes_and_rejects_new_cells`,
    `dense_unit_vectors_charge_reserved_columns_and_the_target`,
    `expanded_evidence_is_bounded_before_planning`, `only_nested_bodies_accumulate_saved_bindings`,
    `restart_recreates_shared_paths_and_indexes_without_evaluation_cells`,
    `total_restart_preserves_root_explanations_for_values_and_violations`,
    `intake_uses_admitted_limit_and_keeps_shape_violations`,
    `request_references_and_expanded_size_are_checked`,
    `root_replay_respects_the_initial_heap_ceiling`.
- **Tests that fail:** `load_wide_5000_under_bound` (35 s alone, bound 21 s). The cause: planning
  looks up a member by walking all members (`find_member` in `plan/measures.rs`, `member_ann` in
  `plan/mod.rs`), so its time grows with the square of the number of members; this spec has 15,000.
  Of 29 samples of the running test, 21 are in those lookups. Both functions were there before the
  limits were removed (`093fec61`). An index of the members changes the planner of the core and
  its proof (`planRefines`). `load_deep_5000_under_bound` (4 s alone, bound 6 s) and
  `load_nested_catalog_scales_with_unique_rows` (6 s alone, bound 11 s) pass alone and fail in the
  full test run.
- **Slow tests that pass:** `component_chain_10000_missing_cost_true` and `_false` (227 s each in the
  full test run).
- **Removed with the exact roots (2026-12-19):** `Value.radical`, `Quadratic`, `Biquadratic`,
  `RadicalArithmetic`, `RadicalRound`, `UnitScale`, the cells `Radical` and `Pair`, the requirement
  `exactScalePositive`, `math/quadratic.rs`, `math/biquadratic.rs`, `math/radical_order.rs`,
  `eval/exact.rs`, and `eval/numeric.rs` with `NumericGraph`, which nothing used. In the API: the
  values `radical` and `radical_amount`, and `Preview`, `preview` and `decimal_preview`, which only
  existed for roots.
- **Tests changed because the meaning of `sqrt` changed (2026-12-19):**
  - `decimal_storage_pipeline.rs`: `sqrt_irrational_stays_decimal` is back as it was in `42a3959d`.
  - `transitive_normalization.rs`: `cross_rule_sqrt_product_is_exact_two` is now
    `cross_rule_sqrt_product_multiplies_the_rounded_root`.
    `exact_root_as_unit_scale_survives_conversion` is now
    `a_root_as_unit_size_converts_to_numbers`; it no longer expects that the squared size is 2.
    `nonpositive_irrational_scale_reports_the_unit_requirement` and
    `reconstruction_preserves_missing_and_negative_inputs` have new names and the same
    expectations. New: `calculations_with_an_irrational_root_give_numbers`.
  - `transitive_normalization.rs`, removed, they state that roots cancel or compare exactly:
    `reconstruction_preserves_both_rule_references`,
    `reconstruction_compares_the_mathematical_value`,
    `reconstruction_returns_the_supplied_fraction_in_the_explanation`,
    `literal_reconstruction_is_exact`, `root_is_strictly_greater_than_its_rounded_preview`,
    `mixed_radical_conjugates_cancel_across_rules`, `scaled_radicals_compare_equal_across_rules`,
    `mixed_radical_order_is_independent_of_basis_and_operand_order`.
  - `math_ops.rs`, removed: `test_sqrt_cross_rule_product_exact_two`, it states that
    `sqrt 2 * sqrt 2` is exactly 2.
  - `exact_value_decisions.rs`: the values are thirds instead of roots. Removed, because a sum of
    three roots has a value now: `undecided_values_reach_every_consumer_as_the_precision_violation`
    and `undecided_constant_is_rejected_when_planning`.
  - `exact_structured_output.rs`, its fixture, `explanation_provenance_oracles.rs` and the CLI test
    of `evaluate --json`: a root is a number.
  - Unit tests removed with the code: in `lists.rs`
    `top_counts_exact_cancellation_across_large_bases`, in `keyed.rs`
    `exact_keys_match_across_bases_and_sort_stably`, in `units.rs`
    `exact_product_uses_magnitudes_even_for_large_derived_dimensions`, in `primitives.rs`
    `symbolic_binary_rejects_incompatible_operands` and
    `radical_rounding_preserves_the_measure`, in `query/tests.rs`
    `squared_unit_uses_its_irrational_size` and `amount_over_root_unit_at_exact_limit`, and the
    tests of the removed modules.
- **Known gaps outside the proofs:** `on_demand` in `compiler/api/answer.rs` panics when the host
  has no room; a refused allocation aborts; the machine is proven for one word width and
  planning for 64 bits only. (`explain` on the root memo and `total` on a heap that is not the
  initial one were gaps; proven on 2026-12-18 in `Proofs/Machine/Extend.lean`.)
- **Proof modules deleted on 2026-12-18 in step 4:** `Proofs/Machine/Cost.lean` (imported by
  nothing; spoke of the removed bound `Program.bound`), `Proofs/Machine/RootExplain.lean` and
  `Proofs/Machine/SuppliedSum.lean` (premises of `2^40` cells; replaced by
  `Proofs/Machine/Extend.lean`, which has no such premise).
- **Top-level theorems dropped, not stated yet, or restated on 2026-12-18:** the lists are in
  `engine/verification/VERIFIED.md` ("Counts" and "The calls that the runtime makes").
- **The gate on 2026-12-20, after the old proof files were removed:** `verified` passes over all 1312
  proof files. `cargo precommit` passes up to the tests and stops there at the loading-time tests.
  All tests without that stop: 4865 of 4868 pass. The steps after the tests (package lists, npm,
  cargo-deny) passed just before the commit; no Rust has changed since.
- **The gate on 2026-12-20, before the commit, without fuzz and coverage:** fmt, todo-check,
  recursion-check, clippy (host, `core`, `runtime`, wasm32), versions, schema, zed, Elixir, npm and wasm,
  package lists and cargo-deny pass. The extraction is the same as `Generated`. Tests: 4868 run, 4865
  pass. Of the 3 that fail, `load_deep_5000_under_bound` and
  `load_nested_catalog_scales_with_unique_rows` pass alone; `load_wide_5000_under_bound` takes 35 s
  alone, above its bound of 21 s. `verified` was not run: it builds every file under `Proofs`, and the
  old proof files do not compile.
- **The gate on 2026-12-19, before the commit, without fuzz and coverage:** fmt, todo-check,
  recursion-check, clippy (host, `core`, `runtime`, wasm32), versions, schema, zed, hex, VS Code, npm
  and wasm, package lists and cargo-deny pass. Tests: 4935 of 4938 pass; the 3 that fail are the
  time bounds above. `verified` was not run: it builds every module under `Proofs`, and the old proof
  files do not compile.
