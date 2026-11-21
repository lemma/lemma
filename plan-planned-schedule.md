# Plan: planned evaluation schedule (design 2)

Replace the demand-driven frame machine in `engine/src/evaluation/tree.rs` with a program that planning emits and the evaluator runs as a loop. NormalForm stays the single representation: the program references NormalForm cells by id, so there is nothing to drift (the reason 0.9.0 dropped the 0.8.17 VM).

Part of release 0.11.4. The single-pass-per-row decision (each member of an instance evaluated once, no language change) is compiled into the program instead of enforced by guards in the walker. The working tree already enforces it in the walker (one context per row, guards per instance); the program makes those guards unnecessary by construction.

This version folds in the dry run of the first draft (three reviews of the walker, the planner, and laziness against the code) and the fixes made since.

## Goal

The cleanest architecture that gives correct results, implemented optimally. Timing numbers are measured and reported, never targets.

## Requirements

1. **Termination by construction.** The evaluator runs a program counter that only moves forward. The only repetition is a bounded loop over request data: the rows of a list, and the row tree of a self-list (walked with an explicit stack, bounded by the request's row count and `max_list_depth`). No frame stack, no scope stack, no `open_rows` / `active_rules` / `active_cells`.
2. **Every operand is computed before it is read.** Reading an operand that is not filled is `panic!("BUG: ...")`. A missed planning edge crashes; it never hangs and never reads a stale value. "Filled" is a separate bitmap per context: `values[i] == None` already means "unbound data" (`finish` in `tree.rs`) and cannot double as "not computed".
3. **One set of evaluation edges.** The existing checks keep their jobs, because typing and normalization consume their output before `build_execution_plan` runs:
   - `topological_sort` orders typing (`infer_rule_types`, `check_rule_types`), `link_spec_values` and normalization (`graph.rule_order`).
   - `compute_data_reference_order` and `check_binding_reference_cycles` keep the data-reference order and the "Circular data reference" error.
   - `sort_show_rules` keeps the Show order and its cycle message.

   The builder owns the evaluation edges at (instance, node) granularity: forced reads, Show and template reads, deferred wires, scale targets, pins, options rules. Its cycle phase runs in `validate` at the position of today's forced-edge checks, on rule-level nodes, so cycle errors are still reported before type errors. Cell segments are attached after normalization. A planning assertion checks that the builder's order is consistent with `rule_order`.
4. **Values need only the work values need.** Without explain, a step runs exactly when the walker would fill that cell today, under the same decisions, in the same order. That includes runtime short-circuits:
   - piecewise reverse scan with its propagate outcome;
   - `OrderedDispatch` regions;
   - `and` / `or`;
   - fold, binary and divisive operands after a definitive veto;
   - list arguments after a vetoed argument, and list operations that read no rows (`count`, `first`, `last`, indexed `find`);
   - key scans stopping at a vetoed key;
   - member hops on a vetoed base.
5. **Missing data reads settled decisions.** When a rule's result misses data, every live decision under it is evaluated before its missing data is collected: in its own context, in row contexts, and in the owners of deferred bindings. This is `settled_missing_data_for_rule` in `evaluation/mod.rs` today. The program keeps it: a missing-data result runs the rule's not-yet-run live regions in a settle pass, with the same region machinery, until none is left. Options rules are evaluated before their options are read. `missing_data` and `missing_data_options` depend on the spec, the data and the rule only.
6. **Explanations do more work, in the same program.** Work only narration needs gets an explain guard on the same steps, not a separate block:
   - origin pre-images, including an `OrderedDispatch`'s source piecewise scan;
   - arithmetic siblings after a definitive veto.

   Examples: "not a definitive veto, or explain"; "origin region, explain only". An explain-only region can branch internally, so it carries its own decision steps. One interpreter runs everything. Narration stays a pass over the filled table; it never evaluates.
7. **Observable output is unchanged.** Values, vetoes, `missing_data` and its order, `missing_data_options`, explanation trees (the `rules` table, `data_unused`, row reads, the set of built row contexts), response row tables, and "an unreached source is not evaluated" match the suite at cutover.
8. **One implementation, always.** No second evaluator at any point, including in test builds. The cutover replaces the walker in a single change.
9. **Determinism.** Program order is fixed at planning; no iteration over unordered collections affects output.
10. **No native recursion** (recursion-check stays green). Nesting is flattened into forward jumps and explicit stacks.

## Program model

### Storage

- **Cell segments per template.** Each template plan holds, per rule (and per member end), its cells in evaluation order plus its region structure. These are wiring-independent and shared through the template's `Arc<ExecutionPlan>`. Cell ids are already topological inside one rule's segment: `intern` assigns ids only from existing children and origins, `extract_reachable` remaps in ascending order, and `ensure_data_leaves` appends childless leaves.
- **Root program per root plan.** It holds only the per-instance ordering of (context, segment) and slot steps. It lives on the root `ExecutionPlan` and is reused with it. Per-cell steps for every instance are not stored, because diamond imports multiply instances (fan-out to the power of depth), and every plan is both a root and a template.
- **Contexts.**
  - The root, every static `uses` instance, and every global (keyed by holder for pinned slots) are known at planning.
  - Every spec-written row of an instance list is its own static context, since rows of one list can carry different `Deferred` wires.
  - Rows supplied by evaluation data carry only data, never wires, so rows of one list share one (template, phase split).

### Regions and emission points (laziness)

- **Regions.** A region is a span of steps guarded by a live bit. A decision step sets `live(child) = live(parent) && outcome`. Outcomes include taken, not taken, propagate, region index (dispatch), "not a definitive veto, or explain", list-loop exit, and "indexed for these key fields". The decision always precedes the region it guards, because the walker evaluates it first.
- **Emission points.** A cell gets one emission point per region that demands it, in first-demand order. A point runs iff its region is live and the cell is not filled, together with its not-yet-filled operands.
  - This is what dominator blocks get wrong. Cells are hash-consed: `x > 5` written twice is one cell, so a cell can be both inside a condition and inside the body that condition guards. Its first point (in the condition) runs; its second point (in the body) is skipped when already filled, and runs when the condition never reached it.
  - Dominators only prune: an emission point is dropped when an earlier point in an enclosing region always runs whenever it would. Dominators never hoist a shared cell.
- **Size.** At most cells × regions per instance.
- **Order.** The program order is the walker's first-demand depth-first order:
  - pins first, then requested rules in request order;
  - piecewise: `cond_n`, then `body_n` if taken, down to the default;
  - `and` / `or` and folds left to right; binary operators left then right; dispatch scrutinee before region;
  - list operations: the list, then the scoped arguments, then the per-row span.
- **Folds and binary operators** become one step per operand, so a guard can read the partial veto between operands.

### Step kinds

| Step | Runs | Covers today's |
|---|---|---|
| `Cell { ctx, id }` | one cell, operands filled | `step_cell` computation |
| `Rule { ctx, rule }` | a rule's root cell into `rule_values`, after its `scale_dependencies` | `step_rule` |
| `Slot { ctx, path, action }` | data reference chain, deferred wire, options check, scale settle | `RowPhase::Resolve`, `bind_resolved_slots`, `check_data_options`, `settle_stored` |
| `Branch { decision, outcomes }` | sets live bits: taken / not taken / propagate | piecewise scan, `and` / `or` |
| `Switch { scrutinee, regions }` | one of N regions live | `OrderedDispatch` |
| `SelectBody { holder, slot }` | `-> effective` body selection, lazily in the region that first reads the slot, per holder context | `resolve_dynamic_imports` (root, eager), nested pins (lazy at first read) |
| `RowRead { ctx, row, end }` | the precompiled slice of `(template, end)` on the row's context, idempotent per row through the filled bitmap | `RowBody::Rule` / `Leaf`, `step_read_row` |
| `EnsureRow { source, template, slice }` | a row known only at run time: a `find` / `first` / `last` result, a deferred owner through `scope(hops)`, including a cached owner context | `DeferredOwner::Cached`, member hops on runtime rows |
| `Rows { ctx, list, kind, body, exits }` | consumer steps once per row with a per-iteration scratch table (nested by row level), early exits; instance or value list | `ListState::PerRow`, `Args`, `row_mask` cells |
| `RowsTree { ctx, list, template }` | self-list rows from the data: early phases top-down, late phases bottom-up, explicit stack | `RowPhase::Children`, `self_rows` |
| `KeyScan { list, fields }` | key reads over rows, break on veto, behind a branch on "indexed for these fields" | `KeyScan`, `ScanThen`, `stored_list`, `key_overridden` |
| `Dispatch { value, candidates }` | rows a rule yields (`SpecCandidates`): one sub-region per candidate identity | spec-valued rules, list-typed wires |
| `InlineDeferred { owner, target }` | deferred targets inside `WithRow` operand values, behind "value holds this target" | `unforced_deferred_in_values`, `inline_row_binding` |
| `ForceRowScale { row_source, targets }` | a per-row literal's unit scale targets in its row's template, forced in that row before the literal settles | `unforced_row_scale` |
| `RowLogMark` / `RowLogRecord { consumer }` | attribution of missing row keys and row reads to the consumer cell | `row_log_mark`, `record_row_log` |
| `ListFold { ctx, id }` | sum, count, find, first, ... over the scratch values | `step_list_op` folds |
| `Settle { ctx, root }` | a missing-data result's not-yet-run live regions (Requirement 5) | `Settle` frame, `RowBody::Settle` |

### Phase split and rows

- **Phase split.** Members an instance's children read through wires come in an earlier phase than members that read the children. Issue 1a compiles to: `peak.required`, rows of `peak.components`, then `peak.cost`. A child reading a member that depends on the child is a cycle and a planning `Circular dependency`.
- **Rows run only what is read.** Running a whole phase per row would evaluate unread members, which changes `missing_data`, the built contexts and explanations (`RowBinding::Deferred` exists so that `-> count` forces no rules). Hence `RowRead` slices per (template, end). Each slice reproduces the slot-binding state:
  - deferred slots the read touches resolve;
  - other deferred slots bind only when their target is already filled.

  `missing_candidates` reads that state.
- **Per-row arguments are consumer steps.** List-command arguments that read a row (`row_mask != 0`) are cells of the consumer's table, run once per row inside `Rows`. They are not template work; value lists have no template.

### Units

- **Unit resolution is planning-only.** A bare unit inside a list argument binds the row's own unit first. Elsewhere only `uses` imports and the spec's own types supply units. `line.money.gbp` names the import's unit and `lines.money.gbp` the rows'. The builder takes owning types as resolved.
- **Conversion scale rule.** A target unit whose scale resolves in the plan uses that scale. Carried instance factors apply only to units in a row's own coordinates (`conversion_dynamic_factor`).

### Response and post-evaluation work

The response walks read row contexts for every row found in result values, at any depth, and materialize them (`RowBody::Materialize`: every binding and every `slot_scale_targets` entry). This happens after the program ends and includes rows that requested-rules pruning skipped. It becomes a resumable materialize slice per template, with done bits, run through the same interpreter.

## Phases

Each phase ends with `nix develop -c cargo precommit` green. Tests first in every phase.

### Phase 1: lock observable behaviour in tests

Tests against the current evaluator for everything a visiting order or a filled-or-not decides. The cutover is then checked by the suite, not by a second implementation. Add only what the suite does not already assert.

- `missing_data` order across `unless`, `and` / `or`, arithmetic after a veto, nested `uses`, list rows.
- The hash-consing case: `false unless x > 5 or y > 5 then true unless m then x > 5` with `x = 10`, `m` and `y` unbound.
- First veto in source order for `and` / `or` without an absorbing operand.
- "Unreached source is not evaluated" for each kind of skipped branch, including an arithmetic sibling after a definitive veto that would build a row context (visible through `missing_data_options`).
- A key scan that stops on a vetoed row; `count` / `first` / `last` / indexed `find` building no row contexts.
- A forced deferred target's missing keys showing up in `missing_data` (row-log attribution); the set of built row contexts in explanations.
- An `OrderedDispatch` explained with a vetoed source condition.
- Per-row scales: two rows of one list with different dynamic scales, per-row literals before and after a row field (done: `lists/list_evaluate_data.rs`).
- A parent rule read by two children is evaluated once (visible through explain).
- Requested `[r]` vs `[r, s]` vs `[s, r]` give the same `missing_data` and options (done: `branch_aware_missing_data.rs`, `options.rs`).
- Show order and the cycle messages of `sort_show_rules`, `check_binding_reference_cycles` and `topological_sort`.

### Phase 2: separate computation from control in `tree.rs` (pure refactor)

- Extract the per-kind computation into `compute(kind, operands, ctx) -> OperationResult` functions with no frame, inbox, or spawn logic. Sources: `step_cell` (about 660 lines), `step_list_op`, `scale_value`, `settle_stored`, the conversion factor functions.
- The frame machine calls them. No behaviour change.

### Phase 3: program builder

- **Edge emitter.** Turn the `forced_rules` / `template_rule_reads` / `end_rows` walk in `graph.rs` into a node-and-edge emitter keyed by `LocatedKey` plus end. Today `forced_rules` records an edge only when a read lands on the root plan, and collapses the result into `depends_on_rules`. Add edges:
  - each deferred wire to its owner node through `scope(hops)`;
  - scale targets, pins, options rules;
  - each data leaf to its `reference_ends` rule, its `slot_scale_targets` and its binding source;
  - each `SpecMember` to the member node.
- **Builder** (`engine/src/planning/program.rs`).
  - It runs its cycle phase in `validate` (rule-level nodes) and attaches cell segments after normalization.
  - It builds per-template segments with regions and emission points, the root's per-instance ordering, phase splits, and `Rows` / `RowsTree` / `KeyScan` / `Dispatch` / `SelectBody` / `ForceRowScale` steps.
  - It emits an explain guard on the same steps, the settle pass, and the materialize slices.
- **Requested-rules pruning:** per rule, the set of steps it needs (bitset).
- **Planning-side checks** after building:
  - every step's operands are produced earlier in a context visible to it;
  - the order is consistent with `rule_order`.

  Both are `BUG:` panics in planning.
- **Tests:** program shape for the issue 1 specs, the child-reads-dependent-parent cycle, the provider cases in `global_uses.rs`, and an emission-point case for a shared cell.

### Phase 4: cutover (one change)

- New `engine/src/evaluation/program.rs`: the interpreter over the program, using the Phase 2 compute functions.
- Entry points rewired:
  - `Evaluator::evaluate` (pins become `SelectBody` steps);
  - the `ensure_rule_values` callers in `response.rs` (materialize and options walks);
  - `rows::build_row_context`, `tree::ensure_row_rule_value`;
  - `settled_missing_data_for_rule` (its settle becomes the `Settle` step).
- Deleted in the same change: `Frame`, `Kind`, `Scope`, `WalkMode`, `Outcome`, `run`, `layer`, `deferred_owner`, `RowPhase`, `RowBody`, the settle frame, and the guards.
- Per-row storage rules of `finish` move into `Rows` scratch tables and per-row contexts:
  - cells with `row_mask != 0`;
  - unbound data leaves;
  - per-row unscaled literals (one interned cell needs a root value and a per-row value).
- `missing_candidates`, narration, and response row tables keep reading the filled table. Phase 1 failures are fixed in the builder, not in consumers.
- `tree.rs` keeps only computation and becomes `compute.rs`. The termination doc moves to `program.rs` and states Requirement 1.

### Phase 5: measure and release

- **Benchmarks:** back-to-back against a `main` worktree with `cargo benchmarks all`, the logistics ladder, the HTTP bench, and `replan` and load times. Reported, not gated. Regressions are investigated for wasted work against Requirement 4.
- **Fuzzing:** `cargo fuzzing` with the seeds from issue 6. An evaluation hang is no longer possible; a planning hang still is, so the libFuzzer timeout stays. Add `-> options` rules to a fuzz target, since none generates them today.
- **Release gates:** `cargo coverage all --check`, a CHANGELOG entry (Changed: evaluation runs a planned schedule; no language change), and the module docs in `evaluation/mod.rs`.

## Risks

- **Hidden filled-or-not semantics.** Fill state is observable in several places:
  - `missing_candidates` skips a filled member read;
  - `closed_missing` keeps fields whose row context was built;
  - `read_import_key` drops bodies never selected;
  - narration narrates every rule with a value and panics on an unfilled cell.

  Requirement 4 (exact fill set) and Requirement 5 (settled missing data) keep these stable. Phase 1 is the guard, so it is written first.
- **Dynamic bodies.** Every body a pin can select needs its segments and phase split, per (holder instance, body), including global instances under a pinned slot.
- **Plan size.** Segments are shared per template; only the instance ordering grows with instance count. `memory.rs` reports it.
- **The unread-instance missing-data path** (`settled_missing_data_for_unreached_instance`) is not reached by any known spec after the settle fix. It now reads in the owning plan and context. The builder must keep its inputs (static walks over instances never built) or prove it dead.
