# Language restoration plan for Lemma 0.12

21 December 2026 · `lemma-core`

Restore the behavior of valid compositions from [0.11.5](https://github.com/lemma/lemma/tree/cca55a762b8ac306bb52c7517d8a32ef8237c2f7) while retaining named globals, reusable temporal programs, explicit calculation time and verified Core execution. The [review](REVIEW_SINCE_0.11.5.md) records the measurements and reproductions. Its failures are the starting point for this plan.

**Only deferred decision.** Whether and how an expression can catch or inspect a violation through `is veto` or `is not veto`. Keep the current rejection and preserve violation propagation and explanations. This deferral does not apply to ordinary guards, explicit violations, dependency analysis or diagnostics.

## Order and ownership

Start with incorrect answers and the serialization crash. Complete work expressible in the compiler, runtime adapter and hosts before adding Core operations. Keep the current [Core plan](PLAN.md) authoritative for Lean, extracted Rust, proof dependencies and verification order. Coordinate shared files with its owner. The [semantics plan](SEMANTICS_RESTORATION_PLAN.md) and [list plan](LIST_RESTORATION_PLAN.md) supply detailed cases. Use the decisions here for remaining language choices.

For each item, first recover the original failing source and inputs, then add a focused regression and a neighboring invalid case. Compare actual values, units, input paths, violations and explanations. Retain the full composition after minimizing a failure. Record any new bug directly in chat with its impact and status. An unexplained rejection or a documented limitation remains open.

## 1. Preserve named instances wherever they become rows

- [x] Reproduce [both silent failures](REVIEW_SINCE_0.11.5.md#1-named-rows-lose-source-data) and the fallback rejection together. Trace the named instance, list template, row application and supplied data through resolution, lowering and request delivery.
- [x] Replace the direct-field restriction in [row argument construction](engine/src/compiler/lower.rs#L838) with one consistent inheritance rule. Follow the resolved source through nested imports, scalar lists and instance lists. Preserve caller scope, instance identity, defaults and dynamic units. Reuse existing arguments and projections. Do not copy evaluated data or construct a parallel runtime.
- [x] Apply explicit source and template bindings once. Reject conflicting writes at planning. A sealed field cannot be changed by a request. For open fields, a row-specific value wins over an inherited source value, which wins over the declaration fallback. An explicit empty list must remain distinct from an absent override. A replacement list must use its own rows. Preserve sibling isolation.
- [x] Trace the private list argument responsible for the fallback rejection. Ensure each generated input has a valid binding or the declaration's intended fallback at every reachable application. Retain [Core list admission](engine/src/core/plan/input_lists.rs) and avoid invented empty defaults.
- [x] Exercise named and inline source rows, appended and rule-built rows, imported and transferred lists, keyed rows and nested numbered bindings. Preserve partial rule-built rows when omitted fields are unused. Keep required fields, key checks, constraints and single assignment enforceable at planning.

**Acceptance**

| Case | Required result |
|---|---|
| Supply `outward.tariff.fee=9` over default 1 | Original and row both return 9. Removing the default changes neither result. |
| Also supply `legs.1.tariff.fee=3` | Original stays 9 and the row returns 3. |
| Supply `m.kinds` containing one quantity of 5 | Direct and list calculations both return 5. Repeat with an empty list and a written default. |
| Named trip contains an open text list | Counting trips returns 1 with or without a written text-list default. |
| Complete historical fare fixture | `fares.2=5` returns 45 with count 3. A later empty request returns 60. Keep the named trip row. |
| A parent passes rates 1 and 2 to a line priced at 5 | Total is 15. The original two-line case totals 90. |
| A named bin contains an explicitly bound item list | Written and appended bins retain the same item and its sealed code. |
| An outer import binds `m.kinds` through a template | Both paths return 5. |
| Numbered row binding | Binding the second price to 7 and supplying the first as 5 gives 12. Show exposes the writable price only. |

[Inheritance regressions](engine/tests/list_restoration.rs#L237) cover both silent failures, value lists, the complete fare fixture, sibling and replacement rows, nested imports, keyed lookup and receiving rates. The parent-supplied rates, bound bin and outer `m.kinds` cases now pass for written and constructed rows. Recursive child lists still use the existing self-list path.

## 2. Preserve row identity through results and serialization

- [x] Reproduce the [payroll crash](REVIEW_SINCE_0.11.5.md#2-json-output-can-abort-after-successful-calculation). Trace the returned row's identity through [instance lookup](engine/src/compiler/api.rs#L588) and [JSON rendering](cli/src/evaluation.rs#L267). Resolve the actual selected declaration for each constructed row. Preserve its version, repository, position and nested references.
- [x] Exercise all 12 historical panic cases. Test a single field, the complete list and the complete response, including repeated references, nested rows and versioned catalogs. Check each row reference points to the correct serialized entry. Keep invariant checks intact.

**Acceptance.** The payroll result returns Ada both through `first_name` and through the first staff row. Full JSON evaluation succeeds. No row or field is silently dropped.

[CLI regressions](cli/tests/integrations/lists.rs#L522) check repeated references, appended rows and a nested row selected on both sides of a version boundary.

## 3. Restore unit and temporal composition

- [x] Apply lexical unit scope consistently. A directly imported spec exposes its own declarations and the units of types it explicitly re-exports. Private transitive imports do not introduce competing bare units. Preserve explicit qualification and reject genuine ambiguity. Restore `50 point as number = 0.5` in the original scope case.
- [x] Resolve row-qualified units against the concrete row in a list operation. Carry configured inputs and scale rules through every binding, preserving the coefficient and unit name when ownership changes. Reject references without a unique row context. Verify the conversion producing 8 and the configured weight producing 1.
- [x] Preserve compatible unit extensions across arithmetic and rule boundaries. Carry the resolved type and display unit through branches, products and sums. Test both import orders. Restore the 5.06 kcal per meter case and the pallet storage calculation. Reject unrelated dimensions and genuinely ambiguous conversions.
- [x] Support named dimensionless derived measures whose physical dimensions cancel. Preserve named scale factors, type distinctions and conversion checks. Restore `kg/kg`, `gram/kilogram` and the 20 scaled_kg example.
- [x] Recover the dynamically dated currency import that rejects a local `5 kg` calculation. Identify the exact rejection before changing lowering. Exercise both version selections, inherited dates, pinned siblings, unused imports, invalid pins and incompatible references. Keep temporal versions in one prepared program and verify saved artifact replay.

**Acceptance.** All [additional composition examples](REVIEW_SINCE_0.11.5.md#3-additional-confirmed-incompatibilities) have positive regressions or an explicit language rule explaining rejection. Unrelated date selection cannot change a local measure. Invalid compositions fail with source locations.

[Unit regressions](engine/tests/unit_declaration_resolution.rs) cover receiving rates, lexical exports, extension arithmetic and unrelated currency versions. [Dimensionless measures](engine/tests/multidim_unit_system.rs) use fixed scale factors, as required for named ratios. Dynamic factors in a cancelled dimension are rejected during planning. [Version identity](engine/tests/type_identity_versions.rs) includes a three-version bridge through shared fixed scales.

## 4. Give the language one calculation clock

- [x] Restore `now` as a first-class date expression. The caller supplies one instant per evaluation. Resolve it once for all nested imports, global instances, versions, list rows and rules. Prefer an existing shared input representation where it preserves these semantics. Never read the system clock inside the evaluator or substitute the version-selection instant.
- [x] Use that clock for bare `now`, `now as time`, `in past`, `in future`, duration windows, standalone relative ranges and calendar predicates. Preserve strict comparisons, inclusive window boundaries, offsets, calendar boundaries and duration-unit checks.
- [x] When a demanded clock is absent, report one caller-visible missing input named `now` through ordinary input semantics. Unread branches require no clock. Align input metadata, query, must, explanations, host request decoding and artifacts.
- [x] Remove `std.now`, local-name lookup and forwarding declarations such as `rule now: std.now`. Reserve the expression name consistently. Diagnose old declarations and request keys with migration guidance. Document how to rename an unrelated business field called `now`. Retain the standard library's units.
- [x] Verify replay on one plan while varying the clock and selection date independently. Include two views of the same instant at different offsets, midnight, leap day and week, month and year boundaries. Cover a missing clock and the same request with the clock supplied.

**Acceptance.** With selection date 2026-01-01 and calculation clock 2024-01-03, `now` returns the supplied clock and `2024-01-02 in past` is true without a local clock declaration. Changing the selection date alone leaves the clock unchanged.

## 5. Finish the syntax and migration decisions

These are the target rules for this plan. Give each retired form a diagnostic and a working replacement. Keep parser, formatter, editor grammar, completions, examples and reference documentation consistent.

| Keep or establish | Retire or replace | Acceptance |
|---|---|---|
| Named `global spec` declarations, ordinary imports and wrappers that expose selected third-party rules | `uses global` | Multiple named globals coexist. Shared inputs retain their identity and local bindings stay local. |
| One `lemma std` library with existing unit names and scales | `lemma units` | `uses units: lemma std` preserves the old local qualifier where needed. Check collisions with existing `std` members. |
| Explicit date-to-time conversion | Implicit subtraction of a time from a date | Converting the example's 03:30 date to time before subtracting 01:00 yields 150 minutes. |
| Require grouping when bare `not` is combined with `and` or `or` ambiguously | Ambiguous bare logical forms | Suggest `not(true) or true` and `not(true or true)`. Preserve their distinct results through formatting. |
| Mathematical prefixes bind before arithmetic | Previous requirement to parenthesize a single mathematical operand before arithmetic | `sqrt 9 + 7` returns 10 and `sqrt(9 + 7)` returns 4. |

[Repository and migration tests](engine/tests/repository_inputs.rs) check the clock across imports, rows and repositories and evaluate formatted replacements. [Runtime replay](engine/tests/wasm/src/lib.rs) checks the same saved payroll artifact on native and WebAssembly hosts. [Migration examples](CHANGELOG.md) cover the retired spellings.

## 6. Complete Core-dependent language features

These items are in scope. Use the existing [Core work](PLAN.md#core-list-restoration) and [list acceptance cases](LIST_RESTORATION_PLAN.md) once each capability is admitted. Add any further proven representation gaps to the same verification process.

- [ ] **Recursive row arguments.** The list owner supplies lazy arguments in its own scope when constructing each child. The child reads only local inputs. Prove descent through finite supplied rows and reject self-dependent bindings. Verify root depth 1, child depth 2 and grandchild depth 3, sibling isolation, missing inputs, overrides and deep trees.
- [ ] **Multiple range keys.** Support exact and range components in arbitrary order. A lookup matches every component. Two rows conflict only when their exact keys agree and their intervals overlap in every range dimension. Preserve indexed zero- and one-range paths. Verify 4 kg and 1 litre costs 6.95 EUR, adjacent boundaries, gaps, mixed keys, three ranges, conversions and supplied rows.
- [ ] **Query and must.** Follow the existing [semantic correction](PLAN.md#3-conditional-dependencies-and-storage-p3p4-theorems-3-and-4) and its proof audit. Cover viable alternatives while excluding explanation-only inputs of unavoidable failures. Preserve complete ordered explanations. Verify `x unless b then y`, `x - x` and both outstanding strict-failure cases. Check clock, inherited inputs and recursive paths against the same definitions.

For each Core change, specify semantics and admission first. Prove determinism, source ordering, work and storage bounds, termination and allocation behavior on 32- and 64-bit targets. Implement Rust and verify correspondence. Remove superseded machinery. Integrate the compiler, runtime and artifacts without adding an alternative evaluator.

## 7. Restore selective evaluation and conditional performance

- [x] Rebuild and retain a reproducible release benchmark from the [review workloads](REVIEW_SINCE_0.11.5.md#4-performance). Separate preparation, repeated evaluation, selected outputs, all outputs and serialization. Check values before timing. Record toolchain, hardware, concurrent load, warm-up, sample counts, median and spread.
- [ ] Follow requested rules from host to execution. Evaluate only the required roots and dependencies for a selected response. Preserve shared work, stable ordering, later on-demand reads and full-response behavior. Verify that requesting an unrelated rule cannot change another rule's value, violations or explanation.
- [x] Profile early matches, late matches and misses across repeated tests of one selector. Recover efficient dispatch where equality and ordering permit it. Preserve last-match priority, repeated literals, missing selectors, lazy branches and violations. Check general conditions separately.
- [x] Investigate slower repeated temporal evaluation and list preparation and evaluation. Measure sizes 100, 1,000 and 5,000. Include repeated dates and fixed dates, list replacement and single-cell overrides. Preserve existing planning and all-results gains.

**Acceptance.** Compare against 0.11.5 and the reviewed snapshot on the same host. Demonstrate that the two large selective and late-match regressions are removed across sizes. Report any remaining regression and its cause. Keep existing scaling thresholds and verification guarantees.

### Measurements on the working tree

Run `nix develop -c cargo bench -p lemma-engine --bench scaling -- language`. The [benchmark](engine/benches/scaling/language.rs) checks both alternating inputs and times preparation, fetching one result, rendering all results and serialization separately. The one-result case measures what the caller pays today. The runtime still evaluates all roots.

Release measurements on the i9-9900K with Nix Rust 1.92.0, concurrent verification and workspace tests. Criterion used a 100 ms warm-up, 200 ms target and 10 samples, extending collection for slow preparations. Values are median microseconds with 95% confidence intervals. The 0.11.5 comparison used 11 batches of 100 evaluations after checking both answers, with min and max in brackets. Contention differs from the original review.

| Case | 100 | 1,000 | 5,000 |
|---|---:|---:|---:|
| Late match, 0.11.5 | 8.4 [5.1, 9.8] | 22.6 [19.4, 24.2] | 84.4 [69.9, 92.4] |
| Late match | 10.8 [10.5, 11.0] | 14.0 [13.4, 14.2] | 17.1 [16.4, 17.5] |
| Early match | 8.1 [7.7, 8.7] | 10.8 [10.7, 11.0] | 12.2 [12.1, 12.3] |
| Miss | 12.7 [12.5, 13.2] | 16.0 [15.0, 17.3] | 20.7 [18.6, 21.3] |
| One independent result, 0.11.5 | 10.6 [9.4, 11.8] | 31 [28, 32] | 133 [122, 176] |
| One independent result | 80 [76, 82] | 841 [768, 934] | 6,294 [5,706, 7,162] |
| Sum written rows | 255 [217, 283] | 2,999 [2,785, 3,103] | 26,443 [22,256, 28,411] |
| Replace list with one row | 12 [11, 12] | 12 [12, 13] | 12 [12, 12] |
| Override one numeric cell and sum | 181 [177, 185] | 2,309 [2,159, 2,381] | 25,127 [20,209, 28,112] |

At 26 versions, fixed-date evaluation took 17.1 µs [16.8, 17.5] and alternating dates took 27.1 µs [26.6, 27.6]. The latter includes parsing the requested date. Preparing 100, 1,000 and 5,000 written rows took 1.0, 9.8 and 75.5 ms. A one-row replacement avoids traversing the original list. A cell override still sums every element. [Guard tests](engine/tests/show_unless_last_wins_pruning.rs) cover priority, missing values and the distinction between the machine trace and authored conditions.

**Open performance work.** [Response construction](engine/src/runtime/mod.rs) calls the checked [Core root evaluator](engine/src/core/eval/mod.rs) before the caller selects any member. The family path also runs every selected member. Changing this requires coordination with the allocation and memo proofs for the checked evaluator. No host-specific evaluator or second program was introduced.

## 8. Close the migration

- [ ] Reconcile the [200 unsuccessful source samples](REVIEW_SINCE_0.11.5.md#5-compatibility-sweep) by cause. Rerun after each syntax migration to expose masked failures. Check successful answers too, including units, defaults, required paths and serialized rows. Track the 17 veto-inspection examples separately without skipping or weakening tests.
- [x] Verify native and WebAssembly execution, direct compilation and runtime-only replay. Exercise the Rust API, CLI, HTTP, MCP, OpenAPI and SDK surfaces that expose changed behavior. Update the changelog and publish migration examples for every intentional break.
- [ ] Run focused tests and then `nix develop -c cargo nextest run --workspace` and `nix develop -c cargo precommit`. Complete the applicable Lean build, axiom checks and independent kernel replay. Record the exact revision and any failing checks.
- [ ] Close each item only with evidence. The review remains a historical record. Keep the final status here, including links to the regression cases, benchmark results and proof records. Only the decision on catching violations remains outside this plan.

### Compatibility and verification on 21 December

The working tree was based on `5ef2af26`. The same extraction rules yielded 2,560 candidates from `cca55a76`. The old CLI produced valid JSON for 1,762 here, one fewer than the historical run. The review did not retain the individual success list, so the two populations cannot be equated. After replacing the old standard import, 1,714 succeeded. Migrating aliases, globals, explicit time conversion and logical grouping brought this to 1,733. No process aborted.

| Remaining rejection | Count | Disposition |
|---|---:|---|
| Inspecting a violation | 17 | Deferred by design |
| Recursive row arguments | 5 | Section 6 |
| Recursive totals through a global or a bound child list | 2 | The projection no longer has the structural child row type needed for descent. Both currently report a cycle. |
| Second range key | 3 | Section 6 |
| Currency converted to mass | 2 | Planning correctly rejects the old results of 5 kg and 91 kg |

The second pass compared successful answers. It supplied the old evaluation instant as the clock in 127 cases. Two former global providers required moving the binding to the consumer, recovering 3 and 0.78 EUR per pack. Two other examples now require an input that 0.11.5 omitted. A unit read through a pinned instance requires the booking date even when the sizes agree. A minimum expressed in a dynamic unit reads its scale even when the bound is zero. Supplying those inputs recovered the expected amounts.

- The original template with three nested bindings now requests `eerste.b.v` and honors its value. No generated argument paths appeared in the rerun.
- All 52 list results retained their lengths. All 47 serialized row references resolved to the expected spec. An appended row now has a structured reference instead of a text description.
- All 1,109 old measure entries were available after the migrations above. Comparing with a tolerance of `10^-22 × max(1, |new|)` found two differences for the same quantity. Ten divided by five seconds now gives 2 Hz or 0.002 kHz. The old result was too small by a factor of 1,000.
- The eight remaining changes in top-level violation status were four amounts with unavailable display scales, an exact large power, a list with missing elements, a decisive `any` and a relative window evaluated at the supplied instant. See [display semantics](engine/tests/result_format.rs) and [input paths](engine/tests/list_restoration.rs). The wider query sets still depend on section 6.
- The latest full workspace run with all features and ignored tests included passed 5,154 of 5,156. Both failures were in [missing_data_exact](engine/tests/missing_data_exact.rs). The two unavoidable-failure cases still include an irrelevant input in query. The [allocation check](engine/tests/eval_allocations.rs) now requires exactly 43 allocations, down from 45. Debug and release each passed 200 measured iterations. After the final row and measure fixes, all 1,061 focused engine tests and all 509 CLI tests passed. Native and WebAssembly replay, formatting and Clippy passed again.
- Precommit passed isolated Core and runtime tests, native and WebAssembly replay, Elixir, VS Code and Zed. The run was stopped at Aeneas generation to avoid writing into the other agent’s active Lean tree. No proof completion is claimed. Rust formatting, Clippy, package listings, npm WebAssembly tests, fixture type checks and cargo-deny were also run separately.
