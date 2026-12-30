# Rust compiler cleanup plan

Reduce redundant work and simplify the data used to lower Lemma to IR. Keep the language, public APIs, artifact format and observable behavior unchanged. This plan covers Rust code and regression tests only. Lean, extraction, proof tooling and changes to Core are out of scope.

The [code audit](LOWERING-AUDIT.md) records the call sites behind these decisions. Each numbered phase should be independently reviewable. Finish the local changes before deciding whether the larger refactors pay for themselves.

## 1. Establish the baseline

- [x] Run the engine suite on the current working tree. Record existing failures separately. Reuse existing fixtures and add focused tests only where coverage is missing.
- [x] Exercise ordinary compilation, Engine planning and history compilation. Compare each entry point with its own baseline using identical inputs, selections and resource limits. Engine planning performs additional metadata checks.
- [x] For successful cases compare emitted nodes, annotations, source locations and ordering, then check answers, ordered violation sources, requested inputs and explanations. For rejected cases compare the first error, message and span. Include a configured size limit at and just below the accepted size.

## 2. Remove redundant arguments and data

- [x] Remove the always-absent receiver argument from [import_receiver](../src/compiler/lower/units.rs#L2196) and its eight callers. Keep the receiver on the underlying unit lookup for row-relative literals.
- [x] Make [DateViolation](../src/compiler/lower/vetoes.rs#L197) a unit variant. Emit its fixed goal at the IR boundary. Preserve the temporal type, original read and authored messages on other violation forms.

Check imported and row-relative units, date-typed violations and ordered reasons. Start with [dynamic unit scales](../tests/dynamic_measure_unit_scales.rs), [date explanations](../tests/dates_explanation.rs) and [violation inspection](../tests/veto_status_comparison.rs).

## 3. Eliminate repeated work on the same graph

- [x] Build dependencies once when either [row check](../src/compiler/lower.rs#L4564) is active. Pass a borrowed snapshot to both checks. Run sealed rows first, retain the two traversal rules and release the snapshot before graph mutation.
- [x] In [emission](../src/compiler/lower/evidence.rs#L2514), collect shared input membership and Boolean results for reference pruning only when API formats are requested. Keep constant evaluation, fallback checks, range validation and dimension errors active in all modes.

Check neither, either and both row checks active, including competing errors. Compare [sealed bindings](../tests/data_nested_bindings_coverage.rs), [constant errors](../tests/arithmetic_exactness.rs), [shared plans](../tests/shared_plans.rs) and [history demand](../src/compiler/tests/history.rs). Confirm that ordinary compilation still rejects invalid constants and Engine planning still prunes unreachable references.

## 4. Simplify list representation

- [x] Replace `Binder` and `OuterBinder` with one graph form carrying operand and depth. Update construction, dependency traversal, projection widening, row identity, history and emission together. Match depth zero explicitly in [scalar specialization](../src/compiler/lower/demand.rs#L379) and [unit display](../src/compiler/lower/display.rs#L711).
- [x] Separately trace both `AddedItems` constructors and every rewrite before [projection widening](../src/compiler/lower/evidence.rs#L942). Check that value additions always supply at least one item and field additions always supply one application, including after version comparison. If confirmed, enforce nonemptiness at construction with a clear invariant failure and remove the empty fallback. If a valid producer can supply zero items, retain the behavior and add its regression case.

Check local, parent and grandparent references with repeated field names, nested unit selection, cycles and both addition syntaxes. Keep empty input lists and ordinary empty `Items` valid. Use [nested row references](../tests/lists/nested_row_references.rs), [list additions](../tests/lists/list_rows_add.rs) and [list syntax](../tests/lists/list_syntax.rs).

## 5. Reduce version reconstruction if measurements justify it

- [x] Measure calls, declaration clones and catalog copies in [family selection](../src/compiler/resolve.rs#L3682) and [version comparison](../src/compiler/resolve.rs#L3607) using single-version, multi-period and named-row fixtures. Separate discovery from materialization in the measurements.
- [x] If repeated cloning is material, record affected bindings, rows and field pairs once per version during resolution. Construct edited declarations only when comparison runs. Keep reuse local to the same catalog snapshot. Preserve short-circuit lookup order, dependencies on absent names and the second compatibility check.
- [x] Repeat the measurements. Keep the change only if it reduces reconstruction without broadening invalidation or adding a persistent cache. Remove temporary instrumentation.

Check [version drift](../tests/interface_nested_member_drift.rs), [period boundaries](../tests/temporal_slicing.rs) and [catalog edits](../tests/transactional_load_remove.rs). Include adding a previously missing declaration and comparing the resulting plan with a fresh engine.

## Results

The baseline passed all 5,152 engine tests. All four new regressions also passed against the original compiler. The final engine run passed all 5,156 tests with six test workers. Five serialized artifacts matched byte for byte after cleanup, covering two tax instances, changing allowances, named order lines, versioned article prices and tax history. The four ordinary fixtures also produced identical Engine schemas, answers, required inputs and explanations.

Temporary counters measured these operations per ordinary compilation. Engine planning gave the same counts. Discovery includes the separate scan of the edited catalog when comparing periods. The copy counts cover explicit construction of edited declarations, excluding the previous enclosing `Spec` clone.

| Fixture | Discovery calls before / after | Edited declarations before / after | Catalog copies before / after |
| --- | --- | --- | --- |
| Two tax instances | 1 / 1 | 0 / 0 | 0 / 0 |
| Changing allowance and interest | 1 / 1 | 0 / 0 | 0 / 0 |
| Named order lines | 2 / 1 | 2 / 0 | 0 / 0 |
| Named order lines with versioned articles | 4 / 2 | 3 / 1 | 1 / 1 |

Keep the version change. Discovery records binding, row and field positions within a single family resolution. The comparison edits only the affected declarations through `Arc::make_mut`. The catalog copy remains necessary for the independent comparison in this implementation. The counters and snapshot harness were removed.

The value form of `add` produces one item per parsed value or takes the separate append path. The field form always builds one application. No intervening rewrite empties those items. The value constructor now asserts this invariant and projection widening no longer handles an empty addition.

Four regressions cover the [exact scope limit](../src/compiler/tests.rs#L1627), [competing row errors](../src/compiler/tests.rs#L1655), [three binder depths](../tests/lists/qualified_dependencies.rs#L1475) and [loading a missing row declaration followed by a new version](../tests/lists/versioned_instances.rs#L289).

## Scope of follow-up work

Keep three larger changes separate from the initial cleanup. Each needs a demonstrated Rust benefit before implementation.

- **Diagnostics.** If retained expression clones are costly, replace [cast and rounding tree copies](../src/compiler/lower.rs#L3323) with references to existing expression tables through stable source locations or indices. Check nested clauses and identical expressions at different spans against [rounding diagnostics](../tests/measure_math_ops.rs).
- **Declaration identity.** Consider explicit declaration indices only if they simplify ownership across resolution and lowering. Preserve shared identity across instances and distinct identity for synthetic declarations. Never substitute name or structural equality.
- **Presentation.** Move pure formula indexing and style collection out of emission only where doing so removes compiler dependencies. Keep fallible reference and unit checks, generated selectors and clock offsets in the compilation path. Check [selected units](../tests/result_format.rs) and [explanation provenance](../tests/explanation_provenance_oracles.rs).

Keep separate dependency walks with different edge semantics, ordering after graph rewrites, range re-admission, history support and accepted syntax. No whole feature was identified for deletion.

## Completion

Run focused tests after each change. Run the following from the repository root for the baseline and final engine suite, then run the repository checks on the final changes.

```bash
nix develop -c cargo nextest run -p lemma-engine
nix develop -c cargo precommit
```

Record changes kept, conditional changes declined and the evidence for each decision. Resolve regressions without weakening assertions or suppressing warnings. The cleanup is complete when phases 1 through 4 pass, phase 5 has a recorded measurement decision and all observable differences are accounted for.
