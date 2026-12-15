# Binding integration tests

These cases exercise the private Rust package used by the language bindings. See the [workspace instructions](../README.md) for the test command. Shared helpers live in [support](support).

## Catalog by subsystem

### Evaluation, veto, missing data

| File | Focus |
|------|--------|
| `veto.rs` | Veto propagation, unless interaction |
| `missing_data_propagation.rs` | Missing data through rules |
| `branch_aware_missing_data.rs` | Per-rule `missing_data` and missing-data veto propagation |
| `per_rule_missing_data.rs` | Per-rule `missing_data` contract matrix: overlays, requested rules, unless pruning, And Propagate, Product/Comparison sibling walks, short-circuit release |
| `linear_rule_chain_stack.rs` | Linear rule-chain stack safety (tip-only eval depth; load NF depth) |
| `load_scaling.rs` | Deep/wide/unless load wall-clock bounds; wide show transitive needed_by pin |
| `rule_ref_schedule.rs` | Requested-rule missing_data through unless and rule references (And left, Piecewise condition); cross-spec requested evaluation |
| `eval_allocations.rs` | `SHIPPING_EVAL_ALLOCATIONS` pin: allocations per `Engine::evaluate` on the shipping fixture; compiled only without the `call-graph-check` feature |

### Temporal versioning & planning

| File | Focus |
|------|--------|
| `temporal_slicing.rs` | Multi-slice execution plans |
| `temporal_range_references.rs` | Range refs across versions |
| `temporal_type_resolver_instant.rs` | Parent type resolution at slice instant |
| `temporal_timezone_ordering.rs` | TZ ordering across slices |
| `temporal_interface_deep_slice.rs` | Deep temporal interface |
| `temporal_boundary_explosion.rs` | Boundary cases |
| `temporal_cycle_panic.rs` | Invalid temporal cycles |
| `spec_reference_scenarios.rs` | Composability contracts (unpinned/pinned `uses`, coverage, self-ref, `with`; see [composing_specs.md](../../../../cli/documentation/learn/composing_specs.md)) |
| `temporal_self_uses.rs` | Cross-temporal same-name `uses` (implicit or explicit alias) |
| `type_import_temporal.rs` | Type-only deps + temporal versions |
| `spec_name_repository_plan_collision.rs` | Cross-repo spec name collision (regression) |
| `uses_lemma_compound_unit_planning.rs` | Compound units via `uses lemma units` |
| `validator_type_checking.rs` | Type validation at plan time |
| `semantic_validation.rs` | Semantic checks |
| `duration_trait_planning.rs` | Duration trait planning |

### Datetime, duration, calendar

| File | Focus |
|------|--------|
| `datetime_sugar.rs` | `now`, `in past`, calendar sugar |
| `datetime_edge_cases.rs` | Date/time edge cases |
| `datetime_edge_hunting.rs` | Adversarial datetime scenarios |
| `timezone.rs` | Timezone parsing/eval |
| `date_range.rs` | Date ranges |
| `calendar_duration_split.rs` | Calendar vs duration split |
| `duration_trait_anonymous.rs` | Anonymous duration types |
| `duration_trait_arithmetic.rs` | Duration arithmetic |
| `duration_trait_temporal.rs` | Duration + temporal |
| `duration_trait_precision.rs` | Duration precision |

### Arithmetic, units, quantities, ratios

| File | Focus |
|------|--------|
| `arithmetic_exactness.rs` | Division planning/runtime behavior; measure wage integration |
| `arithmetic_type_combinations.rs` | Typed arithmetic matrix |
| `math_ops.rs` | Math operators |
| `modulo_power.rs` | `%` and power |
| `equal_operator.rs` | Equality |
| `type_aware_arithmetic.rs` | Type-aware ops |
| `measure_unit_conversion.rs` | Unit conversion + validation bounds |
| `measure_number_refactoring.rs` | Measure/number interactions |
| `measure_duration_arithmetic_types.rs` | Measure + duration types |
| `unified_ratio_units.rs` | Ratio vs measure units |
| `ratio_runtime_input.rs` | Runtime ratio input grammar |
| `multidim_unit_system.rs` | Multi-dimensional units |
| `unit_percentage_operations.rs` | Percentage on units |
| `decimal_storage_pipeline.rs` | Decimal storage in results/JSON |

### Data, bindings, literals, show

| File | Focus |
|------|--------|
| `data_literals_coverage.rs` | Inline literal RHS on data |
| `data_binding_type_validation.rs` | Binding type checks |
| `data_type_declarations_coverage.rs` | Type declarations on data |
| `data_nested_bindings_coverage.rs` | Nested bindings |
| `data_references.rs` | Cross-data references |
| `data_with_values_contract.rs` | Evaluation data contract |
| `typed_values.rs` | Typed value handling |
| `show_suggestion_distinction.rs` | Show vs suggestions (`-> suggest` never commits) |
| `show_only_rule_used_data.rs` | Show lists declared data; needed_by_rules marks intake vs reuse |
| `show_rule_graph.rs` | Show.rules is ShowRule: branches, depends_on_rules, rule-target with-binding |
| `show_with_bindings.rs` | Show + `with` / value bindings |
| `show_unless_last_wins_pruning.rs` | Show after static unless collapse |
| `show_unit_constraints.rs` | Show unit / suggest magnitudes |
| `show_uncommittable_bounds.rs` | Show bounds that cannot commit |
| `accept_reject_removed.rs` | `accept` / `reject` keywords removed |
| `fill_command.rs` | `-> fill` is an unknown command |
| `overlay_veto_as_value.rs` | Evaluation data veto as value |
| `meta_fields.rs` | Meta fields on specs |

### Explanation / NormalForm eval

| File | Focus |
|------|--------|
| `explanation_e2e.rs` | Explanation / operation traces |
| `explanation_format.rs` | Explanation formatting + JSON |
| `explanation_parity.rs` | Explain true/false value parity |
| `explanation_complete_narration.rs` | Piecewise / algebra / conversion explanation contracts |
| `explanation_provenance_oracles.rs` | Origin / rule-ref explanation oracles |
| `tree_evaluator.rs` | NormalForm tree evaluator |
| `normalization_strict_semantics.rs` | Normalize contracts |
| `transitive_normalization.rs` | Cross-rule sharing / fold contracts |

### Spec graph, imports, references

| File | Focus |
|------|--------|
| `nested_spec_references.rs` | Nested `uses` / refs |
| `cross_spec_references.rs` | Cross-spec refs |
| `inline_type_imports.rs` | Inline type imports |
| `type_definitions.rs` | User type definitions |
| `required_data_names_nested_spec.rs` | Required data in nested specs |
| `repo_keyword.rs` | `repo` keyword |

### Parsing, syntax, errors

| File | Focus |
|------|--------|
| `expression_syntax.rs` | Expression grammar |
| `error_messages.rs` | Error text/locations |

### Lists (red until language lands)

| File | Focus |
|------|--------|
| `lists/list_syntax.rs` | Commas, digit comma removal, options, field-pair lookahead, `(expr).field`, reserved keywords |
| `lists/scalar_with_command.rs` | Scalar `-> with` (replaces `fill`); standalone `with` rejected |
| `lists/list_declarations.rs` | Value and instance lists, empty default, type positions, query commands rejected on data |
| `lists/list_rows_with.rs` | Inline/dotted/named rows, append, key collision |
| `lists/list_keys.rs` | Field/range/composite/numbered keys, coverage, temporal interface |
| `lists/list_access.rs` | `find`/`first`/`last`, row dot, unless branch typing |
| `lists/list_commands.rs` | Aggregations, precedence, empty/veto semantics, `top`/`sort`, name clash |
| `lists/list_run_data.rs` | Whole-list replace, shape request Errors, limits, `Literal` |
| `lists/list_temporal.rs` | Pinned vs unpinned row spec bodies |
| `lists/list_recursion.rs` | Self-lists: bicycle, offer, shift, planning Errors |
| `lists/list_worked_examples.rs` | Design worked examples verbatim |
| `lists/list_output.rs` | Row-number paths, list/row result arms, Show `value` |

### Formatting

| File | Focus |
|------|--------|
| `formatter.rs` | Formatter behavior |
| `format_weather_clothing_integration.rs` | Formatter integration example |

### End-to-end / examples

| File | Focus |
|------|--------|
| `integration_comprehensive.rs` | Broad integration scenarios |
| `integration_examples.rs` | CLI example `.lemma` files |
| `coffee_order.rs` | Coffee order example |

### Registry, WASM, limits

| File | Focus |
|------|--------|
| `load_batch_wasm_planning_parity.rs` | npm (WASM binding) vs native planning parity for batch loads |
| `repro_finance_dual_slice_registry_uses.rs` | Registry + dual slice |
| `resource_limits_test.rs` | Resource limits |

### Fuzz smoke

| File | Focus |
|------|--------|
| `duration_conversion.rs` | `uses lemma units` duration unit conversion |
| `fuzz_api_surface.rs` | Fuzz-related API smoke |

### Repro / regression guards

| File | Focus |
|------|--------|
| `repro_named_types_panic.rs` | Named types panic |
| `repro_finance_dual_slice_registry_uses.rs` | Finance/registry slice |
