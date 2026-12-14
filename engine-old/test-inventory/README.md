# Engine test inventory

The [case index](cases.csv) contains **3,207 integration tests in 198 binaries** and **1,073 unit tests** from the Rust package `engine-old`. Each row gives the exact nextest binary and test name, the original source path and the function line. Paths in both CSV files are relative to [engine-old](../). The binary and test name together identify a case.

The [file manifest](files.csv) records byte counts and SHA-256 hashes for the complete integration tree, unit test source files and external integration inputs. Use it to compare the original sources with copies. Keep embedded Lemma programs, generated inputs, invalid examples, expected errors, snapshots and assertions unchanged. A build failure, a rejected input and a failing assertion are different observations. This inventory records no execution results.

## Integration tests

Each binary appears once under its primary subject. The counts include rejection tests, performance checks and implementation-specific assertions. A test that loops over many inputs counts once.

| Primary subject | Binaries | Tests |
|---|---:|---:|
| Lists, rows and keyed lookups | 3 | 511 |
| Dates, calendars and durations | 15 | 334 |
| Selection and temporal versions | 17 | 176 |
| Units, dimensions and ratios | 24 | 483 |
| Arithmetic and precision | 13 | 190 |
| Ranges and endpoints | 7 | 211 |
| Composition, references and imports | 17 | 165 |
| Data, constraints and types | 15 | 258 |
| Evaluation, missing data and vetoes | 18 | 238 |
| Explanations and provenance | 16 | 180 |
| API, schemas and show | 15 | 165 |
| Syntax, formatting and diagnostics | 9 | 105 |
| Planning, cycles and reloads | 10 | 33 |
| Resource limits, allocation and stress | 9 | 71 |
| Scenarios and reproductions | 10 | 87 |
| **Total** | **198** | **3,207** |

### Files needed for an unchanged copy

- [tests/](../tests/) contains 220 Rust files with tests, two binary roots, nine supporting Rust files, 59 fixtures and two READMEs. Preserve the directory structure. [lists/main.rs](../tests/lists/main.rs) registers 490 cases in 19 modules. [logistics/main.rs](../tests/logistics/main.rs) registers 12 cases in five modules and loads its fixture generator and sharing helpers.
- [Explanation fixtures](../tests/fixtures/explain/) include the Lemma inputs and expected text. [API fixtures](../tests/fixtures/api/) include expected JSON. The [registry fixture](../tests/registry_fixtures/) is also used by the library’s test transport.
- [Integration examples](../tests/integration_examples.rs) load 11 files from [the CLI example directory](../../cli/tests/integrations/examples/). [Allocation](../tests/eval_allocations.rs) and [targeted evaluation](../tests/targeted_rule_evaluation.rs) embed the shipping and order pipeline specs. Both benchmark inputs already match the files under [engine/benches/specs](../../engine/benches/specs/) byte for byte.
- [API schema](../tests/api_schema.rs), [fixture coverage](../tests/api_fixture_coverage.rs) and [show](../tests/show_document.rs) read [the schema](../schemas/api.v1.json). Schema checks also invoke the workspace generator. Fixture coverage reads [the TypeScript declarations](../packages/npm/lemma.d.ts).
- The Rust tests use the `lemma` crate name. Five integration files also reference [__test_support](../src/lib.rs). They are `api_format`, `api_schema`, `error_api`, `temporal_api_roundtrip` and `unified_ratio_units`. When running copies, check which implementation the test binary actually calls.

### Integration source index

Numbers in parentheses count test functions in each file.

**Lists, rows and keyed lookups**

[list_key_edit_replan](../tests/list_key_edit_replan.rs) (9), [lists/import_list_lookup](../tests/lists/import_list_lookup.rs) (19), [lists/import_row_missing_data](../tests/lists/import_row_missing_data.rs) (6), [lists/list_access](../tests/lists/list_access.rs) (8), [lists/list_commands](../tests/lists/list_commands.rs) (35), [lists/list_declarations](../tests/lists/list_declarations.rs) (28), [lists/list_evaluate_data](../tests/lists/list_evaluate_data.rs) (50), [lists/list_keys](../tests/lists/list_keys.rs) (46), [lists/list_output](../tests/lists/list_output.rs) (29), [lists/list_recursion](../tests/lists/list_recursion.rs) (50), [lists/list_rows_with](../tests/lists/list_rows_with.rs) (21), [lists/list_syntax](../tests/lists/list_syntax.rs) (28), [lists/list_temporal](../tests/lists/list_temporal.rs) (4), [lists/list_worked_examples](../tests/lists/list_worked_examples.rs) (6), [lists/nested_row_references](../tests/lists/nested_row_references.rs) (11), [lists/qualified_dependencies](../tests/lists/qualified_dependencies.rs) (46), [lists/row_bound_instances](../tests/lists/row_bound_instances.rs) (17), [lists/row_copies](../tests/lists/row_copies.rs) (7), [lists/scalar_with_command](../tests/lists/scalar_with_command.rs) (20), [lists/uses_data_rule_lists](../tests/lists/uses_data_rule_lists.rs) (59), [logistics/external_catalog](../tests/logistics/external_catalog.rs) (3), [logistics/import_template_arc_sharing](../tests/logistics/import_template_arc_sharing.rs) (4), [logistics/list_load_arc_sharing](../tests/logistics/list_load_arc_sharing.rs) (3), [logistics/load_split](../tests/logistics/load_split.rs) (1), [logistics/source_lens](../tests/logistics/source_lens.rs) (1).

**Dates, calendars and durations**

[calendar_duration_split](../tests/calendar_duration_split.rs) (7), [calendar_range](../tests/calendar_range.rs) (11), [date_as_time](../tests/date_as_time.rs) (7), [date_range](../tests/date_range.rs) (74), [datetime_edge_cases](../tests/datetime_edge_cases.rs) (36), [datetime_edge_hunting](../tests/datetime_edge_hunting.rs) (46), [datetime_sugar](../tests/datetime_sugar.rs) (54), [duration_conversion](../tests/duration_conversion.rs) (1), [duration_trait_anonymous](../tests/duration_trait_anonymous.rs) (18), [duration_trait_arithmetic](../tests/duration_trait_arithmetic.rs) (15), [duration_trait_planning](../tests/duration_trait_planning.rs) (12), [duration_trait_precision](../tests/duration_trait_precision.rs) (13), [duration_trait_temporal](../tests/duration_trait_temporal.rs) (20), [time_range](../tests/time_range.rs) (7), [timezone](../tests/timezone.rs) (13).

**Selection and temporal versions**

[dynamic_effective](../tests/dynamic_effective.rs) (24), [import_same_version_two_dates](../tests/import_same_version_two_dates.rs) (1), [interface_nested_member_drift](../tests/interface_nested_member_drift.rs) (1), [same_template_two_instants](../tests/same_template_two_instants.rs) (3), [temporal_api_roundtrip](../tests/temporal_api_roundtrip.rs) (40), [temporal_api_shape](../tests/temporal_api_shape.rs) (9), [temporal_boundary_explosion](../tests/temporal_boundary_explosion.rs) (1), [temporal_cycle_panic](../tests/temporal_cycle_panic.rs) (3), [temporal_interface_deep_slice](../tests/temporal_interface_deep_slice.rs) (1), [temporal_range_references](../tests/temporal_range_references.rs) (8), [temporal_self_uses](../tests/temporal_self_uses.rs) (12), [temporal_slicing](../tests/temporal_slicing.rs) (48), [temporal_timezone_ordering](../tests/temporal_timezone_ordering.rs) (2), [temporal_type_resolver_instant](../tests/temporal_type_resolver_instant.rs) (1), [type_identity_versions](../tests/type_identity_versions.rs) (7), [type_import_temporal](../tests/type_import_temporal.rs) (7), [wasm_effective](../tests/wasm_effective.rs) (8).

**Units, dimensions and ratios**

[cross_spec_unit_index](../tests/cross_spec_unit_index.rs) (3), [decomposition_binding_alias_collision](../tests/decomposition_binding_alias_collision.rs) (1), [decomposition_promotion_collision](../tests/decomposition_promotion_collision.rs) (1), [dynamic_measure_unit_scales](../tests/dynamic_measure_unit_scales.rs) (110), [family_unit_result_maps](../tests/family_unit_result_maps.rs) (7), [measure_duration_arithmetic_types](../tests/measure_duration_arithmetic_types.rs) (21), [measure_math_ops](../tests/measure_math_ops.rs) (19), [measure_number_refactoring](../tests/measure_number_refactoring.rs) (11), [measure_unit_conversion](../tests/measure_unit_conversion.rs) (39), [measure_unit_resolution](../tests/measure_unit_resolution.rs) (12), [multidim_unit_system](../tests/multidim_unit_system.rs) (34), [qualified_units](../tests/qualified_units.rs) (20), [ratio_complement_idiom](../tests/ratio_complement_idiom.rs) (19), [ratio_quantity_units](../tests/ratio_quantity_units.rs) (8), [ratio_runtime_input](../tests/ratio_runtime_input.rs) (31), [ratio_type_constraints](../tests/ratio_type_constraints.rs) (10), [scale_target_dependency_edges](../tests/scale_target_dependency_edges.rs) (3), [stdlib_lemma_units](../tests/stdlib_lemma_units.rs) (17), [symbolic_unit_arithmetic](../tests/symbolic_unit_arithmetic.rs) (47), [unified_ratio_units](../tests/unified_ratio_units.rs) (28), [unit_exponent_limit](../tests/unit_exponent_limit.rs) (6), [unit_path_import_scope](../tests/unit_path_import_scope.rs) (5), [unit_percentage_operations](../tests/unit_percentage_operations.rs) (5), [uses_lemma_compound_unit_planning](../tests/uses_lemma_compound_unit_planning.rs) (26).

**Arithmetic and precision**

[arithmetic_exactness](../tests/arithmetic_exactness.rs) (15), [arithmetic_type_combinations](../tests/arithmetic_type_combinations.rs) (86), [decimal_precision_boundary](../tests/decimal_precision_boundary.rs) (7), [decimal_storage_pipeline](../tests/decimal_storage_pipeline.rs) (6), [decimal_value_limit](../tests/decimal_value_limit.rs) (4), [delivery_decimals_rule_result_value](../tests/delivery_decimals_rule_result_value.rs) (1), [exact_integer_rounding](../tests/exact_integer_rounding.rs) (14), [math_ops](../tests/math_ops.rs) (14), [modulo_and_literal_is](../tests/modulo_and_literal_is.rs) (10), [modulo_power](../tests/modulo_power.rs) (8), [rational_bigint](../tests/rational_bigint.rs) (1), [step_rounding](../tests/step_rounding.rs) (21), [transitive_normalization](../tests/transitive_normalization.rs) (3).

**Ranges and endpoints**

[range_bound_constraints](../tests/range_bound_constraints.rs) (32), [range_bounds](../tests/range_bounds.rs) (12), [range_endpoint_typing](../tests/range_endpoint_typing.rs) (55), [range_generic](../tests/range_generic.rs) (62), [range_semantics_table](../tests/range_semantics_table.rs) (13), [range_span_unit_conversion](../tests/range_span_unit_conversion.rs) (32), [range_unit_ban](../tests/range_unit_ban.rs) (5).

**Composition, references and imports**

[bound_reference_slot_reads](../tests/bound_reference_slot_reads.rs) (12), [cross_spec_references](../tests/cross_spec_references.rs) (15), [embedded_stdlib_visibility](../tests/embedded_stdlib_visibility.rs) (4), [global_uses](../tests/global_uses.rs) (37), [import_typo_hints](../tests/import_typo_hints.rs) (1), [inline_type_imports](../tests/inline_type_imports.rs) (2), [missing_repository_row_interface_validation](../tests/missing_repository_row_interface_validation.rs) (1), [nested_spec_references](../tests/nested_spec_references.rs) (12), [pinned_import_binding_walk](../tests/pinned_import_binding_walk.rs) (4), [repo_keyword](../tests/repo_keyword.rs) (18), [rule_reference_scopes](../tests/rule_reference_scopes.rs) (1), [rule_target_constraint_cache](../tests/rule_target_constraint_cache.rs) (2), [spec_name_repository_plan_collision](../tests/spec_name_repository_plan_collision.rs) (1), [spec_reference_scenarios](../tests/spec_reference_scenarios.rs) (8), [spec_valued_rules](../tests/spec_valued_rules.rs) (26), [unqualified_imported_type](../tests/unqualified_imported_type.rs) (17), [uses_alias_named_like_a_spec](../tests/uses_alias_named_like_a_spec.rs) (4).

**Data, constraints and types**

[data_binding_type_validation](../tests/data_binding_type_validation.rs) (14), [data_bindings_type_mismatch](../tests/data_bindings_type_mismatch.rs) (9), [data_literals_coverage](../tests/data_literals_coverage.rs) (38), [data_nested_bindings_coverage](../tests/data_nested_bindings_coverage.rs) (14), [data_references](../tests/data_references.rs) (16), [data_type_declarations_coverage](../tests/data_type_declarations_coverage.rs) (48), [data_with_values_contract](../tests/data_with_values_contract.rs) (21), [evaluate_data_nested_shape](../tests/evaluate_data_nested_shape.rs) (5), [evaluate_data_show_contract](../tests/evaluate_data_show_contract.rs) (2), [options](../tests/options.rs) (57), [type_aware_arithmetic](../tests/type_aware_arithmetic.rs) (7), [type_definitions](../tests/type_definitions.rs) (12), [typed_values](../tests/typed_values.rs) (4), [unless_branch_value_types](../tests/unless_branch_value_types.rs) (6), [validator_type_checking](../tests/validator_type_checking.rs) (5).

**Evaluation, missing data and vetoes**

[branch_aware_missing_data](../tests/branch_aware_missing_data.rs) (9), [equal_operator](../tests/equal_operator.rs) (4), [missing_data_propagation](../tests/missing_data_propagation.rs) (5), [normalization_strict_semantics](../tests/normalization_strict_semantics.rs) (11), [or_operator](../tests/or_operator.rs) (22), [ordered_dispatch](../tests/ordered_dispatch.rs) (27), [overlay_veto_as_value](../tests/overlay_veto_as_value.rs) (9), [per_rule_missing_data](../tests/per_rule_missing_data.rs) (60), [prefilled_values_do_not_skip_branches](../tests/prefilled_values_do_not_skip_branches.rs) (5), [required_data_names_nested_spec](../tests/required_data_names_nested_spec.rs) (2), [response_data](../tests/response_data.rs) (10), [rule_ref_schedule](../tests/rule_ref_schedule.rs) (9), [runtime_bad_input_veto](../tests/runtime_bad_input_veto.rs) (8), [schedule_observable](../tests/schedule_observable.rs) (9), [targeted_rule_evaluation](../tests/targeted_rule_evaluation.rs) (9), [tree_evaluator](../tests/tree_evaluator.rs) (10), [veto](../tests/veto.rs) (20), [veto_status_comparison](../tests/veto_status_comparison.rs) (9).

**Explanations and provenance**

[contractor_invoice_explanation](../tests/contractor_invoice_explanation.rs) (3), [dates_explanation](../tests/dates_explanation.rs) (4), [deferred_row_field_explanation](../tests/deferred_row_field_explanation.rs) (2), [explanation_complete_narration](../tests/explanation_complete_narration.rs) (38), [explanation_conjunctive_nest](../tests/explanation_conjunctive_nest.rs) (1), [explanation_e2e](../tests/explanation_e2e.rs) (10), [explanation_format](../tests/explanation_format.rs) (41), [explanation_formula_parentheses](../tests/explanation_formula_parentheses.rs) (26), [explanation_matches_format](../tests/explanation_matches_format.rs) (10), [explanation_parity](../tests/explanation_parity.rs) (5), [explanation_provenance_oracles](../tests/explanation_provenance_oracles.rs) (7), [explanation_shared_rules](../tests/explanation_shared_rules.rs) (6), [gaps_explanation](../tests/gaps_explanation.rs) (6), [lists_explanation](../tests/lists_explanation.rs) (9), [shipping_explanation](../tests/shipping_explanation.rs) (4), [stress_explanation](../tests/stress_explanation.rs) (8).

**API, schemas and show**

[api_fixture_coverage](../tests/api_fixture_coverage.rs) (4), [api_format](../tests/api_format.rs) (49), [api_ordering](../tests/api_ordering.rs) (7), [api_schema](../tests/api_schema.rs) (8), [error_api](../tests/error_api.rs) (8), [show_document](../tests/show_document.rs) (17), [show_only_rule_used_data](../tests/show_only_rule_used_data.rs) (8), [show_path_identity](../tests/show_path_identity.rs) (6), [show_row_needed_by_rules](../tests/show_row_needed_by_rules.rs) (6), [show_rule_graph](../tests/show_rule_graph.rs) (13), [show_suggestion_distinction](../tests/show_suggestion_distinction.rs) (8), [show_uncommittable_bounds](../tests/show_uncommittable_bounds.rs) (9), [show_unit_constraints](../tests/show_unit_constraints.rs) (12), [show_unless_last_wins_pruning](../tests/show_unless_last_wins_pruning.rs) (3), [show_with_bindings](../tests/show_with_bindings.rs) (7).

**Syntax, formatting and diagnostics**

[accept_reject_removed](../tests/accept_reject_removed.rs) (3), [case_insensitive_identifiers](../tests/case_insensitive_identifiers.rs) (5), [error_messages](../tests/error_messages.rs) (25), [expression_syntax](../tests/expression_syntax.rs) (8), [fill_command](../tests/fill_command.rs) (6), [format_weather_clothing_integration](../tests/format_weather_clothing_integration.rs) (2), [formatter](../tests/formatter.rs) (50), [meta_fields](../tests/meta_fields.rs) (4), [semantic_validation](../tests/semantic_validation.rs) (2).

**Planning, cycles and reloads**

[cycles_through_key_scans](../tests/cycles_through_key_scans.rs) (8), [cycles_through_reference_data](../tests/cycles_through_reference_data.rs) (4), [cycles_through_reference_slots](../tests/cycles_through_reference_slots.rs) (3), [cycles_through_row_rule_scales](../tests/cycles_through_row_rule_scales.rs) (5), [cycles_through_rule_rows](../tests/cycles_through_rule_rows.rs) (2), [errored_plan_not_served](../tests/errored_plan_not_served.rs) (1), [incremental_equivalence](../tests/incremental_equivalence.rs) (1), [load_batch_wasm_planning_parity](../tests/load_batch_wasm_planning_parity.rs) (3), [plan_determinism](../tests/plan_determinism.rs) (2), [transactional_load_remove](../tests/transactional_load_remove.rs) (4).

**Resource limits, allocation and stress**

[deep_evaluate_data_stack](../tests/deep_evaluate_data_stack.rs) (2), [eval_allocations](../tests/eval_allocations.rs) (1), [expression_chain_depth](../tests/expression_chain_depth.rs) (16), [fuzz_api_surface](../tests/fuzz_api_surface.rs) (13), [large_unless_chain](../tests/large_unless_chain.rs) (2), [linear_rule_chain_stack](../tests/linear_rule_chain_stack.rs) (8), [load_scaling](../tests/load_scaling.rs) (5), [replan_memory](../tests/replan_memory.rs) (1), [resource_limits_test](../tests/resource_limits_test.rs) (23).

**Scenarios and reproductions**

[coffee_order](../tests/coffee_order.rs) (4), [food_production_sales](../tests/food_production_sales.rs) (17), [integration_comprehensive](../tests/integration_comprehensive.rs) (6), [integration_examples](../tests/integration_examples.rs) (5), [main_calc_integration](../tests/main_calc_integration.rs) (1), [realworld_bug_hunt](../tests/realworld_bug_hunt.rs) (16), [realworld_edge_cases](../tests/realworld_edge_cases.rs) (18), [realworld_scenarios](../tests/realworld_scenarios.rs) (17), [repro_finance_dual_slice_registry_uses](../tests/repro_finance_dual_slice_registry_uses.rs) (1), [repro_named_types_panic](../tests/repro_named_types_panic.rs) (2).

## Unit tests

The 59 source files below contain tests alongside implementation code or within private modules. Their entries in the case index identify the original module paths. Copying an entire production source file would also copy its implementation.

| Source | Tests |
|---|---:|
| [src/api/evaluate_data_json.rs](../src/api/evaluate_data_json.rs) | 12 |
| [src/api/show.rs](../src/api/show.rs) | 8 |
| [src/api/types.rs](../src/api/types.rs) | 3 |
| [src/computation/arithmetic.rs](../src/computation/arithmetic.rs) | 10 |
| [src/computation/bigint/alloc.rs](../src/computation/bigint/alloc.rs) | 3 |
| [src/computation/bigint/biguint.rs](../src/computation/bigint/biguint.rs) | 11 |
| [src/computation/bigint/signed.rs](../src/computation/bigint/signed.rs) | 3 |
| [src/computation/comparison.rs](../src/computation/comparison.rs) | 1 |
| [src/computation/datetime.rs](../src/computation/datetime.rs) | 44 |
| [src/computation/decimal_math.rs](../src/computation/decimal_math.rs) | 18 |
| [src/computation/measure_math.rs](../src/computation/measure_math.rs) | 6 |
| [src/computation/operation_result.rs](../src/computation/operation_result.rs) | 1 |
| [src/computation/range.rs](../src/computation/range.rs) | 3 |
| [src/computation/rational.rs](../src/computation/rational.rs) | 47 |
| [src/computation/units.rs](../src/computation/units.rs) | 1 |
| [src/deps.rs](../src/deps.rs) | 3 |
| [src/documentation/mod.rs](../src/documentation/mod.rs) | 3 |
| [src/engine.rs](../src/engine.rs) | 56 |
| [src/error.rs](../src/error.rs) | 5 |
| [src/evaluation/branch_semantics.rs](../src/evaluation/branch_semantics.rs) | 6 |
| [src/evaluation/conversion_trace.rs](../src/evaluation/conversion_trace.rs) | 4 |
| [src/evaluation/evaluate_data.rs](../src/evaluation/evaluate_data.rs) | 22 |
| [src/evaluation/mod.rs](../src/evaluation/mod.rs) | 10 |
| [src/evaluation/narration.rs](../src/evaluation/narration.rs) | 2 |
| [src/evaluation/response.rs](../src/evaluation/response.rs) | 15 |
| [src/formatting/expression.rs](../src/formatting/expression.rs) | 17 |
| [src/formatting/mod.rs](../src/formatting/mod.rs) | 43 |
| [src/limits.rs](../src/limits.rs) | 7 |
| [src/literals.rs](../src/literals.rs) | 6 |
| [src/mcp/tools.rs](../src/mcp/tools.rs) | 13 |
| [src/parsing/arena.rs](../src/parsing/arena.rs) | 4 |
| [src/parsing/ast.rs](../src/parsing/ast.rs) | 29 |
| [src/parsing/lexer.rs](../src/parsing/lexer.rs) | 38 |
| [src/parsing/mod.rs](../src/parsing/mod.rs) | 116 |
| [src/parsing/source.rs](../src/parsing/source.rs) | 8 |
| [src/planning/discovery.rs](../src/planning/discovery.rs) | 20 |
| [src/planning/execution_plan.rs](../src/planning/execution_plan.rs) | 31 |
| [src/planning/graph.rs](../src/planning/graph.rs) | 38 |
| [src/planning/instance_list.rs](../src/planning/instance_list.rs) | 2 |
| [src/planning/mod.rs](../src/planning/mod.rs) | 39 |
| [src/planning/normalize.rs](../src/planning/normalize.rs) | 61 |
| [src/planning/ordered_dispatch.rs](../src/planning/ordered_dispatch.rs) | 14 |
| [src/planning/semantics.rs](../src/planning/semantics.rs) | 68 |
| [src/planning/spec_set.rs](../src/planning/spec_set.rs) | 5 |
| [src/planning/types.rs](../src/planning/types.rs) | 50 |
| [src/planning/typing.rs](../src/planning/typing.rs) | 13 |
| [src/planning/unit_family.rs](../src/planning/unit_family.rs) | 2 |
| [src/planning/unit_index.rs](../src/planning/unit_index.rs) | 16 |
| [src/quality.rs](../src/quality.rs) | 33 |
| [src/registry.rs](../src/registry.rs) | 29 |
| [src/spec_set_id.rs](../src/spec_set_id.rs) | 5 |
| [src/string_distance.rs](../src/string_distance.rs) | 2 |
| [src/tests/ast.rs](../src/tests/ast.rs) | 17 |
| [src/tests/data_bindings.rs](../src/tests/data_bindings.rs) | 5 |
| [src/tests/engine.rs](../src/tests/engine.rs) | 4 |
| [src/tests/error.rs](../src/tests/error.rs) | 1 |
| [src/tests/planning.rs](../src/tests/planning.rs) | 17 |
| [src/tests/serializers.rs](../src/tests/serializers.rs) | 2 |
| [src/tests/transitive_normalization_plan_shape.rs](../src/tests/transitive_normalization_plan_shape.rs) | 21 |
| **Total** | **1,073** |

## Discovery

From the workspace root inside the Nix development shell, the following commands list the native Rust cases without executing test bodies.

```sh
cargo nextest list --locked --offline -p engine-old --message-format json
cargo nextest list --locked --offline -p engine-old --all-features --message-format json
```

The default build registers 4,280 cases and marks none ignored. The all-features build registers 4,279. Only [shipping_evaluate_allocation_count](../tests/eval_allocations.rs#L69) requires the default build because call graph instrumentation allocates memory. The case index includes both configurations. Each entry matches a distinct Rust test declaration.

The scope is the native Rust engine package. Separate CLI, LSP, language binding, benchmark and fuzz targets are outside this count.
