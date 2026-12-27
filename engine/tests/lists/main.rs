#![cfg(feature = "compiler")]

#[path = "../support/document.rs"]
pub mod document;
#[path = "../support/lists.rs"]
pub mod lists;
#[path = "../support/temporal.rs"]
pub mod temporal;

mod import_list_lookup;
mod import_row_missing_data;
mod list_access;
mod list_bounds;
mod list_commands;
mod list_declarations;
mod list_evaluate_data;
mod list_keys;
mod list_output;
mod list_recursion;
mod list_rows_add;
mod list_syntax;
mod list_temporal;
mod list_worked_examples;
mod mixed_specs;
mod nested_row_references;
mod parent_bindings;
mod qualified_dependencies;
mod row_bound_instances;
mod row_copies;
mod row_path_bindings;
mod rows_take_bindings;
mod rows_take_data;
mod rows_unit_outside_rows;
mod scalar_defaults;
mod uses_data_rule_lists;
mod value_list_cells;
mod versioned_instances;
mod written_values;
