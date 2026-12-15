//! # Lemma Engine
//!
//! **Rules for man and machine**
//!
//! Consumer API: **`load`** → **`specs`** → **`show`** / **`source`** → **`evaluate`**.

#[cfg(test)]
mod tests;

pub mod api;
pub(crate) mod computation;
pub mod documentation;
pub(crate) mod engine;
pub(crate) mod error;
pub(crate) mod evaluation;
pub(crate) mod formatting;
pub(crate) mod limits;
pub(crate) mod literals;
pub(crate) mod parsing;
pub(crate) mod planning;
pub mod quality;
pub(crate) mod registry;
pub mod result_value;
pub(crate) mod spec_set_id;
pub(crate) mod stdlib;
pub(crate) mod string_distance;

#[cfg(not(target_arch = "wasm32"))]
#[path = "../../../../cli/src/deps.rs"]
pub mod deps;

#[cfg(not(target_arch = "wasm32"))]
pub mod mcp;

#[cfg(target_arch = "wasm32")]
pub mod wasm;

pub use api::{
    evaluate_data_value_from_json_value, parse_evaluate_data_object, resolve_evaluate_rules,
    show_document,
};
pub use computation::arithmetic::{
    arithmetic_operation, number_arithmetic, NumberArithmeticFailure, SignatureFactor,
    SignatureIndex,
};
pub use computation::comparison::comparison_operation;
pub use computation::rational::{
    checked_div, checked_mul, decimal_to_rational, rational_new, NumericFailure, RationalInteger,
};
pub use computation::units::convert_unit_operand;
pub use computation::{OperationResult, VetoType};
pub use engine::{
    format_repositories, resolve_effective, Engine, Errors, Repository, SpecDependency,
    SpecVersion, EMBEDDED_STDLIB_REPOSITORY,
};
pub use error::{
    EngineError, EngineErrorSource, Error, ErrorDetails, ErrorKind, RegistryErrorKind,
    RequestErrorKind,
};
pub use evaluation::branch_semantics::{
    condition_outcome, piecewise_decision, BranchOutcome, PiecewiseDecision,
};
pub use evaluation::evaluate_data::{
    attribute_evaluate_data_error, evaluate_data_from_entries, evaluate_data_map_from_entries,
    evaluate_data_null_list_item, parse_data_value, EvaluateData, EvaluateDataValue,
};
pub use evaluation::explanations::{format_explanation, Cause, Explanation, ExplanationNode};
pub use evaluation::response::{Response, RuleResult};
pub use planning::explanation::ExplainedListOp;

#[deprecated(note = "use EvaluateDataValue")]
pub type RunDataValue = EvaluateDataValue;
#[deprecated(note = "use evaluate_data_value_from_json_value")]
pub use api::evaluate_data_value_from_json_value as run_data_value_from_json_value;
#[deprecated(note = "use parse_evaluate_data_object")]
pub use api::parse_evaluate_data_object as parse_run_data_object;
#[deprecated(note = "use resolve_evaluate_rules")]
pub use api::resolve_evaluate_rules as resolve_run_rules;
#[deprecated(note = "use attribute_evaluate_data_error")]
pub use evaluation::evaluate_data::attribute_evaluate_data_error as attribute_run_data_error;
#[deprecated(note = "use evaluate_data_from_entries")]
pub use evaluation::evaluate_data::evaluate_data_from_entries as run_data_from_entries;
#[deprecated(note = "use evaluate_data_map_from_entries")]
pub use evaluation::evaluate_data::evaluate_data_map_from_entries as run_data_map_from_entries;
#[deprecated(note = "use evaluate_data_null_list_item")]
pub use evaluation::evaluate_data::evaluate_data_null_list_item as run_data_null_list_item;
pub use formatting::{format_parse_result, format_source, format_specs};
pub use indexmap::IndexMap;
pub use limits::{
    ResourceLimits, MAX_DATA_NAME_LENGTH, MAX_RULE_NAME_LENGTH, MAX_SPEC_NAME_LENGTH,
};
pub use literals::{DateGranularity, MeasureUnit, MeasureUnits, RatioUnit, RatioUnits, UnitScale};
pub use parsing::ast::{
    ArithmeticComputation, CalendarPeriodUnit, ComparisonComputation, ConversionTypeKind,
    DateCalendarKind, DateRelativeKind, ListPredicateForm, LogicalConnective,
    MathematicalComputation, RangeBound, RoundingMode, VetoExpression,
};
pub use parsing::ast::{DateTimeValue, EffectiveDate};
pub use parsing::source::SourceType;
pub use planning::execution_plan::type_detail_lines;
pub use planning::execution_plan::{
    ExecutableRule, ExecutionPlan, Show, ShowBranch, ShowConversionTarget, ShowData,
    ShowExpression, ShowRule,
};
pub use planning::explanation::{ConversionTraceRole, SerializedConversionTraceStep};
pub use planning::explanation::{ExplainedRule, ExplainedRuleId};
pub use planning::graph::ResolvedSpecTypes;
pub use planning::normalize::{
    ArithmeticTerm, DispatchRegion, LeafKind, NormalForm, NormalFormId, NormalFormKind,
    NormalFormListOp, RowRead,
};
pub use planning::ordered_dispatch::{region_count, region_of_scrutinee, DispatchKey};
pub use planning::semantics::{
    negated_comparison, numbered_row_origin, primitive_number_arc, row_field_input_key,
    BoundValueKind, DataDefinition, DataOrigin, DataPath, KeyField, LemmaType, ListKey,
    ListPredKind, LiteralValue, PathSegment, ReferenceTarget, RowBinding, RowEnd, RowInstance,
    RowOrigin, RulePath, SpecIdentity, SpecInstance, TypeFamily, TypeSpecification, TypedLiteral,
    ValueKind,
};
pub use planning::unit_index::UnitIndex;
pub use result_value::{
    CalendarResult, RangeResult, RowReference, RowResult, RuleResultValue, RuleResultValueFailure,
    SpecResult, SpecRuleResult,
};
pub use spec_set_id::parse_spec_set_id;
pub use stdlib::UNITS_LEMMA;

/// Checked-in JSON Schema for Show, Response, and related wire types
/// (`engine/packages/bindings/schemas/api.v1.json`). Regenerated by `cargo run -p xtask -- schema`.
pub const API_V1_SCHEMA_JSON: &str = include_str!("../schemas/api.v1.json");

/// Exact rational helpers for in-tree integration tests. Not a supported consumer API.
#[doc(hidden)]
pub mod __test_support {
    pub use crate::literals::TimeValue;
    pub use crate::planning::semantics::{
        SemanticDateTime, SemanticTime, SemanticTimezone, TypedLiteral,
    };
    pub use crate::{checked_div, checked_mul, decimal_to_rational, rational_new};

    /// Serializes an [`Error`](crate::Error) as [`EngineError`](crate::EngineError).
    pub fn current_binding_error_json(error: &crate::Error) -> serde_json::Value {
        serde_json::to_value(crate::EngineError::from(error))
            .expect("BUG: EngineError must serialize")
    }

    #[cfg(not(target_arch = "wasm32"))]
    pub use fixture_transport::FixtureTransport;

    #[cfg(not(target_arch = "wasm32"))]
    mod fixture_transport {
        use crate::registry::{Fetch, Header, HttpResponse, HttpTransport, TransportFailure};
        use std::collections::HashMap;
        use std::path::{Path, PathBuf};

        /// Offline [`HttpTransport`] over bundled (or custom) LemmaBase fixture files.
        ///
        /// Panics if asked for a URL that is not a LemmaBase source URL.
        pub struct FixtureTransport {
            fixtures: HashMap<String, String>,
        }

        impl FixtureTransport {
            pub fn new(dir: impl AsRef<Path>) -> Self {
                let dir = dir.as_ref();
                let mut fixtures = HashMap::new();
                collect_fixture_files(dir, dir, &mut fixtures);
                Self { fixtures }
            }

            pub fn bundled() -> Self {
                Self::new(PathBuf::from(env!("CARGO_MANIFEST_DIR")).join("tests/registry_fixtures"))
            }
        }

        impl HttpTransport for FixtureTransport {
            fn get(&self, fetch: &Fetch) -> Result<HttpResponse, TransportFailure> {
                match self.fixtures.get(&fetch.repository) {
                    Some(body) => Ok(HttpResponse {
                        status: 200,
                        headers: Vec::<Header>::new(),
                        body: body.clone(),
                    }),
                    None => Ok(HttpResponse {
                        status: 404,
                        headers: Vec::new(),
                        body: String::new(),
                    }),
                }
            }
        }

        fn read_fixture_dir(dir: &Path) -> std::fs::ReadDir {
            std::fs::read_dir(dir)
                .unwrap_or_else(|e| panic!("BUG: read fixture dir {}: {e}", dir.display()))
        }

        fn collect_fixture_files(dir: &Path, base: &Path, fixtures: &mut HashMap<String, String>) {
            let mut stack = vec![(dir.to_path_buf(), read_fixture_dir(dir))];
            while let Some((current_dir, entries)) = stack.last_mut() {
                let Some(entry) = entries.next() else {
                    stack.pop();
                    continue;
                };
                let entry = entry.unwrap_or_else(|e| {
                    panic!("BUG: fixture dir entry in {}: {e}", current_dir.display())
                });
                let path = entry.path();
                if path.is_dir() {
                    let subdir = read_fixture_dir(&path);
                    stack.push((path, subdir));
                    continue;
                }
                if path.extension().is_none_or(|e| e != "lemma") {
                    continue;
                }
                let relative = path.strip_prefix(base).unwrap_or_else(|_| {
                    panic!("BUG: fixture path not under base: {}", path.display())
                });
                let identifier = relative
                    .with_extension("")
                    .to_string_lossy()
                    .replace('\\', "/");
                let content = std::fs::read_to_string(&path)
                    .unwrap_or_else(|e| panic!("BUG: read fixture {}: {e}", path.display()));
                fixtures.insert(identifier, content);
            }
        }
    }
}

// Tier 1 — language surface (always)
pub use literals::Value as ParsedValue;
pub use parsing::ast::{
    try_parse_type_constraint_command, CommandArg, DataValue, Expression, ExpressionKind,
    InstanceListBody, InstanceListKey, InstanceListRow, LemmaData, ParentType, Span, SpecRef,
    TimezoneValue, TypeConstraintCommand, UsesBindingRhs, WithRhs,
};
pub use parsing::ast::{
    ConversionTarget, ListCommand, ListPredicate, ListWithRows, PrimitiveKind, Reference, UnitArg,
};
pub use parsing::lexer::{can_be_label, Lexer, TokenKind, COMPLETION_KEYWORD_LABELS};
pub use parsing::parser::parse_for_lowering;
pub use parsing::source::Source;
pub use parsing::{parse, ParseResult};
pub use quality::Recommendation;

// Tier 2 — registry resolution (sans-IO; hosts supply HttpTransport)
pub use engine::Context;
pub use parsing::ast::{LemmaRepository, LemmaSpec, RepositoryQualifier};
pub use planning::LemmaSpecSet;
pub use registry::{
    Fetch, Header, HttpResponse, HttpTransport, Install, InstallStep, LemmaBase, Registries,
    Registry, RegistryBundle, RegistryError, RepositoryInstallResult, Resolve, ResolveStep,
    TransportFailure,
};
