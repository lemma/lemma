use crate::compiler::error::Error;
use crate::compiler::parsing::source::Source;

/// The most characters of a name: of a repository, spec, data, rule, unit or import.
pub const MAX_NAME_LENGTH: usize = 256;

/// Maximum magnitude of a written unit exponent, including repeated
/// factors in the same expression (for example `meter^2 * meter^3`). The core has the same bound for
/// the exponents of a dimension.
pub const MAX_UNIT_EXPONENT: i32 = 1024;

/// Validate that a name is not longer than `MAX_NAME_LENGTH`.
/// `kind` is a human-readable noun like "spec", "data", "rule", or "unit".
pub fn check_name_length(name: &str, kind: &str, source: Option<Source>) -> Result<(), Error> {
    let length = name.chars().count();
    if length > MAX_NAME_LENGTH {
        return Err(Error::resource_limit_exceeded(
            format!("max_{kind}_name_length"),
            format!("{MAX_NAME_LENGTH} characters"),
            format!("{length} characters"),
            format!("Shorten the {kind} name to at most {MAX_NAME_LENGTH} characters"),
            source,
        ));
    }
    Ok(())
}

#[derive(Debug, Clone, serde::Serialize, serde::Deserialize)]
pub struct ResourceLimits {
    /// Maximum size of one loaded source text in bytes.
    pub max_source_size_bytes: usize,

    /// Maximum expression nesting depth
    pub max_expression_depth: usize,

    /// Maximum expression nodes per source (parser-level)
    pub max_expression_count: usize,

    /// Maximum number of expression occurrences in one lowered rule.
    pub max_normalized_expression_nodes: usize,

    /// Maximum depth of the spec dependency chain (`uses` imports) from the
    /// root spec. Bounds the depth of the walks in dependency discovery and graph building.
    pub max_spec_dependency_depth: usize,

    /// Maximum number of specs in one dependency DAG (the root spec plus all
    /// transitive dependencies). Bounds per-plan memory and planning work.
    pub max_dag_specs: usize,
}

impl ResourceLimits {
    /// The data format numbers sources, expressions and definitions with 32 bits.
    pub fn representation() -> Self {
        Self {
            max_source_size_bytes: u32::MAX as usize,
            max_expression_depth: u32::MAX as usize,
            max_expression_count: u32::MAX as usize,
            max_normalized_expression_nodes: u32::MAX as usize,
            max_spec_dependency_depth: u32::MAX as usize,
            max_dag_specs: u32::MAX as usize,
        }
    }
}
