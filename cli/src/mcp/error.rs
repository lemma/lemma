/// Expected MCP tool failure. Unexpected engine invariants still panic at the call site.
#[derive(Debug, Clone, PartialEq, Eq)]
pub enum ToolError {
    InvalidArguments(String),
    Diagnostics {
        report: crate::diagnostics::Diagnostics<serde_json::Value>,
        text: String,
    },
}

impl ToolError {
    pub fn invalid_arguments(message: impl Into<String>) -> Self {
        Self::InvalidArguments(message.into())
    }

    pub fn invalid_option(field: &str) -> Self {
        Self::invalid_arguments(crate::evaluation::invalid_option(field).to_string())
    }

    pub fn compilation(failure: crate::workspace::CompilationFailure) -> Self {
        let (report, text) = failure.located();
        Self::Diagnostics { report, text }
    }

    pub fn diagnostics(error: lemma_engine::Error, documents: &[(&str, &str)]) -> Self {
        let (report, text) = crate::workspace::located(&error, documents);
        Self::Diagnostics { report, text }
    }
}

impl std::fmt::Display for ToolError {
    fn fmt(&self, f: &mut std::fmt::Formatter<'_>) -> std::fmt::Result {
        match self {
            Self::InvalidArguments(message) | Self::Diagnostics { text: message, .. } => {
                f.write_str(message)
            }
        }
    }
}

/// Unknown or malformed resource URI.
#[derive(Debug, Clone, PartialEq, Eq)]
pub enum ResourceError {
    UnknownUri(String),
}

impl std::fmt::Display for ResourceError {
    fn fmt(&self, f: &mut std::fmt::Formatter<'_>) -> std::fmt::Result {
        match self {
            Self::UnknownUri(message) => f.write_str(message),
        }
    }
}
