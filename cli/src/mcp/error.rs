/// Expected MCP tool failure. Unexpected engine invariants still panic at the call site.
#[derive(Debug, Clone, PartialEq, Eq)]
pub enum ToolError {
    InvalidArguments(String),
    NotFound(String),
    Diagnostics(String),
}

impl ToolError {
    pub fn invalid_arguments(message: impl Into<String>) -> Self {
        Self::InvalidArguments(message.into())
    }

    pub fn not_found(message: impl Into<String>) -> Self {
        Self::NotFound(message.into())
    }

    pub fn diagnostics(error: lemma_engine::Error, documents: &[(&str, &str)]) -> Self {
        let errors:Vec<_>=lemma_cli::lsp::diagnostics::diagnostics(error).into_iter().map(|error|{
            let source=error.location.map(|span|{
                let mut value=serde_json::json!({"attribute":span.file,"start":span.start,"end":span.end});
                if let Some((_,text))=documents.iter().find(|(label,_)| *label==span.file){
                    let pos=lemma_cli::lsp::diagnostics::span_to_range(text,span.start,span.end).start;
                    value["line"]=(pos.line+1).into();
                    value["column"]=(pos.character+1).into();
                }
                value
            });
            serde_json::json!({"message":error.message,"source":source})
        }).collect();
        Self::Diagnostics(
            serde_json::to_string_pretty(&errors).expect("BUG: diagnostics must serialize"),
        )
    }
}

impl std::fmt::Display for ToolError {
    fn fmt(&self, f: &mut std::fmt::Formatter<'_>) -> std::fmt::Result {
        match self {
            Self::InvalidArguments(message)
            | Self::NotFound(message)
            | Self::Diagnostics(message) => f.write_str(message),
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
