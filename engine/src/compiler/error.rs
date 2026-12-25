use crate::compiler::parsing::Source;
use std::fmt;

#[derive(Debug, Clone)]
pub struct ErrorDetails {
    pub message: String,
    pub source: Option<Source>,
    pub suggestion: Option<String>,
}

#[derive(Debug, Clone)]
pub enum Error {
    Parsing(Box<ErrorDetails>),
    ResourceLimitExceeded {
        details: Box<ErrorDetails>,
        limit_name: String,
        limit_value: String,
        actual_value: String,
    },
}

impl Error {
    pub(crate) fn parsing(
        message: impl Into<String>,
        source: Source,
        suggestion: Option<impl Into<String>>,
    ) -> Self {
        Self::Parsing(Box::new(ErrorDetails {
            message: message.into(),
            source: Some(source),
            suggestion: suggestion.map(Into::into),
        }))
    }

    pub(crate) fn resource_limit_exceeded(
        limit_name: impl Into<String>,
        limit_value: impl Into<String>,
        actual_value: impl Into<String>,
        suggestion: impl Into<String>,
        source: Option<Source>,
    ) -> Self {
        let limit_name = limit_name.into();
        let limit_value = limit_value.into();
        let actual_value = actual_value.into();
        Self::ResourceLimitExceeded {
            details: Box::new(ErrorDetails {
                message: format!("{limit_name} (limit: {limit_value}, actual: {actual_value})"),
                source,
                suggestion: Some(suggestion.into()),
            }),
            limit_name,
            limit_value,
            actual_value,
        }
    }

    fn details(&self) -> &ErrorDetails {
        match self {
            Self::Parsing(details) | Self::ResourceLimitExceeded { details, .. } => details,
        }
    }

    pub fn location(&self) -> Option<&Source> {
        self.details().source.as_ref()
    }

    pub fn message(&self) -> &str {
        &self.details().message
    }
}

impl fmt::Display for Error {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        if let Some(source) = self.location() {
            write!(
                f,
                "{}:{}:{}: ",
                source.source_type, source.span.line, source.span.col
            )?;
        }
        f.write_str(self.message())?;
        if let Some(suggestion) = &self.details().suggestion {
            write!(f, " {suggestion}")?;
        }
        Ok(())
    }
}

impl std::error::Error for Error {}

impl serde::Serialize for crate::compiler::Error {
    fn serialize<S: serde::Serializer>(&self, serializer: S) -> Result<S::Ok, S::Error> {
        use serde::ser::SerializeMap;
        let mut map = serializer.serialize_map(None)?;
        let kind = match self {
            Self::Multiple(errors) => {
                map.serialize_entry("errors", errors)?;
                "multiple"
            }
            Self::Parse(error) => {
                if let Some(source) = error.location() {
                    #[derive(serde::Serialize)]
                    struct Location {
                        attribute: String,
                        line: usize,
                        column: usize,
                        start: usize,
                        length: usize,
                    }
                    map.serialize_entry(
                        "source",
                        &Location {
                            attribute: source.source_type.to_string(),
                            line: source.span.line,
                            column: source.span.col,
                            start: source.span.start,
                            length: source.span.end - source.span.start,
                        },
                    )?;
                }
                if let Some(suggestion) = &error.details().suggestion {
                    map.serialize_entry("suggestion", suggestion)?;
                }
                match error.as_ref() {
                    Error::Parsing(_) => "parsing",
                    Error::ResourceLimitExceeded {
                        limit_name,
                        limit_value,
                        actual_value,
                        ..
                    } => {
                        map.serialize_entry("limit_name", limit_name)?;
                        map.serialize_entry("limit_value", limit_value)?;
                        map.serialize_entry("actual_value", actual_value)?;
                        "resource_limit"
                    }
                }
            }
            Self::Registry {
                at,
                repository,
                kind,
                ..
            } => {
                map.serialize_entry("source", at)?;
                map.serialize_entry("repository", repository)?;
                map.serialize_entry("registry_kind", kind)?;
                "registry"
            }
            Self::MissingRepository {
                at,
                repository,
                name,
                ..
            } => {
                if let Some(at) = at {
                    map.serialize_entry("source", at)?;
                }
                map.serialize_entry("repository", repository)?;
                map.serialize_entry("spec", name)?;
                "missing_repository"
            }
            Self::SpecNotFound { repository, name } => {
                map.serialize_entry("request_kind", "spec_not_found")?;
                map.serialize_entry("repository", repository)?;
                map.serialize_entry("spec", name)?;
                "request"
            }
            Self::InvalidPath(path) | Self::UnknownMember { path, .. } => {
                if let Self::UnknownMember { suggestion, .. } = self {
                    map.serialize_entry("suggestion", suggestion)?;
                }
                map.serialize_entry("path", path)?;
                map.serialize_entry("request_kind", "invalid_path")?;
                "request"
            }
            Self::InvalidValue { path, .. } => {
                map.serialize_entry("path", path)?;
                map.serialize_entry("request_kind", "invalid_value")?;
                "request"
            }
            Self::Input(error) => {
                use crate::runtime::RequestError;
                let (reason, index) = match error {
                    RequestError::Selection => ("selection", None),
                    RequestError::IndexOverflow => ("index_overflow", None),
                    RequestError::LayoutOverflow => ("layout_overflow", None),
                    RequestError::AllocationRefused => ("allocation_refused", None),
                    RequestError::InvalidPath(index) => ("invalid_path", Some(index)),
                    RequestError::InvalidValue(index) => ("invalid_value", Some(index)),
                    RequestError::DuplicateKey(index) => ("duplicate_key", Some(index)),
                    RequestError::Intake => ("intake", None),
                    RequestError::MissingRow(path) => {
                        map.serialize_entry("path", path)?;
                        ("missing_row", None)
                    }
                };
                map.serialize_entry("request_kind", reason)?;
                if let Some(index) = index {
                    map.serialize_entry("index", index)?;
                }
                "request"
            }
            Self::DuplicateSpec { first, second } => {
                map.serialize_entry("source", second)?;
                map.serialize_entry("first", first)?;
                "duplicate_spec"
            }
            Self::Source { at, .. } | Self::DependencyGap { at, .. } => {
                map.serialize_entry("source", at)?;
                if let Self::DependencyGap { suggestion, .. } = self {
                    map.serialize_entry("suggestion", suggestion)?;
                }
                "validation"
            }
            Self::Cycle(cycle) => {
                map.serialize_entry("sources", &cycle.sites)?;
                map.serialize_entry("rules", &cycle.rules)?;
                map.serialize_entry("data", &cycle.data)?;
                "cycle"
            }
            Self::Admission(_) => "admission",
        };
        map.serialize_entry("kind", kind)?;
        map.serialize_entry("message", &self.to_string())?;
        map.end()
    }
}
