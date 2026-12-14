use crate::parsing::Source;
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
