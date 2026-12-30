//! Structured compiler errors shared by source editors, services and terminal clients.
use super::{resolve::span, Error, ParseError, RegistryErrorKind, Span};
use crate::runtime::{LoadError, RequestError};
use serde::Serialize;

/// A single problem. All spans are zero-based, half-open UTF-8 byte ranges
/// in the original document. Messages exclude location prefixes and help.
#[derive(Clone, Debug, PartialEq, Eq, Hash, Serialize)]
#[non_exhaustive]
pub struct Diagnostic {
    #[serde(flatten)]
    pub kind: DiagnosticKind,
    pub message: String,
    pub source: Option<Span>,
    pub label: Option<String>,
    pub related: Vec<RelatedLocation>,
    pub help: Option<String>,
    /// Independent candidate replacements, in preference order.
    pub suggestions: Vec<SourceEdit>,
}

/// A stable JSON `code` paired with its typed `details`, when available.
#[derive(Clone, Debug, PartialEq, Eq, Hash, Serialize)]
#[serde(tag = "code", content = "details", rename_all = "snake_case")]
#[non_exhaustive]
pub enum DiagnosticKind {
    Parsing,
    ResourceLimit {
        limit_name: String,
        limit_value: String,
        actual_value: String,
    },
    Registry {
        book: String,
        registry_kind: RegistryErrorKind,
    },
    MissingBook {
        book: String,
        spec: String,
    },
    UnknownSpec {
        book: Option<String>,
        spec: String,
    },
    InvalidArgument {
        path: Option<String>,
    },
    InvalidRequest {
        request_kind: &'static str,
        index: Option<usize>,
        path: Option<String>,
    },
    UnknownRule {
        path: String,
        suggestion: Option<String>,
    },
    UnknownInput {
        path: String,
        suggestion: Option<String>,
    },
    InvalidInputValue {
        path: String,
    },
    DuplicateSpec {
        spec: String,
    },
    UnknownProperty {
        spec: String,
        property: String,
    },
    DuplicateProperty {
        spec: String,
        property: String,
    },
    UnknownDataType {
        name: String,
    },
    IncompatibleOperands {
        operator: String,
        left: String,
        right: String,
    },
    AmbiguousInput,
    AmbiguousProperty,
    AmbiguousUnit,
    CircularDataExtension,
    ConflictingBook,
    ConflictingDeclaration,
    ConflictingKeys,
    ConstantDivisionByZero,
    ConstantDomain,
    ConstraintViolation,
    DuplicateBinding,
    DuplicateDocument {
        path: String,
    },
    DuplicateOption,
    DuplicateUnit,
    DuplicateVersion,
    ExactLimit,
    IncompatibleBranches,
    IncompatibleDataTypes,
    IncompatibleUnits,
    IncompatibleVersions,
    InsufficientPrecision,
    InvalidBinding,
    InvalidBookInput,
    InvalidCondition,
    InvalidConstant,
    InvalidConstraint,
    InvalidConversion,
    InvalidDataExtension,
    InvalidFallback,
    InvalidHistory,
    InvalidImport,
    InvalidList,
    InvalidListKey,
    InvalidMeasure,
    InvalidPrecision,
    InvalidRange,
    InvalidRounding,
    InvalidRow,
    InvalidSelection,
    InvalidSuggestion,
    InvalidTest,
    InvalidUnit,
    InvalidUnitSize,
    MissingDocument,
    MissingUnit,
    NoEffectiveVersion,
    PlanningLimit,
    ReservedBook,
    UnknownDocument,
    UnknownListElement,
    UnknownRowField,
    UnknownUnit,
    UnresolvedDataType,
    MissingDependencyVersion,
    CircularDependency {
        rules: Vec<String>,
        data: Vec<String>,
    },
    Admission,
    MissingListFallback {
        definition: usize,
        label: usize,
    },
    RejectedProgram {
        secondary: bool,
    },
}

#[derive(Clone, Debug, PartialEq, Eq, Hash, Serialize)]
pub struct RelatedLocation {
    pub source: Span,
    pub label: String,
}

/// Replace exactly the indicated range in the diagnosed document revision.
#[derive(Clone, Debug, PartialEq, Eq, Hash, Serialize)]
pub struct SourceEdit {
    pub message: String,
    pub source: Span,
    pub replacement: String,
}

impl From<Diagnostic> for Error {
    fn from(diagnostic: Diagnostic) -> Self {
        diagnostic.at();
        Self::Source(Box::new(diagnostic))
    }
}

impl Diagnostic {
    pub fn at_source(kind: DiagnosticKind, at: Span, message: impl Into<String>) -> Self {
        Self::new(kind, message, Some(at))
    }

    pub(super) fn at(&self) -> &Span {
        self.source
            .as_ref()
            .expect("BUG: source diagnostic requires a location")
    }

    pub(super) fn duplicate(
        kind: DiagnosticKind,
        first: Span,
        second: Span,
        message: String,
    ) -> Self {
        let mut d = Self::at_source(kind, second, message);
        d.label = Some("Duplicate declaration".into());
        d.related.push(RelatedLocation {
            source: first,
            label: "First declaration".into(),
        });
        d
    }

    pub(super) fn unknown_input(
        path: &str,
        suggestion: Option<&str>,
        source: Option<Span>,
        message: String,
    ) -> Self {
        let mut d = Self::new(
            DiagnosticKind::UnknownInput {
                path: path.into(),
                suggestion: suggestion.map(str::to_owned),
            },
            message,
            source,
        );
        if let Some(name) = suggestion {
            d.suggest_name(path, name, false);
        }
        d
    }

    pub(super) fn suggest_name(&mut self, name: &str, replacement: &str, exact_token: bool) {
        self.help = Some(format!("Did you mean `{replacement}`?"));
        if exact_token {
            self.suggestions.push(SourceEdit {
                message: format!("Replace `{name}` with `{replacement}`."),
                source: self.at().clone(),
                replacement: replacement.to_owned(),
            });
        }
    }

    /// A failed registry operation, optionally attributed to an authored import.
    pub fn registry(
        book: &str,
        registry_kind: RegistryErrorKind,
        message: impl Into<String>,
        source: Option<Span>,
    ) -> Self {
        Self::new(
            DiagnosticKind::Registry {
                book: book.to_owned(),
                registry_kind,
            },
            message,
            source,
        )
    }

    /// Short explanation for clients that render locations separately.
    pub fn summary(&self) -> std::borrow::Cow<'_, str> {
        match &self.help {
            Some(help) => format!("{} {help}", self.message).into(),
            None => self.message.as_str().into(),
        }
    }

    fn new(kind: DiagnosticKind, message: impl Into<String>, source: Option<Span>) -> Self {
        Self {
            kind,
            message: message.into(),
            source,
            label: None,
            related: Vec::new(),
            help: None,
            suggestions: Vec::new(),
        }
    }
}

impl ParseError {
    /// The same diagnostic as a parse failure returned through [Error].
    pub fn diagnostic(&self) -> Diagnostic {
        let kind = match self {
            Self::Parsing(_) => DiagnosticKind::Parsing,
            Self::ResourceLimitExceeded {
                limit_name,
                limit_value,
                actual_value,
                ..
            } => DiagnosticKind::ResourceLimit {
                limit_name: limit_name.clone(),
                limit_value: limit_value.clone(),
                actual_value: actual_value.clone(),
            },
        };
        let mut diagnostic = Diagnostic::new(kind, self.message(), self.location().map(span));
        diagnostic.help.clone_from(&self.details().suggestion);
        diagnostic
    }
}

impl Error {
    /// Flatten grouped failures in reporting order. Each problem keeps its
    /// related locations together, even across documents.
    pub fn diagnostics(&self) -> Vec<Diagnostic> {
        use DiagnosticKind as Kind;
        let mut pending = vec![self];
        let mut out = Vec::new();
        while let Some(error) = pending.pop() {
            let item = match error {
                Self::Multiple(errors) => {
                    pending.extend(errors.iter().rev());
                    continue;
                }
                Self::Parse(parse) => parse.diagnostic(),
                Self::Source(diagnostic) => diagnostic.as_ref().clone(),
                Self::Registry {
                    at,
                    book,
                    kind,
                    message,
                } => Diagnostic::registry(book, *kind, message, Some(at.clone())),
                Self::MissingBook {
                    at,
                    book,
                    name,
                    message,
                } => Diagnostic::new(
                    Kind::MissingBook {
                        book: book.clone(),
                        spec: name.clone(),
                    },
                    message,
                    at.clone(),
                ),
                Self::SpecNotFound { book, name } => Diagnostic::new(
                    Kind::UnknownSpec {
                        book: book.clone(),
                        spec: name.clone(),
                    },
                    match book {
                        Some(book) => format!("Book '{book}' has no spec '{name}'."),
                        None => format!("Unknown spec '{name}'."),
                    },
                    None,
                ),
                Self::DependencyGap {
                    at,
                    message,
                    suggestion,
                } => {
                    let mut d =
                        Diagnostic::new(Kind::MissingDependencyVersion, message, Some(at.clone()));
                    d.help = Some(suggestion.clone());
                    d
                }
                Self::DuplicateDocument { path } => Diagnostic::new(
                    Kind::DuplicateDocument { path: path.clone() },
                    format!("Duplicate document label '{path}'."),
                    None,
                ),
                Self::DuplicateSpec {
                    name,
                    first,
                    second,
                } => Diagnostic::duplicate(
                    Kind::DuplicateSpec { spec: name.clone() },
                    first.clone(),
                    second.clone(),
                    format!("Spec '{name}' is also declared elsewhere."),
                ),
                Self::Cycle(cycle) => {
                    let mut message = String::new();
                    cycle
                        .fmt_summary(&mut message)
                        .expect("BUG: writing to a string failed");
                    let mut seen = std::collections::BTreeSet::new();
                    let mut sites = cycle
                        .sites
                        .iter()
                        .filter(|s| seen.insert((&s.file, s.start, s.end)));
                    let mut d = Diagnostic::new(
                        Kind::CircularDependency {
                            rules: cycle.rules.clone(),
                            data: cycle.data.clone(),
                        },
                        message,
                        sites.next().cloned(),
                    );
                    d.related.extend(sites.map(|site| RelatedLocation {
                        source: site.clone(),
                        label: "Related dependency".into(),
                    }));
                    d
                }
                Self::UnknownRule { path, suggestion } => {
                    let mut issue = Diagnostic::new(
                        Kind::UnknownRule {
                            path: path.clone(),
                            suggestion: suggestion.clone(),
                        },
                        format!("Unknown rule '{path}'."),
                        None,
                    );
                    if let Some(name) = suggestion {
                        issue.suggest_name(path, name, false);
                    }
                    issue
                }
                Self::UnknownInput { path, suggestion } => Diagnostic::unknown_input(
                    path,
                    suggestion.as_deref(),
                    None,
                    format!("Unknown input path '{path}'."),
                ),
                Self::InvalidValue { path, message } => Diagnostic::new(
                    Kind::InvalidInputValue { path: path.clone() },
                    format!(
                        "Invalid input at {path}: {}.",
                        message.trim_end_matches('.')
                    ),
                    None,
                ),
                Self::InvalidArgument { path, message } => {
                    Diagnostic::new(Kind::InvalidArgument { path: path.clone() }, message, None)
                }
                Self::Input(reason) => request_diagnostic(reason),
                Self::Admission(LoadError::Rejected(reports)) => {
                    use crate::plan::reports::Rejection;
                    assert!(
                        !reports.is_empty(),
                        "BUG: program rejection requires a report"
                    );
                    for report in reports {
                        let message = match report.report.rejection {
                            Rejection::Scope => "The program failed scope validation.",
                            Rejection::Ranking => "The program failed dependency validation.",
                            Rejection::Typing => "The program failed data type validation.",
                        };
                        out.push(Diagnostic::new(
                            Kind::RejectedProgram {
                                secondary: report.report.secondary,
                            },
                            message,
                            Some(report.span.clone()),
                        ));
                    }
                    continue;
                }
                Self::Admission(LoadError::MissingListFallback {
                    definition,
                    label,
                    span,
                }) => Diagnostic::new(
                    Kind::MissingListFallback {
                        definition: *definition,
                        label: *label,
                    },
                    "This input list needs a fallback.",
                    Some(span.clone()),
                ),
                Self::Admission(reason) => {
                    let message = match reason {
                        LoadError::Platform => {
                            "Lemma requires a 32-bit or 64-bit platform.".to_owned()
                        }
                        LoadError::Room(_) => {
                            "There is not enough memory to load this program.".to_owned()
                        }
                        LoadError::Representation(detail) => {
                            format!("Lemma cannot represent this program: {detail}.")
                        }
                        LoadError::Expression(index) => format!("Expression {index} is invalid."),
                        LoadError::Annotation(index) => format!("Annotation {index} is invalid."),
                        LoadError::Rejected(_) | LoadError::MissingListFallback { .. } => {
                            unreachable!("BUG: located admission errors are handled above")
                        }
                    };
                    Diagnostic::new(Kind::Admission, message, None)
                }
            };
            out.push(item);
        }
        out
    }
}

fn request_diagnostic(reason: &RequestError) -> Diagnostic {
    let (request_kind, index, path, message) = match reason {
        RequestError::Selection => (
            "selection",
            None,
            None,
            "The plan does not cover the selected date.".into(),
        ),
        RequestError::IndexOverflow => (
            "index_overflow",
            None,
            None,
            "The request exceeds the supported index range.".into(),
        ),
        RequestError::LayoutOverflow => (
            "layout_overflow",
            None,
            None,
            "The request exceeds the supported memory layout.".into(),
        ),
        RequestError::AllocationRefused => (
            "allocation_refused",
            None,
            None,
            "Could not allocate memory for the request.".into(),
        ),
        RequestError::InvalidPath(i) => (
            "invalid_path",
            Some(*i),
            None,
            format!("Invalid input path at index {i}."),
        ),
        RequestError::InvalidValue(i) => (
            "invalid_value",
            Some(*i),
            None,
            format!("Invalid input value at index {i}."),
        ),
        RequestError::DuplicateKey(i) => (
            "duplicate_key",
            Some(*i),
            None,
            format!("Duplicate input key at index {i}."),
        ),
        RequestError::Intake => (
            "intake",
            None,
            None,
            "The request could not be processed.".into(),
        ),
        RequestError::MissingRow(row) => (
            "missing_row",
            None,
            Some(row.clone()),
            format!("The request has no row '{row}'."),
        ),
    };
    let mut d = Diagnostic::new(
        DiagnosticKind::InvalidRequest {
            request_kind,
            index,
            path,
        },
        message,
        None,
    );
    if matches!(reason, RequestError::MissingRow(_)) {
        d.help = Some("Supply the list with all of its rows.".into());
    }
    d
}

impl std::fmt::Display for Diagnostic {
    fn fmt(&self, f: &mut std::fmt::Formatter<'_>) -> std::fmt::Result {
        if let Some(at) = &self.source {
            write!(f, "{}:{}..{}: ", at.file, at.start, at.end)?;
        }
        if let DiagnosticKind::InvalidArgument { path: Some(path) } = &self.kind {
            write!(f, "{path}: ")?;
        }
        f.write_str(&self.summary())?;
        for related in &self.related {
            let at = &related.source;
            write!(
                f,
                "\n{}:{}..{}: {}",
                at.file, at.start, at.end, related.label
            )?;
        }
        Ok(())
    }
}

impl Serialize for Error {
    fn serialize<S: serde::Serializer>(&self, serializer: S) -> Result<S::Ok, S::Error> {
        self.diagnostics().serialize(serializer)
    }
}
