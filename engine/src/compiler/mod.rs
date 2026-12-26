//! Deterministic lowering of a selected calculation. Parsing and lowering
//! do no file I/O. Only the runtime can admit the resulting artifact.
mod analysis;
pub use analysis::Analysis;
mod api;
mod decimal_number;
pub use api::{
    decimal, Answer, Bound, Choice, Data, Document, Effective, Engine, Explanation,
    ExplanationGraph, InputKind, InputPaths, InputValue, ListPipeline, ListStage, Outcome, Plan,
    Requirement, Spec, SpecName, Value, Violation,
};
pub use decimal_number::{DecimalNumber, DecimalNumberError};
mod instances;
mod lower;
mod resolve;

mod error;
pub mod formatting;
mod limits;
mod literals;
pub mod parsing;

use crate::runtime::Artifact;
pub use crate::runtime::Span;
pub use error::Error as ParseError;
pub use limits::ResourceLimits;
use parsing::source::SourceType;

/// Failure reported by a caller fetching a repository for the engine.
#[derive(Clone, Copy, Debug, PartialEq, Eq, serde::Serialize)]
#[serde(rename_all = "snake_case")]
pub enum RegistryErrorKind {
    NotFound,
    Unauthorized,
    NetworkError,
    ServerError,
    Other,
}

#[derive(Debug)]
pub enum Error {
    Registry {
        at: Span,
        repository: String,
        kind: RegistryErrorKind,
        message: String,
    },
    /// A named repository is absent from the loaded declarations. A direct
    /// request has no authored import to cite.
    MissingRepository {
        at: Option<Span>,
        repository: String,
        name: String,
        message: String,
    },
    Multiple(Vec<Error>),
    SpecNotFound {
        repository: Option<String>,
        name: String,
    },
    Input(crate::runtime::RequestError),
    InvalidPath(String),
    UnknownMember {
        path: String,
        suggestion: String,
    },
    InvalidValue {
        path: String,
        message: String,
    },
    DuplicateSpec {
        first: Span,
        second: Span,
    },
    Parse(Box<ParseError>),
    Admission(crate::runtime::LoadError),
    Source {
        at: Span,
        message: String,
    },
    DependencyGap {
        at: Span,
        message: String,
        suggestion: String,
    },
    Cycle(Cycle),
}

/// The participating occurrences and their authored rule and data paths.
#[derive(Debug)]
pub struct Cycle {
    pub sites: Vec<Span>,
    pub rules: Vec<String>,
    pub data: Vec<String>,
    context: Option<String>,
}

impl std::ops::Deref for Cycle {
    type Target = [Span];
    fn deref(&self) -> &[Span] {
        &self.sites
    }
}

impl Error {
    fn check_sources(mut errors: Vec<Error>) -> Result<(), Self> {
        if errors.is_empty() {
            return Ok(());
        }
        errors.sort_by(|a, b| {
            let (Self::Source { at: a, .. }, Self::Source { at: b, .. }) = (a, b) else {
                unreachable!("BUG: expected source diagnostics")
            };
            (&a.file, a.start, a.end).cmp(&(&b.file, b.start, b.end))
        });
        errors.dedup_by(|a,b| matches!((a,b), (Self::Source {at:x,message:first},Self::Source{at:y,message:second}) if x == y && first == second));
        if errors.len() == 1 {
            Err(errors.pop().expect("BUG: expected one source diagnostic"))
        } else {
            Err(Self::Multiple(errors))
        }
    }

    fn cycle(sites: Vec<Span>) -> Self {
        Self::Cycle(Cycle {
            sites,
            rules: Vec::new(),
            data: Vec::new(),
            context: None,
        })
    }
}

impl std::fmt::Display for Error {
    fn fmt(&self, f: &mut std::fmt::Formatter<'_>) -> std::fmt::Result {
        match self {
            Self::Multiple(errors) => {
                for (i, error) in errors.iter().enumerate() {
                    if i != 0 {
                        writeln!(f)?;
                    }
                    error.fmt(f)?;
                }
                Ok(())
            }
            Self::Parse(err) => err.fmt(f),
            Self::MissingRepository {
                at: None, message, ..
            } => f.write_str(message),
            Self::Registry { at, message, .. }
            | Self::MissingRepository {
                at: Some(at),
                message,
                ..
            }
            | Self::Source { at, message }
            | Self::DependencyGap { at, message, .. } => {
                write!(f, "{}:{}..{}: {message}", at.file, at.start, at.end)
            }
            Self::SpecNotFound { repository, name } => {
                write!(f, "unknown spec {name}")?;
                if let Some(repo) = repository {
                    write!(f, " in {repo}")?;
                }
                Ok(())
            }
            Self::Input(crate::runtime::RequestError::MissingRow(path)) => write!(
                f,
                "the request has no row {path}: supply the list with all of its rows"
            ),
            Self::Input(reason) => write!(f, "invalid request: {reason:?}"),
            Self::InvalidPath(path) => write!(f, "unknown input path {path}"),
            Self::UnknownMember { path, suggestion } => {
                write!(f, "unknown input path {path}. Did you mean `{suggestion}`?")
            }
            Self::InvalidValue { path, message } => write!(f, "invalid input at {path}: {message}"),
            Self::DuplicateSpec { first, second } => write!(
                f,
                "duplicate declaration at {}:{} and {}:{}",
                first.file, first.start, second.file, second.start
            ),
            Self::Admission(reason) => write!(f, "{reason:?}"),
            Self::Cycle(spans) => {
                if let Some(context) = &spans.context {
                    f.write_str(context)?;
                } else if spans.rules.is_empty() && !spans.data.is_empty() {
                    write!(f, "Circular dependency (data: {})", spans.data.join(", "))?;
                } else {
                    f.write_str("Circular dependency")?;
                    if !spans.rules.is_empty() {
                        write!(f, " (rules: {})", spans.rules.join(", "))?;
                    }
                }
                for span in &spans.sites {
                    write!(f, " at {}:{}..{}", span.file, span.start, span.end)?;
                }
                Ok(())
            }
        }
    }
}

impl std::error::Error for Error {}

fn error(at: &Span, message: impl Into<String>) -> Error {
    Error::Source {
        at: at.clone(),
        message: message.into(),
    }
}

/// Select a spec family and the default instant for its prepared program.
/// Requests can change this UTC instant (microseconds since 0001-01-01)
/// through evaluate_at. The selector is private to the runtime.
#[derive(Clone, Copy)]
pub struct Selection<'a> {
    pub repository: Option<&'a str>,
    pub name: &'a str,
    pub instant: u64,
}

/// Compile one source document. The runtime validates all emitted evidence.
/// Unsupported constructs in reachable specs produce located errors.
pub fn compile(
    file: &str,
    text: &str,
    root: Selection<'_>,
    resources: &ResourceLimits,
) -> Result<Artifact, Error> {
    admitted(file, text, root, resources).map(crate::runtime::Admitted::into_artifact)
}

/// Compile directly for execution on this host. Core admits the program once.
pub fn compile_plan(
    file: &str,
    text: &str,
    root: Selection<'_>,
    resources: &ResourceLimits,
) -> Result<crate::runtime::ExecutionPlan, Error> {
    admitted(file, text, root, resources)?
        .prepare()
        .map_err(Error::Admission)
}

fn admitted(
    file: &str,
    text: &str,
    root: Selection<'_>,
    resources: &ResourceLimits,
) -> Result<crate::runtime::Admitted, Error> {
    let (program, parsed) = parse(file, text, resources)?;
    let catalog = resolve::user_catalog(parsed, text, &program, None)?;
    let mut wrapper = parsing::LemmaSpec::new("#family".into());
    let scopes = resolve::family(
        &mut resolve::Resolution::new(&catalog),
        &program,
        root,
        resources,
        &mut wrapper,
    )?;
    compare_versions(&catalog, &program, root, resources, &scopes)?;
    let graph = lower::lower(&scopes)?;
    lower::emit(graph, scopes, program, resources, None)
}

/// A spec that is planned for each period of its imports still reads members with one
/// type and one set of limits in all of them.
fn compare_versions(
    catalog: &resolve::Catalog,
    at: &crate::runtime::Span,
    root: Selection<'_>,
    resources: &ResourceLimits,
    scopes: &[resolve::Scope],
) -> Result<(), Error> {
    let Some(compared) = resolve::compared_versions(catalog, root, scopes) else {
        return Ok(());
    };
    let mut wrapper = parsing::LemmaSpec::new("#family".into());
    let mut resolution = resolve::Resolution::new(&compared);
    let scopes = resolve::family(&mut resolution, at, root, resources, &mut wrapper)?;
    let graph = lower::lower(&scopes)?;
    lower::emit(graph, scopes, at.clone(), resources, None)?;
    Ok(())
}

/// Compile a chronological list of numeric contributions over [selection.instant, end).
/// Each shared input names an unbound scalar on the selected root. Other
/// inputs belong to the instance identified by the period's start instant.
pub struct History<'a> {
    pub selection: Selection<'a>,
    pub end: u64,
    pub rule: &'a str,
    pub shared: &'a [&'a str],
    /// Optional rules-only spec with access to periods, total and shared inputs.
    pub consumer: Option<Selection<'a>>,
}

/// Compile a rule over the selected interval into one artifact with periods and a total.
pub fn compile_history(
    file: &str,
    text: &str,
    history: History<'_>,
    resources: &ResourceLimits,
) -> Result<Artifact, Error> {
    compile_histories(file, text, history, &[], resources)
}

/// Another view of the same selected calculation. Each view discovers its
/// own boundaries and exposes its own list and total to the consumer.
#[derive(Clone, Copy)]
pub struct HistoryOutput<'a> {
    pub rule: &'a str,
    pub periods: &'a str,
    pub total: &'a str,
}

/// Compile several rules over one interval. Each rule discovers its own period boundaries.
pub fn compile_histories(
    file: &str,
    text: &str,
    history: History<'_>,
    additional: &[HistoryOutput<'_>],
    resources: &ResourceLimits,
) -> Result<Artifact, Error> {
    let (program, parsed) = parse(file, text, resources)?;
    lower::history::compile(parsed, text, program, history, additional, resources)
}

fn parse(
    file: &str,
    text: &str,
    resources: &ResourceLimits,
) -> Result<(Span, crate::compiler::parsing::ParseResult), Error> {
    parse_document(
        file,
        text,
        resources,
        SourceType::Path(std::path::PathBuf::from(file).into()),
    )
}

fn parse_document(
    file: &str,
    text: &str,
    resources: &ResourceLimits,
    origin: SourceType,
) -> Result<(Span, parsing::ParseResult), Error> {
    let program = Span {
        file: file.into(),
        start: 0,
        end: text.len(),
    };
    if file.trim().is_empty() || text.trim().is_empty() {
        return Err(error(
            &program,
            "a source file and declarations are required",
        ));
    }
    let parsed = parsing::parse(text, origin, resources).map_err(|e| Error::Parse(Box::new(e)))?;
    Ok((program, parsed))
}

#[cfg(test)]
mod tests;

/// JSON schema for public interface documents and evaluation responses.
pub const API_V1_SCHEMA_JSON: &str = include_str!("../../schemas/api.v1.json");

pub use resolve::STANDARD_REPO;
/// Source used to plan the built-in standard library.
pub const STANDARD_SOURCE: &str = include_str!("std.lemma");
