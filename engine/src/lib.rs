//! Deterministic lowering of a selected calculation. Parsing and lowering
//! do no file I/O. Only the runtime can admit the resulting artifact.
mod api;
pub use api::{
    Answer, Bound, Data, Document, Effective, Engine, Explanation, ExplanationGraph, InputValue,
    ListPipeline, ListStage, Needed, Outcome, Plan, Requirement, Spec, SpecName, Value, Violation,
};
mod lower;
mod resolve;

mod error;
pub mod formatting;
mod limits;
mod literals;
pub mod parsing;

pub use error::Error as ParseError;
pub use lemma_core::plan::reports::Limits;
use lemma_core::{Artifact, Span};
pub use limits::ResourceLimits;
use parsing::source::SourceType;

#[derive(Debug)]
pub enum Error {
    Input(lemma_core::RequestError),
    InvalidPath(String),
    InvalidValue {
        path: String,
        message: String,
    },
    DuplicateSpec {
        first: Span,
        second: Span,
    },
    Parse(Box<ParseError>),
    Admission(lemma_core::LoadError),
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

/// The participating occurrences, with authored rule paths when available.
#[derive(Debug)]
pub struct Cycle {
    pub sites: Vec<Span>,
    pub rules: Vec<String>,
}

impl std::ops::Deref for Cycle {
    type Target = [Span];
    fn deref(&self) -> &[Span] {
        &self.sites
    }
}

impl Error {
    fn cycle(sites: Vec<Span>) -> Self {
        Self::Cycle(Cycle {
            sites,
            rules: Vec::new(),
        })
    }
}

impl std::fmt::Display for Error {
    fn fmt(&self, f: &mut std::fmt::Formatter<'_>) -> std::fmt::Result {
        match self {
            Self::Parse(err) => err.fmt(f),
            Self::Source { at, message } | Self::DependencyGap { at, message, .. } => {
                write!(f, "{}:{}..{}: {message}", at.file, at.start, at.end)
            }
            Self::Input(reason) => write!(f, "invalid request: {reason:?}"),
            Self::InvalidPath(path) => write!(f, "unknown input path {path}"),
            Self::InvalidValue { path, message } => write!(f, "invalid input at {path}: {message}"),
            Self::DuplicateSpec { first, second } => write!(
                f,
                "duplicate declaration at {}:{} and {}:{}",
                first.file, first.start, second.file, second.start
            ),
            Self::Admission(reason) => write!(f, "{reason:?}"),
            Self::Cycle(spans) => {
                f.write_str("Circular dependency")?;
                if !spans.rules.is_empty() {
                    write!(f, " (rules: {})", spans.rules.join(", "))?;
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

/// Select a single calculation at compile time. The selection instant is UTC
/// microseconds since 0001-01-01. It is never introduced as evaluation data.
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
    limits: Limits,
    resources: &ResourceLimits,
) -> Result<Artifact, Error> {
    admitted(file, text, root, limits, resources).map(lemma_core::Admitted::into_artifact)
}

/// Compile directly for execution on this host. Core admits the program once.
pub fn compile_plan(
    file: &str,
    text: &str,
    root: Selection<'_>,
    limits: Limits,
    resources: &ResourceLimits,
) -> Result<lemma_core::ExecutionPlan, Error> {
    admitted(file, text, root, limits, resources)?
        .prepare()
        .map_err(Error::Admission)
}

fn admitted(
    file: &str,
    text: &str,
    root: Selection<'_>,
    limits: Limits,
    resources: &ResourceLimits,
) -> Result<lemma_core::Admitted, Error> {
    let (program, parsed) = parse(file, text, resources)?;
    let scopes = resolve::resolve(&parsed, text, &program, root, resources)?;
    let graph = lower::lower(&scopes)?;
    lower::emit(graph, scopes, program, limits, resources, None)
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

pub fn compile_history(
    file: &str,
    text: &str,
    history: History<'_>,
    limits: Limits,
    resources: &ResourceLimits,
) -> Result<Artifact, Error> {
    compile_histories(file, text, history, &[], limits, resources)
}

/// Another view of the same selected calculation. Each view discovers its
/// own boundaries and exposes its own list and total to the consumer.
#[derive(Clone, Copy)]
pub struct HistoryOutput<'a> {
    pub rule: &'a str,
    pub periods: &'a str,
    pub total: &'a str,
}

pub fn compile_histories(
    file: &str,
    text: &str,
    history: History<'_>,
    additional: &[HistoryOutput<'_>],
    limits: Limits,
    resources: &ResourceLimits,
) -> Result<Artifact, Error> {
    let (program, parsed) = parse(file, text, resources)?;
    lower::history::compile(
        &parsed, text, program, history, additional, limits, resources,
    )
}

fn parse(
    file: &str,
    text: &str,
    resources: &ResourceLimits,
) -> Result<(Span, crate::parsing::ParseResult), Error> {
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
    let parsed = parsing::parse(
        text,
        SourceType::Path(std::path::PathBuf::from(file).into()),
        resources,
    )
    .map_err(|e| Error::Parse(Box::new(e)))?;
    Ok((program, parsed))
}

#[cfg(test)]
mod tests;
