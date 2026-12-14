//! Source selection, immutable plans and independent answers.
mod answer;
mod data;
mod decimal;
pub use answer::{
    Answer, Explanation, ExplanationGraph, ListPipeline, ListStage, Needed, Outcome, Requirement,
    Value, Violation,
};
pub use data::{Data, InputValue};

use crate::{lower, parse, parsing, resolve, Error, ResourceLimits, Selection};
use lemma_core::{plan::reports::Limits, ExecutionPlan, Span};
use std::{collections::BTreeMap, sync::Arc};

pub struct Document<'a> {
    label: Option<&'a str>,
    source: &'a str,
}

impl<'a> From<&'a str> for Document<'a> {
    fn from(source: &'a str) -> Self {
        Self {
            label: None,
            source,
        }
    }
}

impl<'a> From<&'a String> for Document<'a> {
    fn from(source: &'a String) -> Self {
        source.as_str().into()
    }
}

impl<'a> From<(&'a str, &'a str)> for Document<'a> {
    fn from((label, source): (&'a str, &'a str)) -> Self {
        Self {
            label: Some(label),
            source,
        }
    }
}

pub enum Effective<'a> {
    Literal(&'a str),
    Instant(chrono::DateTime<chrono::Utc>),
}

impl<'a> From<&'a str> for Effective<'a> {
    fn from(value: &'a str) -> Self {
        Self::Literal(value)
    }
}

impl<'a> From<&'a String> for Effective<'a> {
    fn from(value: &'a String) -> Self {
        Self::Literal(value)
    }
}

impl<T: chrono::TimeZone> From<chrono::DateTime<T>> for Effective<'_> {
    fn from(value: chrono::DateTime<T>) -> Self {
        Self::Instant(value.to_utc())
    }
}

pub struct SpecName<'a> {
    repository: Option<&'a str>,
    name: &'a str,
}

impl<'a> From<&'a str> for SpecName<'a> {
    fn from(name: &'a str) -> Self {
        Self {
            repository: None,
            name,
        }
    }
}

impl<'a> From<(&'a str, &'a str)> for SpecName<'a> {
    fn from((repository, name): (&'a str, &'a str)) -> Self {
        Self {
            repository: Some(repository),
            name,
        }
    }
}

/// One declaration, with its source document and declaration range.
pub struct Spec {
    pub repository: Option<String>,
    pub declaration: parsing::LemmaSpec,
    pub source: Arc<str>,
    pub location: Span,
}

type Family = (Option<String>, String);

pub struct Engine {
    limits: Limits,
    specs: BTreeMap<Family, BTreeMap<Option<u64>, Arc<Spec>>>,
    resources: ResourceLimits,
    documents: usize,
}

impl Default for Engine {
    fn default() -> Self {
        Self::with_limits(Limits {
            steps: 5000,
            rows: 5,
        })
    }
}

impl Engine {
    /// Set the admission bounds for plans prepared by this engine.
    pub fn with_limits(limits: Limits) -> Self {
        Self {
            limits,
            specs: BTreeMap::new(),
            resources: ResourceLimits::default(),
            documents: 0,
        }
    }

    pub fn new() -> Self {
        Self::default()
    }

    /// Add all declarations atomically. Imports resolve when selecting a plan.
    pub fn load<'a>(&mut self, document: impl Into<Document<'a>>) -> Result<(), Error> {
        let Document { label, source } = document.into();
        let file = format!("source-{}.lemma", self.documents + 1);
        let (program, parsed) = parse(label.unwrap_or(&file), source, &self.resources)?;
        let additions = resolve::user_catalog(&parsed, source, &program)?;
        for (family, versions) in &additions {
            if let Some(existing) = self.specs.get(family) {
                for (start, (_, at)) in versions {
                    if let Some(first) = existing.get(start) {
                        return Err(Error::DuplicateSpec {
                            first: first.location.clone(),
                            second: at.clone(),
                        });
                    }
                }
            }
        }
        let source: Arc<str> = source.into();
        for (family, versions) in additions {
            let repository = family.0.clone();
            let entries = self.specs.entry(family).or_default();
            for (start, (spec, location)) in versions {
                entries.insert(
                    start,
                    Arc::new(Spec {
                        repository: repository.clone(),
                        declaration: spec.clone(),
                        source: source.clone(),
                        location,
                    }),
                );
            }
        }
        self.documents += 1;
        Ok(())
    }

    pub fn specs(&self) -> impl Iterator<Item = &Spec> {
        self.specs
            .values()
            .flat_map(|versions| versions.values().map(Arc::as_ref))
    }

    /// Select a root at an explicit Lemma date. Unpinned uses inherit that date.
    pub fn plan<'a, 'b>(
        &self,
        spec: impl Into<SpecName<'a>>,
        effective: impl Into<Effective<'b>>,
    ) -> Result<Plan, Error> {
        let SpecName { repository, name } = spec.into();
        let effective = effective.into();
        let at = Span {
            file: "selection".into(),
            start: 0,
            end: match &effective {
                Effective::Literal(text) => text.len(),
                Effective::Instant(_) => 0,
            },
        };
        let instant = match effective {
            Effective::Literal(text) => {
                let date =
                    parsing::parser::selection_date(text).map_err(|e| Error::Parse(Box::new(e)))?;
                resolve::instant(&date, &at)?
            }
            Effective::Instant(date) => resolve::instant_at(date.naive_utc(), 0, &at)?,
        };
        let root = Selection {
            repository,
            name,
            instant,
        };
        let catalog = self
            .specs
            .iter()
            .map(|(family, versions)| {
                (
                    family.clone(),
                    versions
                        .iter()
                        .map(|(start, spec)| (*start, (&spec.declaration, spec.location.clone())))
                        .collect(),
                )
            })
            .collect();
        let scopes = resolve::resolve_catalog(catalog, &at, root, &self.resources)?;
        let selected = &scopes[0];
        let declaration = if selected.repo.as_deref() == Some(resolve::STANDARD_REPO) {
            resolve::standard().clone()
        } else {
            self.specs[&(selected.repo.clone(), selected.spec.name.clone())][&selected.effective]
                .clone()
        };
        let mut labels: indexmap::IndexMap<_, _> = selected
            .labels
            .iter()
            .map(|(&name, &label)| (name.to_owned(), label))
            .collect();
        let spec = &selected.spec;
        labels.sort_by_cached_key(|_, &label| {
            if label < spec.data.len() {
                spec.data[label].source_location.span.start
            } else {
                spec.rules[label - spec.data.len()]
                    .source_location
                    .span
                    .start
            }
        });
        let labels = Arc::new(labels);
        let mut graph = lower::lower(&scopes)?;
        let bounds = std::mem::take(&mut graph.bounds);
        let mut formats = lower::display::Formats::default();
        let admitted = lower::emit(
            graph,
            scopes,
            declaration.location.clone(),
            self.limits,
            &self.resources,
            Some(&mut formats),
        )?;
        let execution = admitted.prepare().map_err(Error::Admission)?;
        Ok(Plan {
            formats: Arc::new(formats),
            bounds,
            labels,
            declaration,
            execution: Arc::new(execution),
        })
    }

    pub fn evaluate<'a, 'b>(
        &self,
        spec: impl Into<SpecName<'a>>,
        effective: impl Into<Effective<'b>>,
        data: Data,
    ) -> Result<Answer, Error> {
        self.plan(spec, effective)?.evaluate(data)
    }
}

/// An input limit after resolving inheritance. The literal keeps its declared unit.
#[derive(Debug, Clone, PartialEq)]
pub struct Bound {
    pub command: parsing::TypeConstraintCommand,
    pub value: parsing::ParsedValue,
}

impl std::fmt::Display for Bound {
    fn fmt(&self, f: &mut std::fmt::Formatter<'_>) -> std::fmt::Result {
        write!(f, "{}: {}", self.command, self.value)
    }
}

struct AnswerFormats {
    plan: Arc<lower::display::Formats>,
    supplied: data::InputStyles,
}

impl std::ops::Deref for AnswerFormats {
    type Target = lower::display::Formats;
    fn deref(&self) -> &Self::Target {
        &self.plan
    }
}

impl AnswerFormats {
    fn supplied(
        &self,
        path: &[lemma_core::Segment],
        input: Option<&[lemma_core::Segment]>,
    ) -> Option<&data::SuppliedStyle> {
        if self.supplied.is_empty() {
            return None;
        }
        let suffix = input?;
        if path.is_empty() {
            return self.supplied.get(suffix);
        }
        self.supplied.get(&[path, suffix].concat())
    }
}

pub struct Plan {
    formats: Arc<lower::display::Formats>,
    bounds: BTreeMap<usize, Option<Vec<Bound>>>,
    labels: Arc<indexmap::IndexMap<String, usize>>,
    declaration: Arc<Spec>,
    execution: Arc<ExecutionPlan>,
}

impl Plan {
    /// The selection instant in UTC, independent of the declaration start.
    pub fn effective(&self) -> chrono::DateTime<chrono::FixedOffset> {
        lemma_core::date_at(self.execution.sources().selection as i64)
            .expect("BUG: planned selection outside date range")
    }

    pub fn show(&self) -> &Spec {
        &self.declaration
    }

    /// The resolved scalar or range type of a root member.
    pub fn primitive(&self, member: &str) -> Option<parsing::PrimitiveKind> {
        self.formats
            .primitives
            .get(&member.to_ascii_lowercase())
            .copied()
    }

    /// The unambiguous measure name of a root member with a resolved amount unit.
    pub fn measure_name(&self, member: &str) -> Option<&str> {
        let label = *self.labels.get(&member.to_ascii_lowercase())?;
        let lower::display::Format::Amount { measure, .. } =
            self.formats.styles.get(&(0, label))?.as_ref()
        else {
            return None;
        };
        let mut names = self
            .formats
            .measure_names
            .iter()
            .filter_map(|((_, name), id)| (id == measure).then_some(name.as_str()));
        let first = names.next()?;
        names.all(|name| name == first).then_some(first)
    }

    /// Static limits of a root input, including inherited endpoint bounds.
    /// Returns None for unknown members, rules or version-dependent limits.
    pub fn bounds(&self, input: &str) -> Option<&[Bound]> {
        let label = *self.labels.get(&input.to_ascii_lowercase())?;
        self.declaration.declaration.data.get(label)?;
        match self.bounds.get(&label) {
            Some(rows) => rows.as_deref(),
            None => Some(&[]),
        }
    }

    /// A rejected input is an error. Missing data can produce a valid violation.
    pub fn evaluate(&self, data: Data) -> Result<Answer, Error> {
        let (input, supplied) = data.into_input(self)?;
        let answer = self
            .execution
            .evaluate_shared(input)
            .map_err(Error::Input)?;
        Ok(Answer::new(
            Arc::new(AnswerFormats {
                plan: self.formats.clone(),
                supplied,
            }),
            answer,
            self.labels.clone(),
        ))
    }
}
