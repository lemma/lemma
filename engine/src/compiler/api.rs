//! Source selection, immutable plans and independent answers.
mod answer;
mod data;
mod metadata;
pub use metadata::InputKind;
mod rules;
mod schema;
mod validation;
pub(crate) use data::path_string;
pub mod decimal;
mod dependencies;
pub use answer::{
    Answer, Choice, Explanation, ExplanationGraph, ListPipeline, ListStage, Needed, Outcome,
    Requirement, Value, Violation,
};
pub use data::{Data, InputValue};

use crate::compiler::{lower, parsing, resolve, Error, ResourceLimits, Selection};
use crate::runtime::{ExecutionPlan, Span};
use std::{collections::BTreeMap, sync::Arc};

/// Source text with an optional label for diagnostics. Pass the text or a `(label, text)` pair.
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

/// A selection or calculation instant, supplied as a Lemma date or a timestamp.
#[derive(Clone, Copy)]
pub enum Effective<'a> {
    Literal(&'a str),
    Instant(chrono::DateTime<chrono::FixedOffset>),
}

impl Effective<'_> {
    fn resolve(self) -> Result<(u64, lower::display::Format), Error> {
        use super::literals::{DateGranularity, TimezoneValue};
        let (instant, precision, zone) = match self {
            Self::Literal(text) => {
                let at = Span {
                    file: "date".into(),
                    start: 0,
                    end: text.len(),
                };
                let date =
                    parsing::parser::selection_date(text).map_err(|e| Error::Parse(Box::new(e)))?;
                (
                    resolve::instant(&date, &at)?,
                    date.granularity,
                    date.timezone,
                )
            }
            Self::Instant(date) => {
                let offset = TimezoneValue::from_offset_seconds(date.offset().local_minus_utc())
                    .ok_or_else(|| Error::InvalidValue {
                        path: "date".into(),
                        message: "expected a whole-minute UTC offset".into(),
                    })?;
                (
                    resolve::instant_at(date.naive_utc(), 0).map_err(|message| {
                        Error::InvalidValue {
                            path: "date".into(),
                            message: message.into(),
                        }
                    })?,
                    DateGranularity::DateTime,
                    Some(offset),
                )
            }
        };
        Ok((instant, lower::display::Format::Date(precision, zone)))
    }
}

impl TryFrom<Effective<'_>> for chrono::DateTime<chrono::Utc> {
    type Error = Error;
    fn try_from(date: Effective<'_>) -> Result<Self, Error> {
        let instant = date.resolve()?.0;
        Ok(crate::runtime::date_at(instant as i64)
            .expect("BUG: checked instant must be in range")
            .to_utc())
    }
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
        Self::Instant(value.fixed_offset())
    }
}

/// A specification name, optionally qualified by repository.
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
#[derive(Clone)]
pub struct Spec {
    /// Dependency bundle that supplied this declaration, if any.
    pub dependency: Option<String>,
    pub repository: Option<String>,
    pub declaration: parsing::LemmaSpec,
    pub source: Arc<str>,
    pub location: Span,
}

type Family = (Option<String>, String);

type Catalog = BTreeMap<Family, BTreeMap<Option<u64>, Arc<Spec>>>;

#[derive(Clone, Default)]
/// A catalog of source declarations. Load documents in any order, then
/// select a root with [`Engine::plan`]. Use [`Engine::validate`] to check the entire catalog.
///
/// ```
/// use lemma_engine::{data, Engine};
///
/// let mut engine = Engine::new();
/// engine.load("spec tax\ndata income: number\nrule net: income * 80%")?;
/// let plan = engine.plan("tax")?;
/// assert_eq!(plan.evaluate("2026", "2026", data! { "income": 100 })?["net"], 80);
/// let incomplete = plan.evaluate("2026", "2026", data! {})?;
/// assert!(incomplete["net"].needed().contains("income"));
/// # Ok::<(), Box<dyn std::error::Error>>(())
/// ```
pub struct Engine {
    specs: Arc<Catalog>,
    documents: usize,
}

impl Engine {
    pub fn new() -> Self {
        Self::default()
    }

    /// Check every loaded root at every boundary of its reachable composition.
    /// Independent field and binding errors are returned in source order.
    pub fn validate(&self) -> Result<(), Vec<Error>> {
        let errors: Vec<_> = self
            .validation_errors()
            .flat_map(|error| match error {
                Error::Multiple(errors) => errors,
                single => vec![single],
            })
            .collect();
        if errors.is_empty() {
            Ok(())
        } else {
            Err(errors)
        }
    }

    /// Replace a named document atomically. Previously prepared plans remain independent.
    pub fn replace(&mut self, label: &str, source: &str) -> Result<(), Error> {
        self.edit(label, Some(source))
    }

    /// Remove a document only when every remaining selection still plans.
    pub fn remove(&mut self, label: &str) -> Result<(), Error> {
        self.edit(label, None)
    }

    fn edit(&mut self, label: &str, source: Option<&str>) -> Result<(), Error> {
        let mut next = self.clone();
        let mut found = false;
        let mut dependency = None;
        Arc::make_mut(&mut next.specs).retain(|_, versions| {
            versions.retain(|_, spec| {
                let matches = spec.location.file == label;
                if matches {
                    found = true;
                    dependency = spec.dependency.clone();
                }
                !matches
            });
            !versions.is_empty()
        });
        if !found {
            return Err(crate::compiler::error(
                &Span {
                    file: label.into(),
                    start: 0,
                    end: 0,
                },
                "unknown source document",
            ));
        }
        if let Some(text) = source {
            next.load_document(dependency, (label, text).into())?;
        }
        if let Some(error) = next.validation_errors().next() {
            return Err(error);
        }
        *self = next;
        Ok(())
    }

    /// Add all declarations atomically. Imports resolve when selecting a plan.
    pub fn load<'a>(&mut self, document: impl Into<Document<'a>>) -> Result<(), Error> {
        self.load_document(None, document.into())
    }

    /// Load a dependency bundle. Its identifier supplies the repository for
    /// unnamed sections. Explicit sections keep their declared repository.
    pub fn load_in<'a>(
        &mut self,
        repository: &str,
        document: impl Into<Document<'a>>,
    ) -> Result<(), Error> {
        let qualifier = parsing::parse_repository_qualifier_str(repository)
            .map_err(|error| Error::Parse(Box::new(error)))?;
        self.load_document(Some(qualifier.name.to_ascii_lowercase()), document.into())
    }

    fn load_document(
        &mut self,
        dependency: Option<String>,
        Document { label, source }: Document<'_>,
    ) -> Result<(), Error> {
        let file = format!("source-{}.lemma", self.documents + 1);
        let label = label.unwrap_or(&file);
        let origin = match &dependency {
            Some(id) if id == label => parsing::source::SourceType::Dependency(id.clone()),
            _ => parsing::source::SourceType::Path(std::path::PathBuf::from(label).into()),
        };
        let (program, parsed) =
            super::parse_document(label, source, &ResourceLimits::representation(), origin)?;
        let additions = resolve::user_catalog(&parsed, source, &program, dependency.as_deref())?;
        for (family, versions) in &additions {
            if let Some(repo) = &family.0 {
                let first = self
                    .specs
                    .range((Some(repo.clone()), String::new())..)
                    .next();
                if let Some(((owner, _), loaded)) = first {
                    let spec = loaded.values().next().expect("BUG: empty spec family");
                    if owner == &family.0 && spec.dependency != dependency {
                        let existing = spec.dependency.as_deref().unwrap_or("the workspace");
                        let (_, at) = versions.values().next().expect("BUG: empty spec family");
                        return Err(crate::compiler::error(
                            at,
                            format!("repository {repo} already belongs to {existing}"),
                        ));
                    }
                }
            }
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
            let entries = Arc::make_mut(&mut self.specs).entry(family).or_default();
            for (start, (spec, location)) in versions {
                entries.insert(
                    start,
                    Arc::new(Spec {
                        dependency: dependency.clone(),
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

    /// Declarations loaded into this catalog, without version selection.
    pub fn specs(&self) -> impl Iterator<Item = &Spec> {
        self.specs
            .values()
            .flat_map(|versions| versions.values().map(Arc::as_ref))
    }

    /// All versions in a named repository, including the built-in Lemma library.
    pub fn specs_in<'a>(&'a self, repository: &'a str) -> impl Iterator<Item = &'a Spec> {
        let repository = repository.to_ascii_lowercase();
        let standard = (repository == resolve::STANDARD_REPO).then(|| resolve::standard().as_ref());
        self.specs()
            .filter(move |s| s.repository.as_ref() == Some(&repository))
            .chain(standard)
    }

    /// Look up a declaration without planning its dependencies.
    pub fn declaration<'a>(
        &self,
        spec: impl Into<SpecName<'a>>,
        date: &parsing::DateTimeValue,
    ) -> Result<&Spec, Error> {
        let target = spec.into();
        let name = target.name.to_ascii_lowercase();
        let repository = target.repository.map(str::to_ascii_lowercase);
        if repository.as_deref() == Some(resolve::STANDARD_REPO)
            && name == resolve::standard().declaration.name
        {
            return Ok(resolve::standard());
        }
        let instant = Self::selection_instant(date)?;
        self.specs
            .get(&(repository.clone(), name.clone()))
            .and_then(|versions| versions.range(..=Some(instant)).next_back())
            .map(|(_, spec)| spec.as_ref())
            .ok_or(Error::SpecNotFound { repository, name })
    }

    fn selection_instant(date: &parsing::DateTimeValue) -> Result<u64, Error> {
        resolve::instant(
            date,
            &Span {
                file: "selection".into(),
                start: 0,
                end: date.to_string().len(),
            },
        )
    }

    /// One active declaration per repository and name at the supplied instant.
    pub fn active_specs(
        &self,
        date: &parsing::DateTimeValue,
    ) -> Result<impl Iterator<Item = &Spec>, Error> {
        let instant = Self::selection_instant(date)?;
        Ok(self.specs.values().filter_map(move |versions| {
            versions
                .range(..=Some(instant))
                .next_back()
                .map(|(_, spec)| spec.as_ref())
        }))
    }

    /// Prepare all versions of a root and its reachable dependencies once.
    pub fn plan<'a>(&self, spec: impl Into<SpecName<'a>>) -> Result<Plan, Error> {
        let SpecName { repository, name } = spec.into();
        let repository = repository.map(str::to_ascii_lowercase);
        let repository = repository.as_deref();
        let catalog = self.resolution_catalog();
        let at = Span {
            file: "selection".into(),
            start: 0,
            end: name.len(),
        };
        let start = resolve::first_start(&catalog, repository, &name.to_ascii_lowercase(), None)?;
        let root = Selection {
            repository,
            name,
            instant: start.unwrap_or(0),
        };
        self.plan_in(&catalog, root, &at, true)
    }

    fn resolution_catalog(&self) -> resolve::Catalog<'_> {
        let mut catalog = self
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
        resolve::include_standard(&mut catalog);
        catalog
    }

    /// Isolate one declaration only when recovering validation diagnostics.
    fn plan_in(
        &self,
        catalog: &resolve::Catalog,
        root: Selection<'_>,
        at: &Span,
        family: bool,
    ) -> Result<Plan, Error> {
        let mut wrapper = parsing::LemmaSpec::new("#family".into());
        let scopes = if family {
            resolve::family(
                catalog,
                at,
                root,
                &ResourceLimits::representation(),
                &mut wrapper,
            )?
        } else {
            resolve::resolve_catalog(
                catalog,
                at,
                root,
                &ResourceLimits::representation(),
                resolve::RootSelection::Declaration,
            )?
        };
        let labels_for = |selected: &resolve::Scope| {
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
            Arc::new(labels)
        };
        let labels = scopes
            .iter()
            .enumerate()
            .filter(|(d, scope)| *d == scope.request_root)
            .map(|(d, scope)| (d, labels_for(scope)))
            .collect();
        let location = scopes[resolve::public_root(&scopes)].at.clone();
        let mut graph = lower::lower(&scopes)?;
        let bounds = std::mem::take(&mut graph.bounds);
        let mut formats = lower::display::Formats::default();
        let admitted = lower::emit(
            graph,
            scopes,
            location,
            &ResourceLimits::representation(),
            Some(&mut formats),
        )?;
        let execution = admitted.prepare().map_err(Error::Admission)?;
        Ok(Plan {
            catalog: self.clone(),
            formats: Arc::new(formats),
            bounds,
            labels,
            execution: Arc::new(execution),
        })
    }

    /// Plan and evaluate one request. For repeated evaluations, reuse [`Engine::plan`].
    pub fn evaluate<'a, 'b, 'c>(
        &self,
        spec: impl Into<SpecName<'a>>,
        effective_at: impl Into<Effective<'b>>,
        evaluation_at: impl Into<Effective<'c>>,
        data: Data,
    ) -> Result<Answer, Error> {
        self.plan(spec)?.evaluate(effective_at, evaluation_at, data)
    }
}

/// An input limit after resolving inheritance. The literal keeps its declared unit.
#[derive(Debug, Clone, PartialEq)]
pub struct Bound {
    /// Equality fails, including for endpoint bounds inherited from the element type.
    pub exclusive: bool,
    pub command: parsing::TypeConstraintCommand,
    pub value: parsing::ParsedValue,
}

impl std::fmt::Display for Bound {
    fn fmt(&self, f: &mut std::fmt::Formatter<'_>) -> std::fmt::Result {
        match (self.command, self.exclusive) {
            (parsing::TypeConstraintCommand::Lower, true) => write!(f, "lower: > {}", self.value),
            (parsing::TypeConstraintCommand::Upper, true) => write!(f, "upper: < {}", self.value),
            _ => write!(f, "{}: {}", self.command, self.value),
        }
    }
}

struct AnswerFormats {
    public: usize,
    execution: Arc<ExecutionPlan>,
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
        path: &[crate::runtime::Segment],
        input: Option<&[crate::runtime::Segment]>,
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

type Labels = Arc<indexmap::IndexMap<String, usize>>;
/// One prepared family, shared across independent evaluations.
pub struct Plan {
    catalog: Engine,
    formats: Arc<lower::display::Formats>,
    bounds: BTreeMap<(usize, usize), Option<Vec<Bound>>>,
    labels: BTreeMap<usize, Labels>,
    execution: Arc<ExecutionPlan>,
}

impl Plan {
    fn selection<'a>(&self, effective_at: impl Into<Effective<'a>>) -> Result<(u64, usize), Error> {
        let instant = effective_at.into().resolve()?.0;
        let public = self
            .execution
            .definition_at(instant)
            .ok_or(Error::Input(crate::runtime::RequestError::Selection))?;
        Ok((instant, public))
    }

    /// Inspect the common program with root member names for the requested date.
    pub fn analysis<'a>(
        &self,
        effective_at: impl Into<Effective<'a>>,
    ) -> Result<super::Analysis<'_>, Error> {
        let (_, public) = self.selection(effective_at)?;
        Ok(super::Analysis::new(
            &self.execution,
            public,
            &self.labels[&public],
        ))
    }

    /// The declaration in force at the requested instant.
    pub fn show<'a>(&self, effective_at: impl Into<Effective<'a>>) -> Result<&Spec, Error> {
        let (_, public) = self.selection(effective_at)?;
        Ok(self.spec_at_site(public))
    }

    /// Exclusive upper boundary of this declaration in its repository.
    pub fn effective_to<'date>(
        &self,
        effective_at: impl Into<crate::Effective<'date>>,
    ) -> Option<&parsing::DateTimeValue> {
        let (_, public) = self.selection(effective_at).ok()?;

        use std::ops::Bound::{Excluded, Unbounded};
        let identity = &self.execution.sources().definitions[public].identity;
        self.catalog
            .specs
            .get(&(identity.repository.clone(), identity.name.clone()))?
            .range((Excluded(identity.effective_from), Unbounded))
            .next()?
            .1
            .declaration
            .effective_from()
    }

    /// The selected declaration at a concrete instance path, including a list row.
    pub fn instance_spec<'date>(
        &self,
        effective_at: impl Into<crate::Effective<'date>>,
        path: &str,
    ) -> Option<&Spec> {
        self.spec_for_identity(self.identity_at(effective_at, path)?)
    }

    /// The selected declaration and public path of an evaluated instance,
    /// including rows created by rules with no corresponding input site.
    pub fn evaluated_instance(&self, outcome: &Outcome) -> Option<(&Spec, String)> {
        let (identity, path) = outcome.instance_details()?;
        Some((self.spec_for_identity(identity)?, path))
    }

    fn spec_at_site(&self, site: usize) -> &Spec {
        let id = &self.execution.sources().definitions[site].identity;
        self.spec_for_identity(id)
            .expect("BUG: planned site belongs to the catalog")
    }

    fn spec_for_identity(&self, identity: &crate::runtime::Identity) -> Option<&Spec> {
        if identity.repository.as_deref() == Some(resolve::STANDARD_REPO) {
            return Some(resolve::standard());
        }
        self.catalog
            .specs
            .get(&(identity.repository.clone(), identity.name.clone()))?
            .get(&identity.effective_from)
            .map(AsRef::as_ref)
    }

    /// The resolved scalar or range type of a root member.
    pub fn primitive<'date>(
        &self,
        effective_at: impl Into<crate::Effective<'date>>,
        member: &str,
    ) -> Option<parsing::PrimitiveKind> {
        let (_, public) = self.selection(effective_at).ok()?;

        self.primitive_at(public, member)
    }
    fn primitive_at(&self, public: usize, member: &str) -> Option<parsing::PrimitiveKind> {
        self.formats
            .primitives
            .get(&public)?
            .get(&member.to_ascii_lowercase())
            .copied()
    }

    /// The unambiguous measure name of a root member with a resolved amount unit.
    pub fn measure_name<'date>(
        &self,
        effective_at: impl Into<crate::Effective<'date>>,
        member: &str,
    ) -> Option<&str> {
        let (_, public) = self.selection(effective_at).ok()?;

        let label = *self.labels[&public].get(&member.to_ascii_lowercase())?;
        let lower::display::Format::Amount {
            measure,
            declaration,
            ..
        } = self.formats.styles.get(&(public, label))?.as_ref()
        else {
            return None;
        };
        if let Some(name) = declaration {
            return Some(name);
        }
        let mut names = self
            .formats
            .measure_names
            .iter()
            .filter_map(|((_, name), id)| (id == measure).then_some(name.as_str()));
        let first = names.next()?;
        names.all(|name| name == first).then_some(first)
    }

    /// Authored input guidance, or the description of its resolved primitive.
    pub fn help<'date>(
        &self,
        effective_at: impl Into<crate::Effective<'date>>,
        input: &str,
    ) -> Option<&str> {
        let (_, public) = self.selection(effective_at).ok()?;

        use parsing::{
            CommandArg, DataValue, ParsedValue, PrimitiveKind::*, TypeConstraintCommand,
        };
        let label = *self.labels[&public].get(&input.to_ascii_lowercase())?;
        let data = self.spec_at_site(public).declaration.data.get(label)?;
        if let DataValue::Definition {
            constraints: Some(commands),
            ..
        } = &data.value
        {
            for command in commands {
                if command.command == TypeConstraintCommand::Help {
                    if let [CommandArg::Literal(ParsedValue::Text(text))] = command.args.as_slice()
                    {
                        return Some(text);
                    }
                }
            }
        }
        Some(match self.primitive_at(public, input)? {
            Boolean => "Whether this holds (true or false).",
            Number => "A dimensionless number.",
            NumberRange => "The lower and upper bound of the number range.",
            Text => "A text value.",
            Measure => "A numeric amount in one of this type's units.",
            MeasureRange => "The lower and upper bound of the measure range.",
            Ratio => "A ratio in one of this type's units (e.g. percent).",
            RatioRange => "The lower and upper bound of the ratio range.",
            Date => "A date, or a date and time with optional timezone.",
            DateRange => "The start date and end date of the date range.",
            Time => "A time of day, with optional timezone.",
            TimeRange => "The start time and end time of the time range.",
        })
    }

    /// Static limits of a root input, including inherited endpoint bounds.
    /// Returns None for unknown members, rules or version-dependent limits.
    pub fn bounds<'date>(
        &self,
        effective_at: impl Into<crate::Effective<'date>>,
        input: &str,
    ) -> Option<&[Bound]> {
        let (_, public) = self.selection(effective_at).ok()?;

        let label = *self.labels[&public].get(&input.to_ascii_lowercase())?;
        self.spec_at_site(public).declaration.data.get(label)?;
        match self.bounds.get(&(public, label)) {
            Some(rows) => rows.as_deref(),
            None => Some(&[]),
        }
    }

    /// Select versions at `effective_at` and read `now` from `evaluation_at`.
    pub fn evaluate<'a, 'b>(
        &self,
        effective_at: impl Into<Effective<'a>>,
        evaluation_at: impl Into<Effective<'b>>,
        data: Data,
    ) -> Result<Answer, Error> {
        let (instant, public) = self.selection(effective_at)?;
        let clock = evaluation_at.into().resolve()?;
        let (input, supplied) = data.into_input(self, instant, public, clock)?;
        let answer = self
            .execution
            .evaluate_shared_at(instant, input)
            .map_err(Error::Input)?;
        Ok(Answer::new(
            Arc::new(AnswerFormats {
                public,
                execution: self.execution.clone(),
                plan: self.formats.clone(),
                supplied,
            }),
            answer,
            self.labels[&public].clone(),
        ))
    }
}
