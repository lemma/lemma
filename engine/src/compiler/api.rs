//! Source selection, immutable plans and independent answers.
mod answer;
mod data;
mod metadata;
use crate::DiagnosticKind as Code;
pub use metadata::InputKind;
mod rules;
mod schema;
mod validation;
pub(crate) use data::path_string;
pub mod decimal;
mod dependencies;
mod testing;
pub use answer::{
    Answer, Choice, Explanation, ExplanationGraph, InputPaths, ListPipeline, ListStage, Outcome,
    Requirement, Value, Violation,
};
pub use data::{Data, InputValue};
pub use testing::{TestFailure, TestResult};

use crate::compiler::{lower, parsing, resolve, Error, ResourceLimits, Selection};
use crate::runtime::{ExecutionPlan, Span};
use resolve::{Catalog, Family};
use std::{
    collections::{BTreeMap, BTreeSet},
    sync::{Arc, RwLock},
};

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
    Instant(jiff::Timestamp, jiff::tz::Offset),
}

impl Effective<'_> {
    fn zoned(value: &jiff::ZonedDateTime) -> Self {
        Self::Instant(value.timestamp(), value.offset())
    }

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
            Self::Instant(date, zone) => {
                let offset =
                    TimezoneValue::from_offset_seconds(zone.seconds()).ok_or_else(|| {
                        Error::InvalidValue {
                            path: "date".into(),
                            message: "expected a whole-minute UTC offset".into(),
                        }
                    })?;
                (
                    resolve::instant_at(jiff::tz::Offset::UTC.to_datetime(date), 0).map_err(
                        |message| Error::InvalidValue {
                            path: "date".into(),
                            message: message.into(),
                        },
                    )?,
                    DateGranularity::DateTime,
                    Some(offset),
                )
            }
        };
        Ok((instant, lower::display::Format::Date(precision, zone)))
    }
}

impl TryFrom<Effective<'_>> for jiff::Timestamp {
    type Error = Error;
    fn try_from(date: Effective<'_>) -> Result<Self, Error> {
        let instant = date.resolve()?.0;
        Ok(crate::runtime::date_at(instant as i64).expect("BUG: checked instant must be in range"))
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

impl From<jiff::Timestamp> for Effective<'_> {
    fn from(value: jiff::Timestamp) -> Self {
        Self::Instant(value, jiff::tz::Offset::UTC)
    }
}

impl From<&jiff::ZonedDateTime> for Effective<'_> {
    fn from(value: &jiff::ZonedDateTime) -> Self {
        Self::zoned(value)
    }
}

impl From<jiff::ZonedDateTime> for Effective<'_> {
    fn from(value: jiff::ZonedDateTime) -> Self {
        Self::zoned(&value)
    }
}

/// A specification name, optionally qualified by book.
pub struct SpecName<'a> {
    book: Option<&'a str>,
    name: &'a str,
}

impl<'a> From<&'a str> for SpecName<'a> {
    fn from(name: &'a str) -> Self {
        Self { book: None, name }
    }
}

impl<'a> From<(&'a str, &'a str)> for SpecName<'a> {
    fn from((book, name): (&'a str, &'a str)) -> Self {
        Self {
            book: Some(book),
            name,
        }
    }
}

/// One declaration, with its source document and declaration range.
#[derive(Clone)]
pub struct Spec {
    pub(super) variants: BTreeMap<usize, Spec>,
    /// Dependency bundle that supplied this declaration, if any.
    pub dependency: Option<String>,
    pub book: Option<String>,
    pub declaration: parsing::LemmaSpec,
    pub source: Arc<str>,
    pub location: Span,
}

/// Original document label and half-open range of a catalogue declaration.
#[derive(Debug, Clone, Copy, PartialEq, Eq, serde::Serialize)]
pub struct SpecSource<'a> {
    pub label: &'a str,
    pub start: parsing::SourcePosition,
    pub end: parsing::SourcePosition,
}

impl Spec {
    /// Authored spelling overrides for this version, independent of reference casing.
    pub fn declared_names(&self) -> &parsing::DeclaredNames {
        &self.declaration.declared
    }

    /// Location in the document supplied to the engine, including any test modifier.
    pub fn provenance(&self) -> SpecSource<'_> {
        let range = self
            .declaration
            .range
            .expect("BUG: catalogue declaration must have a source range");
        SpecSource {
            label: &self.location.file,
            start: range.start,
            end: range.end,
        }
    }
}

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
/// assert!(incomplete["net"].open().contains("income"));
/// # Ok::<(), Box<dyn std::error::Error>>(())
/// ```
pub struct Engine {
    specs: Arc<Catalog>,
    prepared: Arc<RwLock<Prepared>>,
    documents: usize,
    include_tests: bool,
}

// Shared by clones of one immutable catalog. A family may have been
// requested independently (including the standard library), so the number
// of plans cannot tell us whether the entire workspace passed validation.
#[derive(Default)]
struct Prepared {
    families: BTreeMap<Family, Plan>,
    validated: bool,
}

impl Engine {
    pub fn new() -> Self {
        Self::default()
    }

    /// Load local test specs alongside production declarations for development
    /// and test execution. Installed dependencies always exclude tests.
    pub fn with_tests() -> Self {
        Self {
            include_tests: true,
            ..Self::default()
        }
    }

    /// Check every loaded root at every boundary of its reachable composition.
    /// Independent field and binding errors are returned in source order.
    pub fn validate(&self) -> Result<(), Vec<Error>> {
        if self.is_validated() {
            return Ok(());
        }
        let errors: Vec<_> = self
            .validation_errors()
            .flat_map(|error| match error {
                Error::Multiple(errors) => errors,
                single => vec![single],
            })
            .collect();
        if errors.is_empty() {
            self.mark_validated();
            Ok(())
        } else {
            Err(errors)
        }
    }

    fn is_validated(&self) -> bool {
        self.prepared
            .read()
            .expect("BUG: poisoned plan cache")
            .validated
    }

    fn mark_validated(&self) {
        self.prepared
            .write()
            .expect("BUG: poisoned plan cache")
            .validated = true;
    }

    /// Replace a named document atomically. Previously prepared plans remain independent.
    pub fn replace(&mut self, label: &str, source: &str) -> Result<(), Error> {
        if self.is_validated() && self.unchanged_document(label, source) {
            // Keep the numbering of subsequent anonymous documents unchanged.
            self.documents += 1;
            return Ok(());
        }
        self.edit(label, Some(source))
    }

    fn unchanged_document(&self, label: &str, source: &str) -> bool {
        let mut matches = self
            .declarations()
            .filter(|spec| spec.location.file == label);
        let Some(first) = matches.next() else {
            return false;
        };
        // One parse shares its source across all its declarations. A label
        // can occur on several loads, and replacement removes all of them.
        first.source.as_ref() == source
            && matches.all(|spec| Arc::ptr_eq(&first.source, &spec.source))
    }

    /// Remove a document only when every remaining selection still plans.
    pub fn remove(&mut self, label: &str) -> Result<(), Error> {
        self.edit(label, None)
    }

    fn edit(&mut self, label: &str, source: Option<&str>) -> Result<(), Error> {
        let mut next = self.clone();
        let mut changed = BTreeSet::new();
        let mut dependency = None;
        Arc::make_mut(&mut next.specs).retain(|family, versions| {
            versions.retain(|_, spec| {
                let matches = spec.location.file == label;
                if matches {
                    changed.insert(family.clone());
                    dependency = spec.dependency.clone();
                }
                !matches
            });
            !versions.is_empty()
        });
        if changed.is_empty() {
            return Err(crate::compiler::error(
                Code::UnknownDocument,
                &Span {
                    file: label.into(),
                    start: 0,
                    end: 0,
                },
                "unknown source document",
            ));
        }
        if let Some(text) = source {
            next.load_document(dependency, (label, text).into(), changed)?;
        } else {
            next.invalidate(&changed);
        }
        if let Some(error) = next.validation_errors().next() {
            return Err(error);
        }
        next.mark_validated();
        *self = next;
        Ok(())
    }

    /// Add all declarations atomically. Imports resolve when selecting a plan.
    pub fn load<'a>(&mut self, document: impl Into<Document<'a>>) -> Result<(), Error> {
        self.load_document(None, document.into(), BTreeSet::new())
    }

    /// Load a dependency bundle. Its identifier supplies the book for
    /// unnamed sections. Explicit sections keep their declared book.
    pub fn load_in<'a>(
        &mut self,
        book: &str,
        document: impl Into<Document<'a>>,
    ) -> Result<(), Error> {
        let qualifier = parsing::parse_book_qualifier_str(book)
            .map_err(|error| Error::Parse(Box::new(error)))?;
        self.load_document(
            Some(qualifier.name.to_ascii_lowercase()),
            document.into(),
            BTreeSet::new(),
        )
    }

    fn load_document(
        &mut self,
        dependency: Option<String>,
        Document { label, source }: Document<'_>,
        mut changed: BTreeSet<Family>,
    ) -> Result<(), Error> {
        let file = format!("source-{}.lemma", self.documents + 1);
        let label = label.unwrap_or(&file);
        let origin = match &dependency {
            Some(id) if id == label => parsing::source::SourceType::Dependency(id.clone()),
            _ => parsing::source::SourceType::Path(std::path::PathBuf::from(label).into()),
        };
        let (program, parsed) = super::parse_document(
            label,
            source,
            &ResourceLimits::representation(),
            origin,
            self.include_tests && dependency.is_none(),
        )?;
        let additions = resolve::user_catalog(parsed, source, &program, dependency.as_deref())?;
        for (family, versions) in &additions {
            if let Some(book) = &family.0 {
                let first = self
                    .specs
                    .range((Some(book.clone()), String::new())..)
                    .next();
                if let Some(((owner, _), loaded)) = first {
                    let spec = loaded.values().next().expect("BUG: empty spec family");
                    if owner == &family.0 && spec.dependency != dependency {
                        let existing = spec.dependency.as_deref().unwrap_or("the workspace");
                        let added = versions.values().next().expect("BUG: empty spec family");
                        return Err(crate::compiler::error(
                            Code::ConflictingBook,
                            &added.location,
                            format!("book {book} already belongs to {existing}"),
                        ));
                    }
                }
            }
            if let Some(existing) = self.specs.get(family) {
                for (start, added) in versions {
                    if existing.values().next().is_some_and(|first| {
                        first.declaration.test_suite != added.declaration.test_suite
                    }) {
                        return Err(super::error(
                            Code::ConflictingDeclaration,
                            &added.location,
                            "A test spec and a production spec cannot share a name",
                        ));
                    }
                    if let Some(first) = existing.get(start) {
                        return Err(Error::DuplicateSpec {
                            name: added.declaration.name.clone(),
                            first: first.location.clone(),
                            second: added.location.clone(),
                        });
                    }
                }
            }
        }
        changed.extend(additions.keys().cloned());
        let specs = Arc::make_mut(&mut self.specs);
        for (family, versions) in additions {
            specs.entry(family).or_default().extend(versions);
        }
        self.invalidate(&changed);
        self.documents += 1;
        Ok(())
    }

    // A changed boundary can affect a consumer even if it never selected
    // the edited declaration itself. Invalidate the entire consulted family.
    fn invalidate(&mut self, changed: &BTreeSet<Family>) {
        let prepared = self.prepared.read().expect("BUG: poisoned plan cache");
        let families = prepared
            .families
            .iter()
            .filter(|(_, plan)| plan.dependencies.is_disjoint(changed))
            .map(|(family, plan)| {
                let mut retained = plan.clone();
                retained.catalog = self.specs.clone();
                (family.clone(), retained)
            })
            .collect();
        drop(prepared);
        self.prepared = Arc::new(RwLock::new(Prepared {
            families,
            validated: false,
        }));
    }

    /// Production declarations, without version selection.
    pub fn specs(&self) -> impl Iterator<Item = &Spec> {
        self.declarations().filter(|s| !s.declaration.test_suite)
    }

    fn declarations(&self) -> impl Iterator<Item = &Spec> {
        self.specs
            .values()
            .flat_map(|versions| versions.values().map(Arc::as_ref))
    }

    /// All versions in a named book, including the built-in Lemma library.
    pub fn specs_in<'a>(&'a self, book: &'a str) -> impl Iterator<Item = &'a Spec> {
        let book = book.to_ascii_lowercase();
        let standard = (book == resolve::STANDARD_BOOK).then(|| resolve::standard().as_ref());
        self.specs()
            .filter(move |s| s.book.as_ref() == Some(&book))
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
        let book = target.book.map(str::to_ascii_lowercase);
        if book.as_deref() == Some(resolve::STANDARD_BOOK)
            && name == resolve::standard().declaration.name
        {
            return Ok(resolve::standard());
        }
        let instant = Self::selection_instant(date)?;
        self.specs
            .get(&(book.clone(), name.clone()))
            .and_then(|versions| versions.range(..=Some(instant)).next_back())
            .map(|(_, spec)| spec.as_ref())
            .filter(|s| !s.declaration.test_suite)
            .ok_or(Error::SpecNotFound { book, name })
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

    /// One active declaration per book and name at the supplied instant.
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
                .filter(|s| !s.declaration.test_suite)
        }))
    }

    /// Prepare all versions of a root and its reachable dependencies once.
    pub fn plan<'a>(&self, spec: impl Into<SpecName<'a>>) -> Result<Plan, Error> {
        let SpecName { book, name } = spec.into();
        let family = (book.map(str::to_ascii_lowercase), name.to_ascii_lowercase());
        let at = Span {
            file: "selection".into(),
            start: 0,
            end: name.len(),
        };
        if self
            .specs
            .get(&family)
            .and_then(|v| v.values().next())
            .is_some_and(|s| s.declaration.test_suite)
        {
            return Err(Error::SpecNotFound {
                book: family.0,
                name: family.1,
            });
        }
        self.family_plan(&family, &at)
    }

    fn family_plan(&self, family: &Family, at: &Span) -> Result<Plan, Error> {
        if let Some(plan) = self
            .prepared
            .read()
            .expect("BUG: poisoned plan cache")
            .families
            .get(family)
        {
            return Ok(plan.clone());
        }
        let book = family.0.as_deref();
        let name = &family.1;
        let start = resolve::first_start(&self.specs, book, name, None)?;
        let root = Selection {
            book,
            name,
            instant: start.unwrap_or(0),
        };
        let plan = self.plan_in(root, at, true)?;
        let mut prepared = self.prepared.write().expect("BUG: poisoned plan cache");
        Ok(prepared
            .families
            .entry(family.clone())
            .or_insert(plan)
            .clone())
    }

    /// Isolate one declaration only when recovering validation diagnostics.
    fn plan_in(&self, root: Selection<'_>, at: &Span, family: bool) -> Result<Plan, Error> {
        let mut wrapper = parsing::LemmaSpec::new("#family".into());
        let mut resolution = resolve::Resolution::new(&self.specs);
        let scopes = if family {
            let resources = ResourceLimits::representation();
            resolve::family(&mut resolution, at, root, &resources, &mut wrapper)?
        } else {
            resolve::resolve_catalog(
                &mut resolution,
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
                // Recursive self bindings supply row arguments and have no root outcome.
                .filter(|&(_, &label)| selected.recursive_template != Some(label))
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
        let mut formats = lower::display::Formats {
            element_bounds: std::mem::take(&mut graph.element_bounds),
            ..Default::default()
        };
        let admitted = lower::emit(
            graph,
            scopes,
            location,
            &ResourceLimits::representation(),
            Some(&mut formats),
        )?;
        let execution = admitted.prepare().map_err(Error::Admission)?;
        Ok(Plan {
            catalog: self.specs.clone(),
            dependencies: Arc::new(resolution.dependencies()),
            formats: Arc::new(formats),
            bounds: Arc::new(bounds),
            labels: Arc::new(labels),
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
    labels: Labels,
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
        self.supplied.get(self.supplied.find(path)?, input?)
    }
}

type Labels = Arc<indexmap::IndexMap<String, usize>>;
/// One prepared family, shared across independent evaluations.
#[derive(Clone)]
pub struct Plan {
    catalog: Arc<Catalog>,
    dependencies: Arc<BTreeSet<Family>>,
    formats: Arc<lower::display::Formats>,
    bounds: Arc<lower::Bounds>,
    labels: Arc<BTreeMap<usize, Labels>>,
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

    /// Exclusive upper boundary of this declaration in its book.
    pub fn effective_to<'date>(
        &self,
        effective_at: impl Into<crate::Effective<'date>>,
    ) -> Option<&parsing::DateTimeValue> {
        let (_, public) = self.selection(effective_at).ok()?;

        use std::ops::Bound::{Excluded, Unbounded};
        let identity = &self.execution.sources().definitions[public].identity;
        self.catalog
            .get(&(identity.book.clone(), identity.name.clone()))?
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
        if identity.book.as_deref() == Some(resolve::STANDARD_BOOK) {
            return Some(resolve::standard());
        }
        let (owner, list) = match identity.name.strip_prefix(crate::runtime::VARIANT_PREFIX) {
            Some(name) => {
                let (label, owner) = name.split_once('.')?;
                (owner.to_owned(), Some(label.parse::<usize>().ok()?))
            }
            None => (identity.name.clone(), None),
        };
        let spec = self
            .catalog
            .get(&(identity.book.clone(), owner))?
            .get(&identity.effective_from)?;
        match list {
            Some(label) => spec.variants.get(&label),
            None => Some(spec.as_ref()),
        }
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

        let label = *self.labels[&public].get(&input.to_ascii_lowercase())?;
        self.member_help((public, label), self.primitive_at(public, input))
    }

    fn member_help(
        &self,
        (site, label): (usize, usize),
        kind: Option<parsing::PrimitiveKind>,
    ) -> Option<&str> {
        use parsing::{
            CommandArg, DataValue, ParsedValue, PrimitiveKind::*, TypeConstraintCommand,
        };
        let data = self.spec_at_site(site).declaration.data.get(label)?;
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
        Some(match kind? {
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
    /// For lists, minimum and maximum limit the number of rows.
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
        let (input, supplied, numbers) = data.into_input(self, instant, public, clock)?;
        let answer = self
            .execution
            .deferred_at(instant, input)
            .map_err(|error| numbers.error(error))?;
        Ok(Answer::new(
            Arc::new(AnswerFormats {
                public,
                labels: self.labels[&public].clone(),
                execution: self.execution.clone(),
                plan: self.formats.clone(),
                supplied,
            }),
            answer,
        ))
    }
}

#[cfg(test)]
mod tests {
    use super::{Arc, Data, Engine};

    #[test]
    fn temporal_answers_preserve_values_violations_and_explanations_in_any_read_order() {
        let mut engine = Engine::new();
        engine
            .load(
                "spec tariff
data quantity: number
rule fee: quantity * 2
spec bill 2025
uses tariff
rule total: tariff.fee
rule discount: 10
spec bill 2026
uses tariff
rule discount: 15
rule total: tariff.fee + 1",
            )
            .unwrap();
        let plan = engine.plan("bill").unwrap();
        for (year, discount, total) in [("2025", 10, 6), ("2026", 15, 7)] {
            for complete in [true, false] {
                let evaluate = || {
                    let data = if complete {
                        crate::data! {"tariff.quantity": 3}
                    } else {
                        Data::new()
                    };
                    plan.evaluate(year, year, data).unwrap()
                };
                let selected = evaluate();
                let result = &selected["total"];
                if complete {
                    assert_eq!(*result, total);
                } else {
                    assert_eq!(result.violations().len(), 1);
                }
                let trace = serde_json::to_vec(result.explain()).unwrap();
                assert_eq!(selected["discount"], discount);
                let reversed = evaluate();
                assert_eq!(reversed["discount"], discount);
                let nested = reversed.get("tariff.fee").unwrap();
                if complete {
                    assert_eq!(nested, 6);
                } else {
                    assert_eq!(nested.violations().len(), 1);
                }
                assert_eq!(
                    serde_json::to_vec(reversed["total"].explain()).unwrap(),
                    trace
                );
                assert_eq!(
                    serde_json::to_vec(&selected).unwrap(),
                    serde_json::to_vec(&reversed).unwrap()
                );
            }
        }
    }

    #[test]
    fn unchanged_catalog_preserves_prepared_rows_until_a_boundary_moves() {
        let rates = "spec tariff\nrule rate: 2\nspec tariff 2025-06-01\nrule rate: 3";
        let shop = "spec item
uses tariff
data price: number
rule amount: price * tariff.rate
spec shop
uses item
uses original: item 2025-01-01
rule current_items: item list -> add price: 5
rule original_items: original list -> add price: 5
rule total: current_items -> sum amount
rule previous: original_items -> sum amount";
        let mut engine = Engine::new();
        engine.load(("rates.lemma", rates)).unwrap();
        engine.load(("shop.lemma", shop)).unwrap();
        engine.validate().unwrap();
        let original = engine.plan("shop").unwrap();
        engine.replace("rates.lemma", rates).unwrap();
        let reused = engine.plan("shop").unwrap();
        assert!(Arc::ptr_eq(&original.catalog, &reused.catalog));
        assert!(Arc::ptr_eq(&original.execution, &reused.execution));

        engine
            .replace("rates.lemma", &rates.replace("2025-06-01", "2025-07-01"))
            .unwrap();
        let updated = engine.plan("shop").unwrap();
        assert!(!Arc::ptr_eq(&updated.execution, &original.execution));
        for (day, first, second) in [
            ("2025-06-01", 15, 10),
            ("2025-07-01", 15, 15),
            ("2025-05-31", 10, 10),
        ] {
            for (plan, expected) in [(&original, first), (&updated, second)] {
                let answer = plan.evaluate(day, "2026", Data::new()).unwrap();
                assert_eq!(answer["total"], expected);
                assert_eq!(answer["previous"], 10);
            }
        }
        engine.load("spec stock\nrule quantity: 3").unwrap();
        assert_eq!(
            engine
                .plan("stock")
                .unwrap()
                .show("2026")
                .unwrap()
                .location
                .file,
            "source-5.lemma"
        );
    }

    #[test]
    fn identical_text_still_checks_pending_edits_and_repeated_labels() {
        let rates = "spec tariff\nrule rate: 2";
        let mut engine = Engine::new();
        engine.load(("rates.lemma", rates)).unwrap();
        engine.validate().unwrap();
        engine
            .load((
                "bill.lemma",
                "spec bill\nuses tariff\nrule fee: tariff.levy",
            ))
            .unwrap();
        let error = engine.replace("rates.lemma", rates).unwrap_err();
        let super::Error::Source(issue) = error else {
            panic!("expected a missing levy, got {error:?}");
        };
        let at = issue.source.unwrap();
        let message = issue.message;
        assert_eq!(at.file, "bill.lemma");
        assert!(message.contains("levy"));
        engine.remove("bill.lemma").unwrap();

        engine
            .load(("rates.lemma", "spec tariff 2026\nrule rate: 3"))
            .unwrap();
        engine.validate().unwrap();
        engine.replace("rates.lemma", rates).unwrap();
        assert_eq!(engine.specs().count(), 1);
        assert_eq!(
            engine
                .evaluate("tariff", "2026", "2026", Data::new())
                .unwrap()["rate"],
            2
        );
    }

    #[test]
    fn failed_validation_rechecks_diagnostics_after_a_new_dependency_boundary() {
        let invoice = "spec invoice 2025\nuses tariff\nrule fee: tariff.rate";
        let rates = "spec tariff 2025\nrule rate: 3";
        let revision = "spec tariff 2026\nrule levy: 4";
        let mut engine = Engine::new();
        engine.load(("rates.lemma", rates)).unwrap();
        engine.load(("invoice.lemma", invoice)).unwrap();
        engine.validate().unwrap();
        let original = engine.clone();
        let saved = engine.plan("invoice").unwrap();

        engine.load(("revision.lemma", revision)).unwrap();
        // An explicitly prepared standard family cannot stand in for the
        // invoice that the new boundary invalidated.
        engine.plan(("lemma", "units")).unwrap();
        engine.plan("tariff").unwrap();
        let mut fresh = Engine::new();
        fresh.load(("rates.lemma", rates)).unwrap();
        fresh.load(("invoice.lemma", invoice)).unwrap();
        fresh.load(("revision.lemma", revision)).unwrap();
        let diagnostics = fresh.validate().unwrap_err();
        let [super::Error::Source(issue)] = diagnostics.as_slice() else {
            panic!("expected a missing rate at the new boundary, got {diagnostics:?}");
        };
        let at = issue.source.as_ref().unwrap();
        let message = &issue.message;
        assert_eq!(at.file, "invoice.lemma");
        assert!(message.contains("rate"));
        for _ in 0..2 {
            let errors = engine.validate().unwrap_err();
            let [super::Error::Source(issue)] = errors.as_slice() else {
                panic!("expected the same missing rate, got {errors:?}");
            };
            let site = issue.source.as_ref().unwrap();
            let detail = &issue.message;
            assert_eq!((site, detail), (at, message));
        }
        original.validate().unwrap();
        assert!(Arc::ptr_eq(
            &saved.execution,
            &original.plan("invoice").unwrap().execution
        ));
        engine.remove("revision.lemma").unwrap();
        engine.validate().unwrap();
        assert_eq!(
            engine
                .evaluate("invoice", "2027", "2027", Data::new())
                .unwrap()["fee"],
            3
        );
    }

    #[test]
    fn unrelated_edits_reuse_plans_and_failed_edits_preserve_the_snapshot() {
        let mut engine = Engine::new();
        engine
            .load(("rates.lemma", "spec tariff\nrule rate: 3"))
            .unwrap();
        engine
            .load((
                "invoice.lemma",
                "spec invoice\nuses tariff\nrule fee: tariff.rate",
            ))
            .unwrap();
        let invoice = engine.plan("invoice").unwrap();
        let mut edited = engine.clone();
        edited
            .load(("stock.lemma", "spec stock\nrule quantity: 20"))
            .unwrap();
        edited
            .replace("stock.lemma", "spec stock\nrule quantity: 15")
            .unwrap();
        let retained = edited.plan("invoice").unwrap();
        assert!(Arc::ptr_eq(&retained.execution, &invoice.execution));
        assert!(Arc::ptr_eq(&retained.catalog, &edited.specs));
        edited.remove("stock.lemma").unwrap();
        assert!(edited.remove("rates.lemma").is_err());
        assert!(edited
            .replace("rates.lemma", "spec tariff\nrule levy: 4")
            .is_err());
        let plan = edited.plan("invoice").unwrap();
        assert!(Arc::ptr_eq(&plan.execution, &invoice.execution));
        assert_eq!(
            plan.evaluate("2026", "2026", Data::new()).unwrap()["fee"],
            3
        );
    }

    #[test]
    fn removal_rechecks_the_predecessor_of_a_pinned_selection() {
        let mut engine = Engine::new();
        engine
            .load(("base.lemma", "spec tariff 2025\nrule levy: 2"))
            .unwrap();
        engine
            .load(("revision.lemma", "spec tariff 2026\nrule rate: 3"))
            .unwrap();
        engine
            .load((
                "bill.lemma",
                "spec bill 2025\nuses tariff 2026-01-01\nrule fee: tariff.rate",
            ))
            .unwrap();
        engine.validate().unwrap();
        let original = engine.plan("bill").unwrap();
        let error = engine.remove("revision.lemma").unwrap_err();
        let super::Error::Source(issue) = error else {
            panic!("expected an invalid rate reference, got {error:?}");
        };
        let at = issue.source.unwrap();
        assert_eq!(at.file, "bill.lemma");
        assert!(Arc::ptr_eq(
            &original.execution,
            &engine.plan("bill").unwrap().execution
        ));
        engine
            .replace("base.lemma", "spec tariff 2025\nrule rate: 2")
            .unwrap();
        engine.remove("revision.lemma").unwrap();
        assert_eq!(
            engine
                .evaluate("bill", "2027", "2027", Data::new())
                .unwrap()["fee"],
            2
        );
        assert_eq!(
            original.evaluate("2027", "2027", Data::new()).unwrap()["fee"],
            3
        );
    }

    #[test]
    fn validated_family_is_shared_only_with_its_catalog_snapshot() {
        let mut engine = Engine::new();
        engine
            .load(
                "spec tariff
rule rate: 3
spec line
uses tariff
rule price: tariff.rate * 2
spec bill
uses line
rule total: line.price",
            )
            .unwrap();
        engine.validate().unwrap();
        let validated = engine.prepared.read().unwrap().families[&(None, "bill".into())]
            .execution
            .clone();
        let original = engine.plan("BILL").unwrap();
        assert!(Arc::ptr_eq(&validated, &original.execution));

        let mut updated = engine.clone();
        updated
            .load(("tariff.lemma", "spec tariff 2027\nrule rate: 5"))
            .unwrap();
        let revised = updated.plan("bill").unwrap();
        assert_eq!(
            revised.evaluate("2026", "2027", Data::new()).unwrap()["total"],
            6
        );
        assert_eq!(
            revised.evaluate("2027", "2027", Data::new()).unwrap()["total"],
            10
        );
        assert_eq!(
            original.evaluate("2027", "2027", Data::new()).unwrap()["total"],
            6
        );
        assert!(Arc::ptr_eq(
            &validated,
            &engine.plan("bill").unwrap().execution
        ));

        updated
            .replace("tariff.lemma", "spec tariff 2027\nrule rate: 7")
            .unwrap();
        assert_eq!(
            updated
                .evaluate("bill", "2027", "2027", Data::new())
                .unwrap()["total"],
            14
        );
        updated.remove("tariff.lemma").unwrap();
        assert_eq!(
            updated
                .evaluate("bill", "2027", "2027", Data::new())
                .unwrap()["total"],
            6
        );
    }
}
