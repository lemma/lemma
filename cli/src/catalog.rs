//! Public book and version listings, in the engine's selection order.
use lemma_engine::parsing::{DateTimeValue, SpecRef};
use lemma_engine::Engine;
use serde::Serialize;
use std::collections::BTreeMap;
use std::fmt::Write;

#[derive(Serialize)]
pub struct Book<'a> {
    #[serde(skip_serializing_if = "Option::is_none")]
    pub book: Option<&'a str>,
    pub specs: Vec<Version<'a>>,
}

#[derive(Serialize)]
pub struct Version<'a> {
    #[serde(skip_serializing_if = "lemma_engine::parsing::DeclaredNames::is_empty")]
    pub declared: &'a lemma_engine::parsing::DeclaredNames,
    #[serde(skip_serializing_if = "Option::is_none")]
    pub source: Option<lemma_engine::SpecSource<'a>>,
    pub name: &'a str,
    #[serde(skip_serializing_if = "Option::is_none")]
    pub effective_from: Option<&'a DateTimeValue>,
    #[serde(skip_serializing_if = "Option::is_none")]
    pub effective_to: Option<&'a DateTimeValue>,
    #[serde(skip_serializing_if = "Vec::is_empty")]
    pub dependencies: Vec<Dependency<'a>>,
}

#[derive(Serialize)]
pub struct Dependency<'a> {
    #[serde(skip_serializing_if = "Option::is_none")]
    pub book: Option<&'a str>,
    pub name: &'a str,
    #[serde(skip_serializing_if = "Option::is_none")]
    pub effective: Option<&'a DateTimeValue>,
}

impl<'a> From<&'a SpecRef> for Dependency<'a> {
    fn from(target: &'a SpecRef) -> Self {
        Self {
            book: target.book.as_ref().map(|book| book.name.as_str()),
            name: &target.name,
            effective: target.effective.as_ref(),
        }
    }
}

pub fn books(engine: &Engine, all: bool) -> Vec<Book<'_>> {
    // Server listings must not disclose paths on the host filesystem.
    collect_books(engine, all, false)
}

fn collect_books(engine: &Engine, all: bool, include_sources: bool) -> Vec<Book<'_>> {
    let mut groups = BTreeMap::<Option<&str>, Vec<Version>>::new();
    groups.insert(None, Vec::new());
    let local = engine
        .specs()
        .filter(|spec| all || spec.dependency.is_none());
    let standard = engine.specs_in("lemma").filter(|_| all);
    for spec in local.chain(standard) {
        let versions = groups.entry(spec.book.as_deref()).or_default();
        let declaration = &spec.declaration;
        if let Some(previous) = versions.last_mut() {
            if previous.name == declaration.name {
                previous.effective_to = declaration.effective_from();
            }
        }
        versions.push(Version {
            declared: spec.declared_names(),
            source: include_sources.then(|| spec.provenance()),
            name: &declaration.name,
            effective_from: declaration.effective_from(),
            effective_to: None,
            dependencies: declaration
                .data
                .iter()
                .filter_map(|data| data.value.uses_spec_ref().map(Dependency::from))
                .collect(),
        });
    }
    groups
        .into_iter()
        .map(|(book, specs)| Book { book, specs })
        .collect()
}

/// Ordered source labels supplied by a host SDK.
#[derive(Clone, Default)]
pub struct DocumentOrder {
    labels: indexmap::IndexSet<String>,
    sequence: usize,
}

impl DocumentOrder {
    pub fn contains(&self, label: &str) -> bool {
        self.labels.contains(label)
    }

    pub fn remove(&mut self, label: &str) {
        self.labels.shift_remove(label);
    }

    /// Commit a batch only when every document loads.
    pub fn load_many(
        &mut self,
        engine: &mut Engine,
        sources: Vec<(String, String)>,
    ) -> Result<(), lemma_engine::Error> {
        let mut next = engine.clone();
        let mut order = self.clone();
        let errors: Vec<_> = sources
            .into_iter()
            .filter_map(|(label, code)| order.load(&mut next, Some(&label), &code).err())
            .collect();
        if !errors.is_empty() {
            return Err(lemma_engine::Error::Multiple(errors));
        }
        *engine = next;
        *self = order;
        Ok(())
    }

    /// Register the origin only after the engine has accepted the document.
    pub fn load(
        &mut self,
        engine: &mut Engine,
        label: Option<&str>,
        code: &str,
    ) -> Result<(), lemma_engine::Error> {
        use lemma_engine::parsing::source::SourceType;
        let mut next = self.sequence + 1;
        let generated;
        let label = match label {
            Some(label) => label,
            None => {
                generated = loop {
                    let name = format!("source-{next}.lemma");
                    if !self.contains(&name) {
                        break name;
                    }
                    next += 1;
                };
                &generated
            }
        };
        if self.contains(label) {
            return Err(lemma_engine::Error::DuplicateDocument {
                path: label.to_owned(),
            });
        }
        match SourceType::from_binding_label(label)
            .map_err(|message| lemma_engine::Error::invalid_argument(message, Some("sources")))?
        {
            SourceType::Dependency(id) => engine.load_in(&id, (label, code)),
            _ => engine.load((label, code)),
        }?;
        self.labels.insert(label.to_owned());
        self.sequence = next;
        Ok(())
    }
}

/// Keep editions chronological within each spec family. The family's first
/// declaration determines its position in the host's document order.
pub fn in_document_order<'a>(engine: &'a Engine, documents: &DocumentOrder) -> Vec<Book<'a>> {
    let mut groups = collect_books(engine, true, true);
    let mut order = BTreeMap::new();
    for spec in engine.specs() {
        let document = documents
            .labels
            .get_index_of(&spec.location.file)
            .expect("BUG: missing source document for loaded spec");
        let position = (document, spec.location.start);
        let name = (spec.book.as_deref(), spec.declaration.name.as_str());
        let first = order.entry(name).or_insert(position);
        *first = (*first).min(position);
    }
    for group in &mut groups {
        group
            .specs
            .sort_by_key(|spec| order.get(&(group.book, spec.name)).copied());
    }
    groups
}

pub fn listing(books: &[Book], all: bool) -> String {
    let mut output = String::new();
    for group in books.iter().filter(|group| !group.specs.is_empty()) {
        if !output.is_empty() {
            output.push('\n');
        }
        let indent = if let Some(book) = group.book {
            writeln!(output, "{book}").unwrap();
            "  "
        } else {
            ""
        };
        for version in &group.specs {
            write!(output, "{indent}{}", version.name).unwrap();
            if version.effective_from.is_some() || version.effective_to.is_some() {
                output.push(' ');
            }
            if let Some(start) = version.effective_from {
                write!(output, "{start}").unwrap();
            }
            if let Some(end) = version.effective_to {
                write!(output, "...{end}").unwrap();
            }
            output.push('\n');
            if !all {
                for target in &version.dependencies {
                    write!(output, "{indent}  ").unwrap();
                    if let Some(book) = target.book {
                        write!(output, "{book} ").unwrap();
                    }
                    output.push_str(target.name);
                    if let Some(date) = target.effective {
                        write!(output, " {date}").unwrap();
                    }
                    output.push('\n');
                }
            }
        }
    }
    output
}

pub fn workspace_names(engine: &Engine) -> std::collections::BTreeSet<&str> {
    engine
        .specs()
        .filter(|spec| spec.book.is_none())
        .map(|spec| spec.declaration.name.as_str())
        .collect()
}

pub fn show_text(plan: &crate::evaluation::Target) -> String {
    use std::fmt::Write;
    let mut output = String::new();
    let selected = plan.spec();
    let spec = &selected.declaration;
    writeln!(output, "{}", spec.name).unwrap();
    if let Some(commentary) = &spec.commentary {
        writeln!(output, "{commentary}").unwrap();
    }
    writeln!(output, "\nData").unwrap();
    for field in &spec.data {
        let span = field.source_location.span;
        writeln!(output, "{}", &selected.source[span.start..span.end]).unwrap();
    }
    writeln!(output, "\nRules").unwrap();
    for rule in &spec.rules {
        let span = rule.source_location.span;
        writeln!(output, "{}", &selected.source[span.start..span.end]).unwrap();
    }
    output
}
