//! Index declarations by identity. Expand the selected use tree iteratively.
//! Each occurrence gets a definition so argument ranks stay local to its caller.
use super::instances::{self, copied_use, receiving_row, typed_list};
use super::{error, Error, Selection, Spec};
use crate::compiler::parsing::arena::ExprId;
use crate::compiler::parsing::{
    DataValue, DateTimeValue, Expression, LemmaRule, LemmaSpec, ParseResult, Reference, Source,
    UsesBinding, UsesBindingRhs,
};
use crate::runtime::Span;
use crate::DiagnosticKind as Code;
use std::collections::{BTreeMap, BTreeSet};
use std::sync::Arc;

fn missing_row_import(at: &Span, name: &str) -> Error {
    let mut issue = crate::Diagnostic::at_source(
        Code::UnknownListElement,
        at.clone(),
        format!("Unknown list element {name}."),
    );
    issue.help = Some(format!("Declare uses {name} or use its local import name."));
    issue.into()
}

pub(super) fn span(source: &Source) -> Span {
    Span {
        file: source.source_type.to_string(),
        start: source.span.start,
        end: source.span.end,
    }
}

pub(super) use crate::runtime::END_OF_DATES as END;

pub(super) fn instant(t: &DateTimeValue, at: &Span) -> Result<u64, Error> {
    let date = t
        .civil()
        .ok_or_else(|| error(Code::InvalidSelection, at, "invalid selection date"))?;
    let offset = t
        .timezone
        .as_ref()
        .map_or(0, |z| i64::from(z.offset_minutes));
    instant_at(date, offset).map_err(|message| error(Code::InvalidSelection, at, message))
}

pub(super) fn instant_at(date: jiff::civil::DateTime, offset: i64) -> Result<u64, &'static str> {
    if date.subsec_nanosecond() % 1000 != 0 {
        return Err("selection requires a date with microsecond precision");
    }
    u64::try_from(
        date.duration_since(crate::runtime::ORIGIN).as_micros() - i128::from(offset) * 60_000_000,
    )
    .ok()
    .filter(|n| *n < END)
    .ok_or("selection date outside the supported range")
}

#[derive(Clone)]
pub(super) struct Scope<'a> {
    pub spec: &'a LemmaSpec,
    pub variants: Option<&'a BTreeMap<usize, Spec>>,
    pub variant_list: Option<usize>,
    pub variant_rows: BTreeMap<usize, Vec<usize>>,
    /// The declaration owning request inputs and local measure identities.
    pub request_root: usize,
    /// The import name shared by consumers in this book. List elements stay local.
    pub global_alias: Option<&'a str>,
    pub book: Option<String>,
    pub effective: Option<u64>,
    pub at: Span,
    pub labels: BTreeMap<&'a str, usize>,
    pub children: BTreeMap<usize, usize>,
    pub expanded_bindings: BTreeMap<usize, Vec<UsesBinding>>,
    pub alternatives: BTreeMap<usize, Vec<(Option<u64>, usize)>>,
    pub rows: BTreeMap<usize, usize>,
    pub forwarded_rows: BTreeMap<usize, usize>,
    // A written list uses its first row as the handle for the complete selection.
    pub catalog_versions: Vec<(Option<u64>, usize)>,
    /// The row definitions of the lists that rules give.
    pub catalogs: BTreeMap<usize, Vec<usize>>,
    // Instance-valued rules, resolved after list argument forwarding.
    pub row_results: BTreeMap<usize, Vec<usize>>,
    /// The row definition of each list type (`tariff list`) in a rule, by the name it uses.
    pub typed_rows: BTreeMap<(usize, &'a str), usize>,
    /// The row definitions of the named instances that a rule adds to lists of other specs.
    pub named_rows: BTreeMap<usize, Vec<usize>>,
    pub keyed_rows: BTreeSet<usize>,
    pub fallback: BTreeMap<usize, Vec<(Span, usize, Option<usize>)>>,
    pub fields: Vec<usize>,
    pub book_rows: BTreeSet<usize>,
    pub recursive_template: Option<usize>,
    pub templates: BTreeMap<usize, usize>,
    pub direct_templates: BTreeMap<usize, usize>,
    pub fixed_templates: BTreeMap<usize, usize>,
    /// Members of this scope's imports that a consumer binds.
    pub bound: Vec<(crate::compiler::parsing::Reference, Span)>,
    pub storage: Option<usize>,
    pub mapped_children: BTreeMap<usize, usize>,
    pub selection_storage: bool,
    pub selection_inputs: BTreeMap<usize, (usize, usize)>,
    pub selected_defaults: BTreeSet<usize>,
    pub row_candidates: BTreeMap<usize, usize>,
    pub open_fields: Option<BTreeSet<usize>>,
    pub parent: Option<usize>,
    pub key: u64,
    pub next: Option<u64>,
    follows: bool,
    window: Option<(u64, Option<u64>)>,
}

pub(super) type Family = (Option<String>, String);
type Versions = BTreeMap<Option<u64>, Arc<Spec>>;
pub(super) type Catalog = BTreeMap<Family, Versions>;

/// Keep every family consulted while resolving a plan, including absent
/// row names and declarations inspected only to discover temporal boundaries.
pub(super) struct Resolution<'a> {
    specs: &'a Catalog,
    lookups: BTreeMap<Family, Option<&'a Versions>>,
}

impl<'a> Resolution<'a> {
    pub fn new(specs: &'a Catalog) -> Self {
        Self {
            specs,
            lookups: Default::default(),
        }
    }

    fn versions(&mut self, book: Option<&str>, name: &str) -> Option<&'a Versions> {
        *self
            .lookups
            .entry((book.map(str::to_owned), name.to_owned()))
            .or_insert_with_key(|key| book_catalog(self.specs, book).get(key))
    }

    pub fn dependencies(self) -> BTreeSet<Family> {
        self.lookups.into_keys().collect()
    }
}

fn book_catalog<'a>(catalog: &'a Catalog, book: Option<&str>) -> &'a Catalog {
    if book == Some(STANDARD_BOOK) {
        standard_catalog()
    } else {
        catalog
    }
}

fn unknown_spec(
    catalog: &Catalog,
    book: Option<&str>,
    name: &str,
    at: Option<&Span>,
    consumer: Option<&LemmaSpec>,
) -> Error {
    let message = match consumer {
        Some(owner) => format!("Spec '{}' requires the unknown spec '{name}'.", owner.name),
        None => format!("Unknown spec '{name}'."),
    };
    if let Some(book) = book {
        if !book_catalog(catalog, Some(book))
            .keys()
            .any(|(loaded, _)| loaded.as_deref() == Some(book))
        {
            return Error::MissingBook {
                at: at.cloned(),
                book: book.to_owned(),
                name: name.to_owned(),
                message: format!("Book '{book}' is not loaded. Load it to use spec '{name}'."),
            };
        }
    }
    match at {
        Some(at) => error(
            Code::UnknownSpec {
                book: book.map(str::to_owned),
                spec: name.to_owned(),
            },
            at,
            message,
        ),
        None => Error::SpecNotFound {
            book: book.map(str::to_owned),
            name: name.to_owned(),
        },
    }
}

fn select<'a>(
    catalog: &mut Resolution<'a>,
    book: Option<&str>,
    name: &str,
    key: u64,
    at: &Span,
    parent: Option<usize>,
    consumer: Option<&LemmaSpec>,
) -> Result<Scope<'a>, Error> {
    let Some(versions) = catalog.versions(book, name) else {
        let source = (parent.is_some() || consumer.is_some()).then_some(at);
        return Err(unknown_spec(catalog.specs, book, name, source, consumer));
    };
    let Some((&effective, spec)) = versions.range(..=Some(key)).next_back() else {
        if let Some(spec) = consumer {
            let (_, first) = versions
                .first_key_value()
                .expect("BUG: a family has a declaration");
            let start = first
                .declaration
                .effective_from
                .as_ref()
                .expect("BUG: an undated dependency covers every instant");
            let owner = &spec.name;
            let message = match spec.effective_from.as_ref() {
                None => format!("'{owner}' depends on '{name}', but '{owner}' has no effective date and the first '{name}' starts at {start}."),
                Some(date) => format!("'{owner}' starts at {date}, but no version of '{name}' is active until {start}."),
            };
            return Err(Error::DependencyGap {
                at: at.clone(),
                message,
                suggestion: format!("Give '{owner}' an effective_from on or after {start}, or add a '{name}' without effective_from."),
            });
        }
        return Err(error(
            Code::NoEffectiveVersion,
            at,
            format!("no effective version of {name}"),
        ));
    };
    if spec.declaration.test_suite && (parent.is_some() || consumer.is_some()) {
        return Err(error(
            Code::InvalidImport,
            at,
            format!("Test spec '{name}' cannot be imported"),
        ));
    }
    let mut scope = Scope::new(
        &spec.declaration,
        spec.book.clone(),
        effective,
        &spec.location,
        parent,
        key,
    )?;
    scope.variants = Some(&spec.variants);
    scope.next = versions
        .range((
            std::ops::Bound::Excluded(Some(key)),
            std::ops::Bound::Unbounded,
        ))
        .next()
        .and_then(|(date, _)| *date);
    Ok(scope)
}

pub(super) fn properties(spec: &LemmaSpec) -> impl Iterator<Item = (&String, &Source)> {
    spec.data
        .iter()
        .map(|d| (&d.reference.name, &d.source_location))
        .chain(spec.rules.iter().map(|r| (&r.name, &r.source_location)))
}

impl<'a> Scope<'a> {
    pub fn new(
        spec: &'a LemmaSpec,
        book: Option<String>,
        effective: Option<u64>,
        location: &Span,
        parent: Option<usize>,
        key: u64,
    ) -> Result<Self, Error> {
        let mut labels = BTreeMap::new();
        for (i, (name, loc)) in properties(spec).enumerate() {
            if let Some(first) = labels.insert(name.as_str(), i) {
                let original = match spec.data.get(first) {
                    Some(data) => &data.source_location,
                    None => &spec.rules[first - spec.data.len()].source_location,
                };
                let (original, loc) = if loc.span.start < original.span.start {
                    (loc, original)
                } else {
                    (original, loc)
                };
                let mut issue = crate::Diagnostic::duplicate(
                    Code::DuplicateProperty {
                        spec: spec.name.clone(),
                        property: name.clone(),
                    },
                    span(original),
                    span(loc),
                    format!("Property '{name}' is already declared."),
                );
                if let Some(DataValue::Import { spec_ref, .. }) =
                    spec.data.get(first).map(|d| &d.value)
                {
                    if spec_ref.name == *name
                        && spec_ref.book.is_none()
                        && spec_ref.effective.is_none()
                    {
                        issue.help =
                            Some(format!("Rename the import to 'uses {name}_spec: {name}'."));
                    }
                }
                return Err(issue.into());
            }
        }
        Ok(Scope {
            variants: None,
            variant_list: None,
            variant_rows: BTreeMap::new(),
            spec,
            request_root: 0,
            global_alias: None,
            book,
            effective,
            at: location.clone(),
            labels,
            children: BTreeMap::new(),
            expanded_bindings: BTreeMap::new(),
            alternatives: BTreeMap::new(),
            rows: BTreeMap::new(),
            forwarded_rows: BTreeMap::new(),
            catalog_versions: Vec::new(),
            catalogs: BTreeMap::new(),
            row_results: BTreeMap::new(),
            typed_rows: BTreeMap::new(),
            named_rows: BTreeMap::new(),
            keyed_rows: BTreeSet::new(),
            book_rows: BTreeSet::new(),
            recursive_template: None,
            templates: BTreeMap::new(),
            direct_templates: BTreeMap::new(),
            fixed_templates: BTreeMap::new(),
            bound: Vec::new(),
            fallback: BTreeMap::new(),
            fields: vec![],
            storage: None,
            mapped_children: BTreeMap::new(),
            selection_storage: false,
            selection_inputs: BTreeMap::new(),
            selected_defaults: BTreeSet::new(),
            row_candidates: BTreeMap::new(),
            open_fields: None,
            parent,
            key,
            next: None,
            follows: true,
            window: None,
        })
    }

    /// Only descendants inheriting the caller's key can change with it.
    fn inherit_selection(&mut self, parent: &Self, follows: bool) {
        if self.key == parent.key {
            self.window = parent.window;
        }
        self.follows = follows;
        if !follows {
            self.next = None;
        }
    }

    pub(super) fn identity(&self) -> String {
        let book = self
            .book
            .as_ref()
            .map(|name| format!("{name}/"))
            .unwrap_or_default();
        let start = self
            .effective
            .map(|t| format!(" effective {}", Self::display_instant(t)))
            .unwrap_or_default();
        format!("{book}{}{start}", self.spec.name)
    }

    fn display_instant(micros: u64) -> String {
        crate::runtime::date_at(micros.try_into().expect("BUG: supported date"))
            .expect("BUG: supported date")
            .to_string()
    }

    pub(super) fn missing_input(&self, name: &str, at: &Span) -> Error {
        let inputs = self.spec.data.iter().filter_map(|data| {
            matches!(data.value, DataValue::Definition { .. })
                .then_some(data.reference.name.as_str())
        });
        let message = if self.effective.is_some() {
            format!("Unknown input '{name}' on {}.", self.identity())
        } else {
            format!("Unknown input '{name}'.")
        };
        let suggestion = super::lower::string_distance::closest_name(name, inputs);
        crate::Diagnostic::unknown_input(name, suggestion, Some(at.clone()), message).into()
    }

    pub fn missing(&self, user: &Scope, member: &str, at: &Span) -> Error {
        self.missing_property(user, member, at).into()
    }

    pub(super) fn missing_property(
        &self,
        user: &Scope,
        member: &str,
        at: &Span,
    ) -> crate::Diagnostic {
        let period = user
            .window
            .or(self.window)
            .map(|(start, end)| {
                let end = end
                    .map(|t| format!(" until {} (exclusive)", Self::display_instant(t)))
                    .unwrap_or_default();
                format!(" for selections from {}{end}", Self::display_instant(start))
            })
            .unwrap_or_default();
        let owner = self.identity();
        let consumer = user.identity();
        let message = if owner == consumer {
            format!("Spec '{owner}' has no property '{member}'{period}.")
        } else {
            format!("Spec '{owner}' has no property '{member}' required by '{consumer}'{period}.")
        };
        crate::Diagnostic::at_source(
            Code::UnknownProperty {
                spec: self.spec.name.clone(),
                property: member.into(),
            },
            at.clone(),
            message,
        )
    }

    /// For source metadata, expose the candidate selected by the initial
    /// request. The executable expression retains every reachable candidate.
    pub(super) fn select_metadata(&mut self) {
        for (&label, versions) in &self.alternatives {
            if self.inherited(label) {
                let active = versions.partition_point(|(start, _)| *start <= Some(self.key));
                let (_, child) = versions[..active]
                    .last()
                    .expect("BUG: inherited selection covers the root");
                self.children.insert(label, *child);
            }
        }
    }

    pub(super) fn inherited(&self, label: usize) -> bool {
        matches!(
            self.spec.data.get(label).map(|d| &d.value),
            Some(DataValue::Import {
                effective_ref: None,
                ..
            })
        )
    }

    pub(super) fn needs_selection_key(&self, scopes: &[Scope]) -> bool {
        self.alternatives
            .keys()
            .any(|&l| self.inherited(l) || self.templates.get(&l) == Some(&l))
            || self
                .typed_rows
                .values()
                .chain(self.named_rows.values().flatten())
                .any(|&row| !scopes[row].catalog_versions.is_empty())
    }

    pub(super) fn selection_window(scopes: &[Scope]) -> (u64, u64) {
        scopes.iter().filter(|s| s.follows).fold(
            (0, crate::runtime::END_OF_DATES),
            |(start, end), scope| {
                (
                    start.max(scope.effective.unwrap_or(0)),
                    end.min(scope.next.unwrap_or(end)),
                )
            },
        )
    }

    /// The definition of the written rows of a list, before its template applies.
    pub fn written_row(&self, scopes: &[Scope], list: usize, row: usize) -> usize {
        self.forwarded_rows
            .get(&list)
            .copied()
            .or(scopes[row].storage)
            .unwrap_or(row)
    }

    /// The import that fills every row of a list as the row is written.
    pub fn row_template(&self, list: usize) -> Option<&usize> {
        self.fixed_templates
            .get(&list)
            .or_else(|| self.direct_templates.get(&list))
    }

    pub fn row_input(&self, path: &crate::compiler::parsing::Reference) -> Option<usize> {
        let &field = self.labels.get(path.name.as_str())?;
        (path.segments.is_empty()
            && !self.fields.contains(&field)
            && !self.rows.contains_key(&field)
            && matches!(
                self.spec.data.get(field).map(|d| &d.value),
                Some(DataValue::Definition { list: None, .. })
            ))
        .then_some(field)
    }

    /// What a consumer binds below one import, from that import on.
    pub fn bound_below(
        &self,
        alias: usize,
    ) -> impl Iterator<Item = (crate::compiler::parsing::Reference, Span)> + '_ {
        self.bound.iter().filter_map(move |(path, at)| {
            let (first, rest) = path.segments.split_first()?;
            (self.labels.get(first.as_str()) == Some(&alias)).then(|| {
                let path = crate::compiler::parsing::Reference {
                    segments: rest.to_vec(),
                    name: path.name.clone(),
                };
                (path, at.clone())
            })
        })
    }

    /// What is bound on one import, by this scope and by its consumer.
    pub fn bound_on(&self, alias: usize) -> Vec<(crate::compiler::parsing::Reference, Span)> {
        let DataValue::Import { bindings, .. } = &self.spec.data[alias].value else {
            unreachable!("BUG: a binding is on an import")
        };
        bindings
            .iter()
            .map(|b| (b.path.clone(), span(&b.source_location)))
            .chain(self.bound_below(alias))
            .collect()
    }

    /// Local aliases are copied by the named-row builder. An instance read
    /// through a rule or another import supplies a singleton list value.
    pub fn singleton_source(&self, label: usize, path: &Reference) -> Option<&[usize]> {
        self.row_results.get(&label).map(Vec::as_slice).or_else(|| {
            self.children
                .get(&label)
                .filter(|_| !path.segments.is_empty())
                .map(std::slice::from_ref)
        })
    }

    pub fn mapped_list(&self, label: usize) -> bool {
        self.variant_rows.contains_key(&label)
            || self.book_rows.contains(&label)
            || self.templates.contains_key(&label)
            || self.mapped_children.contains_key(&label)
    }

    pub fn mapped_source(&self, label: usize) -> Option<usize> {
        label
            .checked_sub(self.labels.len())
            .filter(|&source| self.mapped_list(source))
    }

    pub fn nested_selection(&self, scopes: &[Scope], alias: usize) -> bool {
        self.alternatives.contains_key(&alias)
            && self
                .storage
                .is_some_and(|storage| scopes[storage].children.contains_key(&alias))
    }

    pub fn shift(&mut self, offset: usize) {
        for (owner, _) in self.selection_inputs.values_mut() {
            *owner += offset;
        }
        self.row_candidates = std::mem::take(&mut self.row_candidates)
            .into_iter()
            .map(|(alias, row)| (alias + offset, row + offset))
            .collect();
        for (_, child) in self
            .alternatives
            .values_mut()
            .flatten()
            .chain(&mut self.catalog_versions)
        {
            *child += offset;
        }
        for child in self
            .children
            .values_mut()
            .chain(self.rows.values_mut())
            .chain(self.forwarded_rows.values_mut())
            .chain(self.mapped_children.values_mut())
            .chain(self.variant_rows.values_mut().flatten())
            .chain(self.catalogs.values_mut().flatten())
            .chain(self.row_results.values_mut().flatten())
            .chain(self.typed_rows.values_mut())
            .chain(self.named_rows.values_mut().flatten())
            .chain(self.storage.iter_mut())
            .chain(self.parent.iter_mut())
        {
            *child += offset;
        }
    }
}

// A selection key follows the same instant down every unpinned import.
// At each start, inspect just that selected subtree for the next split.
fn slices<'a>(
    catalog: &mut Resolution<'a>,
    book: Option<&str>,
    name: &str,
    at: &Span,
    parent: usize,
    inherited: Option<&Scope>,
) -> Result<Vec<(Option<u64>, Scope<'a>)>, Error> {
    // An inherited key ranges over the consumer declaration's half-open
    // period. A date read from data may select the entire dependency family.
    let mut start = match inherited {
        Some(owner) => owner.effective,
        None => first_start(catalog.specs, book, name, Some(at))?,
    };
    let end = inherited.and_then(|owner| owner.next);
    let mut result = Vec::new();
    loop {
        let key = start.unwrap_or(0);
        let mut root = select(
            catalog,
            book,
            name,
            key,
            at,
            Some(parent),
            inherited.map(|owner| owner.spec),
        )?;
        let mut pending = vec![(root.book.clone(), root.spec)];
        let mut seen = BTreeSet::new();
        let mut next = root.next;
        while let Some((book, spec)) = pending.pop() {
            if !seen.insert((book.clone(), spec.name.clone())) {
                continue;
            }
            for data in &spec.data {
                if let DataValue::Import {
                    spec_ref,
                    effective_ref: None,
                    ..
                } = &data.value
                {
                    if spec_ref.effective.is_none() {
                        let target = spec_ref
                            .book
                            .as_ref()
                            .map(|r| r.name.as_str())
                            .or(book.as_deref());
                        let selected = select(
                            catalog,
                            target,
                            &spec_ref.name,
                            key,
                            &span(&data.source_location),
                            None,
                            Some(spec),
                        )?;
                        next = next.into_iter().chain(selected.next).min();
                        pending.push((selected.book, selected.spec));
                    }
                }
            }
        }
        next = next.filter(|&t| end.is_none_or(|limit| t < limit));
        root.window = inherited.is_none().then_some((key, next.or(end)));
        root.follows = false;
        root.next = None;
        // The first inherited alternative covers the beginning of the
        // domain, so it is the default even for a dated consumer.
        let guard = if inherited.is_some() && result.is_empty() {
            None
        } else {
            start
        };
        result.push((guard, root));
        let Some(t) = next else {
            break;
        };
        start = Some(t);
    }
    Ok(result)
}

fn assign_key(
    child: &mut Scope,
    fields: &[crate::compiler::parsing::Reference],
    site: Span,
) -> Result<(), Error> {
    let mut labels = Vec::new();
    for field in fields {
        let Some(&label) = child
            .labels
            .get(field.name.as_str())
            .filter(|_| field.segments.is_empty())
        else {
            return Err(error(
                Code::InvalidListKey,
                &site,
                format!("unknown key field {}", field.name),
            ));
        };
        if labels.contains(&label) {
            return Err(error(
                Code::InvalidListKey,
                &site,
                format!("duplicate key field {}", field.name),
            ));
        }
        labels.push(label);
    }
    if !child.fields.is_empty() && child.fields != labels {
        return Err(error(
            Code::InvalidListKey,
            &site,
            "a row definition has one key",
        ));
    }
    child.fields = labels;
    Ok(())
}

fn add_scope<'a>(
    scopes: &mut Vec<Scope<'a>>,
    count: &mut usize,
    child: Scope<'a>,
    at: &Span,
    resources: &crate::compiler::ResourceLimits,
) -> Result<usize, Error> {
    add_child(scopes, count, child, at, resources, false)
}

// A configured recursive row has its own definition and its actual
// lexical parent. Only that immediate list edge may repeat a spec.
fn add_child<'a>(
    scopes: &mut Vec<Scope<'a>>,
    count: &mut usize,
    child: Scope<'a>,
    at: &Span,
    resources: &crate::compiler::ResourceLimits,
    recursive_row: bool,
) -> Result<usize, Error> {
    let mut depth = 0;
    let mut ancestor = child.parent;
    while let Some(d) = ancestor {
        if !(recursive_row && depth == 0)
            && std::ptr::eq(scopes[d].spec, child.spec)
            && scopes[d].key == child.key
        {
            let context = if child.parent == Some(d) {
                format!("{} cannot reference itself", child.identity())
            } else {
                let parent = child.parent.expect("BUG: ancestor requires a parent");
                format!(
                    "Spec dependency cycle: {} depends on {}",
                    scopes[parent].identity(),
                    child.identity()
                )
            };
            return Err(Error::Cycle(crate::compiler::Cycle {
                sites: vec![scopes[d].at.clone(), at.clone()],
                rules: Vec::new(),
                data: Vec::new(),
                context: Some(context),
            }));
        }
        depth += 1;
        if depth > resources.max_spec_dependency_depth {
            return Err(error(
                Code::PlanningLimit,
                at,
                "spec dependency depth exceeds the configured limit",
            ));
        }
        ancestor = scopes[d].parent;
    }
    *count += child.labels.len();
    let index = scopes.len();
    if *count > resources.max_expression_count || index >= resources.max_dag_specs {
        return Err(error(
            Code::PlanningLimit,
            at,
            "expanded calculation exceeds configured size limits",
        ));
    }
    scopes.push(child);
    Ok(index)
}

// A configured input and its ancestors are copied from the original use
// and the row's storage respectively. Only the input disappears from storage.
fn seal_path(
    scopes: &[Scope],
    sealed: &mut BTreeMap<usize, BTreeSet<usize>>,
    mut owner: usize,
    path: &crate::compiler::parsing::Reference,
    at: &Span,
) -> Result<(), Error> {
    for segment in &path.segments {
        sealed.entry(owner).or_default();
        let s = &scopes[owner];
        owner = *s
            .labels
            .get(segment.as_str())
            .and_then(|l| s.children.get(l))
            .ok_or_else(|| {
                error(
                    Code::InvalidImport,
                    at,
                    format!("expected an imported instance at {segment}"),
                )
            })?;
    }
    let s = &scopes[owner];
    let field = *s
        .labels
        .get(path.name.as_str())
        .ok_or_else(|| s.missing_input(&path.name, at))?;
    if s.fields.contains(&field) {
        return Err(error(
            Code::InvalidListKey,
            at,
            "a template cannot bind a key field: the rows of a list differ in their key",
        ));
    }
    if s.global_alias.is_none() {
        sealed.entry(owner).or_default().insert(field);
    }
    Ok(())
}

fn seal_children(
    scopes: &[Scope],
    sealed: &mut BTreeMap<usize, BTreeSet<usize>>,
    owner: usize,
) -> Result<(), Error> {
    for (&alias, &child) in &scopes[owner].children {
        if scopes[child].global_alias.is_some() {
            continue;
        }
        let (source, field) = scopes[owner]
            .selection_inputs
            .get(&alias)
            .copied()
            .unwrap_or((owner, alias));
        let DataValue::Import { bindings, .. } = &scopes[source].spec.data[field].value else {
            unreachable!("BUG: a child is an import")
        };
        for b in bindings {
            seal_path(scopes, sealed, child, &b.path, &span(&b.source_location))?;
        }
    }
    Ok(())
}

/// An input and the data it takes its type from, nearest first, each with its scope, and
/// whether that type is a list. A type of a selected version is not followed.
fn declarations<'a>(
    scopes: &[Scope<'a>],
    d: usize,
    data: &'a crate::compiler::parsing::LemmaData,
) -> (Vec<(usize, &'a crate::compiler::parsing::LemmaData)>, bool) {
    use crate::compiler::parsing::ParentType;
    let mut found = vec![(d, data)];
    let mut visited = BTreeSet::new();
    let (mut owner, mut data) = (d, data);
    loop {
        let DataValue::Definition {
            base: Some(base), ..
        } = &data.value
        else {
            return (found, false);
        };
        let mut ty = base;
        while let ParentType::Qualified { spec_alias, inner } = ty {
            let scope = &scopes[owner];
            let Some(&child) = scope
                .labels
                .get(spec_alias.as_str())
                .and_then(|label| scope.children.get(label))
            else {
                return (found, false);
            };
            owner = child;
            ty = inner;
        }
        let ParentType::Custom { name } = ty else {
            return (found, matches!(ty, ParentType::List { .. }));
        };
        let scope = &scopes[owner];
        let Some(&label) = scope.labels.get(name.as_str()) else {
            return (found, false);
        };
        data = match scope.spec.data.get(label) {
            // A literal defines its input kind. It is no value of the type.
            Some(parent)
                if visited.insert((owner, label))
                    && matches!(parent.value, DataValue::Definition { value: None, .. }) =>
            {
                parent
            }
            _ => return (found, false),
        };
        found.push((owner, data));
    }
}

/// The value that a scalar input has when nothing is supplied, with the scope that writes
/// it. An input takes the value of the data it names as its type, unless it has its own.
pub(super) fn inherited_fallback<'a>(
    scopes: &[Scope<'a>],
    d: usize,
    data: &'a crate::compiler::parsing::LemmaData,
) -> Result<Option<(usize, &'a crate::compiler::parsing::ParsedValue, Span)>, Error> {
    let (found, list) = declarations(scopes, d, data);
    if list {
        return Ok(None);
    }
    for (owner, data) in found {
        if let Some((value, at)) = scalar_fallback(data)? {
            return Ok(Some((owner, value, at)));
        }
    }
    Ok(None)
}

fn scalar_fallback(
    data: &crate::compiler::parsing::LemmaData,
) -> Result<Option<(&crate::compiler::parsing::ParsedValue, Span)>, Error> {
    let DataValue::Definition {
        value, constraints, ..
    } = &data.value
    else {
        unreachable!("BUG: a scalar fallback belongs to an input")
    };
    let mut fallback = value.as_ref().map(|v| (v, span(&data.source_location)));
    for c in constraints.iter().flatten() {
        use crate::compiler::parsing::TypeConstraintCommand as Command;
        match c.command {
            Command::Add => {
                return Err(error(
                    Code::InvalidList,
                    &span(&c.source_location),
                    "`-> add` requires a list",
                ))
            }
            Command::Default => {}
            _ => continue,
        }
        let site = span(&c.source_location);
        let [crate::compiler::parsing::CommandArg::Literal(v)] = c.args.as_slice() else {
            return Err(error(
                Code::InvalidFallback,
                &site,
                "a fallback requires one literal",
            ));
        };
        if fallback.is_some() {
            return Err(error(Code::InvalidFallback, &site, "duplicate fallback"));
        }
        fallback = Some((v, site));
    }
    Ok(fallback)
}

fn copy_input_tree<'a>(
    scopes: &mut Vec<Scope<'a>>,
    first: usize,
    count: &mut usize,
    resources: &crate::compiler::ResourceLimits,
) -> Result<usize, Error> {
    let mut pending = vec![first];
    let mut copies = BTreeMap::new();
    while let Some(v) = pending.pop() {
        pending.extend(scopes[v].children.values().copied());
        let mut copy = scopes[v].clone();
        if v != first {
            let parent = copy.parent.expect("BUG: nested storage has a parent");
            copy.parent = Some(copies[&parent]);
        }
        let at = copy.at.clone();
        let child = add_scope(scopes, count, copy, &at, resources)?;
        copies.insert(v, child);
    }
    for &v in copies.values() {
        for child in scopes[v].children.values_mut() {
            *child = copies[child];
        }
    }
    Ok(copies[&first])
}

// A partially supplied child needs the same public positions and open
// fields under every selection. Only bindings independent of the selected
// owner's inputs and unit tables can run on their common storage.
fn common_child_rows(
    left: &crate::compiler::parsing::LemmaData,
    right: &crate::compiler::parsing::LemmaData,
    template: bool,
) -> bool {
    fn rows(
        input: &crate::compiler::parsing::LemmaData,
    ) -> &[crate::compiler::parsing::InstanceListRow] {
        let DataValue::Definition { list, .. } = &input.value else {
            unreachable!("BUG: a row list is an input")
        };
        list.as_ref().map_or(&[], |body| &body.rows)
    }
    let left = rows(left);
    let right = rows(right);
    left.len() == right.len()
        && left.iter().zip(right).all(|(a, b)| {
            if let (
                crate::compiler::parsing::InstanceListRow::Values { values: x, .. },
                crate::compiler::parsing::InstanceListRow::Values { values: y, .. },
            ) = (a, b)
            {
                return template && x == y;
            }
            let (
                crate::compiler::parsing::InstanceListRow::Fields { bindings: x, .. },
                crate::compiler::parsing::InstanceListRow::Fields { bindings: y, .. },
            ) = (a, b)
            else {
                return false;
            };
            x.len() == y.len()
                && x.iter().zip(y).all(|(a, b)| {
                    a.path == b.path
                        && a.rhs == b.rhs
                        && matches!(
                            a.rhs,
                            crate::compiler::parsing::WithRhs::Literal(
                                crate::compiler::parsing::ParsedValue::Number(_)
                                    | crate::compiler::parsing::ParsedValue::Boolean(_)
                                    | crate::compiler::parsing::ParsedValue::Text(_)
                                    | crate::compiler::parsing::ParsedValue::Date(_)
                                    | crate::compiler::parsing::ParsedValue::Time(_)
                            )
                        )
                })
        })
}

// New imports introduced after the first version receive their own storage
// subtree. An absent import supplies no paths to a version that omits it.
fn extend_selection_imports<'a>(
    scopes: &mut Vec<Scope<'a>>,
    row: usize,
    target: usize,
    count: &mut usize,
    resources: &crate::compiler::ResourceLimits,
) -> Result<(), Error> {
    let mut pending = vec![(row, target)];
    while let Some((raw, version)) = pending.pop() {
        for (label, child) in scopes[version].rows.clone() {
            let input = &scopes[version].spec.data[label];
            let name = input.reference.name.as_str();
            let at = span(&input.source_location);
            if child == version {
                return Err(error(
                    Code::IncompatibleVersions,
                    &at,
                    format!("selected child list {name} cannot forward recursive rows"),
                ));
            }
            let next = scopes[raw].labels.len();
            let field = *scopes[raw].labels.entry(name).or_insert(next);
            let stored = match scopes[raw].rows.get(&field).copied() {
                Some(known) if known != child => known,
                None if field < scopes[raw].spec.data.len()
                    || scopes[raw].children.contains_key(&field) =>
                {
                    return Err(error(
                        Code::IncompatibleVersions,
                        &at,
                        format!("{name} cannot be both an input and a row list"),
                    ));
                }
                _ => {
                    let copy = copy_input_tree(scopes, child, count, resources)?;
                    scopes[raw].rows.insert(field, copy);
                    let fallback = scopes[version].fallback[&label].clone();
                    scopes[raw].fallback.insert(field, fallback);
                    scopes[raw].selection_inputs.insert(field, (version, label));
                    copy
                }
            };
            let (origin, index) = scopes[raw]
                .selection_inputs
                .get(&field)
                .copied()
                .unwrap_or((raw, field));
            let template = |scope: &Scope, label| {
                scope.templates.get(&label).and_then(|alias| {
                    scope
                        .children
                        .get(alias)
                        .map(|_| scope.spec.data[*alias].reference.name.clone())
                })
            };
            let alias = template(&scopes[version], label);
            if scopes[version].templates.contains_key(&label) != alias.is_some()
                || alias != template(&scopes[raw], field)
            {
                return Err(error(
                    Code::IncompatibleVersions,
                    &at,
                    format!("selected child list {name} needs a common static template"),
                ));
            }
            if !common_child_rows(&scopes[origin].spec.data[index], input, alias.is_some()) {
                return Err(error(
                    Code::IncompatibleVersions,
                    &at,
                    format!("selected child list {name} needs common literal rows"),
                ));
            }
            scopes[version].mapped_children.insert(label, stored);
            pending.push((stored, child));
        }
        for (label, child) in scopes[version].children.clone() {
            let input = &scopes[version].spec.data[label];
            let name = input.reference.name.as_str();
            let next = scopes[raw].labels.len();
            let field = *scopes[raw].labels.entry(name).or_insert(next);
            if let Some(&known) = scopes[raw].children.get(&field) {
                pending.push((known, child));
                continue;
            }
            if field < scopes[raw].spec.data.len() || scopes[raw].rows.contains_key(&field) {
                return Err(error(
                    Code::IncompatibleVersions,
                    &span(&input.source_location),
                    format!("{name} cannot be both an input and an imported instance"),
                ));
            }
            let copy = copy_input_tree(scopes, child, count, resources)?;
            scopes[raw].selection_inputs.insert(field, (version, label));
            scopes[raw].children.insert(field, copy);
            pending.push((copy, child));
        }
    }
    Ok(())
}

pub(super) fn selected_fallback(
    scopes: &[Scope],
    d: usize,
    data: &crate::compiler::parsing::LemmaData,
) -> Result<bool, Error> {
    let (found, list) = declarations(scopes, d, data);
    if list {
        return Ok(found.iter().any(|(_, data)| {
            matches!(&data.value, DataValue::Definition { list, constraints, .. }
            if list.as_ref().is_some_and(|body| !body.rows.is_empty())
                || constraints.iter().flatten().any(|c| {
                    c.command == crate::compiler::parsing::TypeConstraintCommand::Add
                }))
        }));
    }
    Ok(inherited_fallback(scopes, d, data)?.is_some())
}

// A request row stores the union of open inputs by path. A rule
// replacing an input in a later version takes no argument in that version.
// Defaults are chosen in the selected definition, before its constraints.
fn collect_selection_inputs(
    scopes: &mut [Scope],
    row: usize,
    candidate: usize,
    sealed: &BTreeMap<usize, BTreeSet<usize>>,
) -> Result<(), Error> {
    let mut pairs = vec![(row, candidate)];
    while let Some((raw, target)) = pairs.pop() {
        let spec = scopes[target].spec;
        for (label, input) in spec.data.iter().enumerate() {
            let name = input.reference.name.as_str();
            let at = span(&input.source_location);
            match &input.value {
                DataValue::Definition { base, .. } => {
                    let next = scopes[raw].labels.len();
                    let field = *scopes[raw].labels.entry(name).or_insert(next);
                    if scopes[raw].children.contains_key(&field) {
                        return Err(error(
                            Code::IncompatibleVersions,
                            &at,
                            format!("{name} cannot be both an input and an imported instance"),
                        ));
                    }
                    if sealed
                        .get(&raw)
                        .is_some_and(|fields| fields.contains(&field))
                    {
                        continue;
                    }
                    if let Some(&child) = scopes[target].rows.get(&label) {
                        pairs.push((scopes[raw].rows[&field], child));
                    } else if scopes[raw].rows.contains_key(&field) {
                        return Err(error(
                            Code::IncompatibleVersions,
                            &at,
                            format!("{name} cannot be both an input and a row list"),
                        ));
                    }
                    if !scopes[target].rows.contains_key(&label)
                        && selected_fallback(scopes, target, input)?
                    {
                        scopes[raw].selected_defaults.insert(field);
                    }
                    // Prefer a typed storage slot if any declaration names a
                    // type. Untyped literal data infer it from their fallback.
                    let origin = if std::ptr::eq(scopes[raw].spec, spec) {
                        (raw, label)
                    } else {
                        (target, label)
                    };
                    let storage = &mut scopes[raw];
                    if base.is_some() {
                        storage.selection_inputs.insert(field, origin);
                    } else {
                        storage.selection_inputs.entry(field).or_insert(origin);
                    }
                }
                DataValue::Import {
                    effective_ref: None,
                    bindings,
                    ..
                } => {
                    let Some((&field, &child)) = scopes[raw]
                        .labels
                        .get(name)
                        .and_then(|l| scopes[raw].children.get(l).map(|child| (l, child)))
                    else {
                        return Err(error(
                            Code::IncompatibleVersions,
                            &at,
                            format!("selectable rows require matching imports for {name}"),
                        ));
                    };
                    let (source, index) = scopes[raw]
                        .selection_inputs
                        .get(&field)
                        .copied()
                        .unwrap_or((raw, field));
                    let DataValue::Import {
                        bindings: other, ..
                    } = &scopes[source].spec.data[index].value
                    else {
                        unreachable!("BUG: a child is imported")
                    };
                    if bindings.len() != other.len()
                        || bindings
                            .iter()
                            .any(|b| !other.iter().any(|v| v.path == b.path))
                    {
                        return Err(error(
                            Code::IncompatibleVersions,
                            &at,
                            format!("selectable rows require matching bound paths for {name}"),
                        ));
                    }
                    pairs.push((child, scopes[target].children[&label]));
                }
                _ => {
                    return Err(error(
                        Code::IncompatibleVersions,
                        &at,
                        format!("selectable rows need an input or static import at {name}"),
                    ))
                }
            }
        }
    }
    Ok(())
}

fn prepare_selection_storage<'a>(
    scopes: &mut Vec<Scope<'a>>,
    d: usize,
    alias: usize,
    row: usize,
    mut sealed: BTreeMap<usize, BTreeSet<usize>>,
    count: &mut usize,
    resources: &crate::compiler::ResourceLimits,
) -> Result<(), Error> {
    let versions = scopes[d].alternatives[&alias].clone();
    for &(_, v) in &versions {
        let candidate = scopes[row].row_candidates.get(&v).copied().unwrap_or(v);
        extend_selection_imports(scopes, row, candidate, count, resources)?;
    }
    let mut pending = vec![row];
    let mut owners = Vec::new();
    while let Some(owner) = pending.pop() {
        owners.push(owner);
        pending.extend(scopes[owner].children.values().copied());
        pending.extend(scopes[owner].rows.values().copied());
        for (&list, &alias) in &scopes[owner].templates {
            let DataValue::Import { bindings, .. } = &scopes[owner].spec.data[alias].value else {
                unreachable!("BUG: a row template is an import")
            };
            for binding in bindings {
                seal_path(
                    scopes,
                    &mut sealed,
                    scopes[owner].rows[&list],
                    &binding.path,
                    &span(&binding.source_location),
                )?;
            }
        }
        seal_children(scopes, &mut sealed, owner)?;
    }
    for (_, v) in versions {
        let candidate = scopes[row].row_candidates.get(&v).copied().unwrap_or(v);
        collect_selection_inputs(scopes, row, candidate, &sealed)?;
    }
    for owner in owners {
        let storage = &mut scopes[owner];
        storage.selection_storage = true;
        storage.templates.clear();
        if owner != row {
            storage.fields.clear();
        }
        storage.open_fields = Some(
            storage
                .selection_inputs
                .keys()
                .chain(storage.children.keys())
                .copied()
                .collect(),
        );
    }
    Ok(())
}

// Keep an ordinary dynamic child in storage when it can evaluate there. A
// selector or binding that needs a rule or sealed input must run in the
// calculated parent instead. Copy only its open input tree into storage.
fn defer_selections<'a>(
    scopes: &mut Vec<Scope<'a>>,
    owner: usize,
    raw: &mut Scope<'a>,
    count: &mut usize,
    resources: &crate::compiler::ResourceLimits,
) -> Result<(), Error> {
    let open = raw
        .open_fields
        .as_ref()
        .expect("BUG: split row has open fields");
    let split_children: BTreeSet<_> = raw
        .children
        .iter()
        .filter_map(|(&field, &child)| scopes[child].open_fields.is_some().then_some(field))
        .collect();
    let needs_parent = |r: &crate::compiler::parsing::Reference| {
        let first = r.segments.first().unwrap_or(&r.name);
        raw.labels
            .get(first.as_str())
            .is_some_and(|l| !open.contains(l) || split_children.contains(l))
    };
    for alias in raw.alternatives.keys().copied().collect::<Vec<_>>() {
        let DataValue::Import {
            effective_ref: Some(selector),
            bindings,
            ..
        } = &raw.spec.data[alias].value
        else {
            unreachable!("BUG: a selection has a pin")
        };
        let computed = bindings.iter().any(|b| match &b.rhs {
            crate::compiler::parsing::UsesBindingRhs::References { targets } => {
                targets.iter().any(needs_parent)
            }
            crate::compiler::parsing::UsesBindingRhs::Literal(_) => false,
        });
        if !needs_parent(selector) && !computed {
            continue;
        }
        let first = raw.alternatives[&alias][0].1;
        let row = copy_input_tree(scopes, first, count, resources)?;
        let mut sealed = BTreeMap::new();
        for b in bindings {
            seal_path(scopes, &mut sealed, row, &b.path, &span(&b.source_location))?;
        }
        prepare_selection_storage(scopes, owner, alias, row, sealed, count, resources)?;
        raw.alternatives.remove(&alias);
        raw.children.insert(alias, row);
    }
    Ok(())
}

pub const STANDARD_BOOK: &str = "lemma";

pub(super) fn standard() -> &'static Arc<Spec> {
    &standard_catalog()[&(Some(STANDARD_BOOK.into()), "units".into())][&None]
}

fn standard_catalog() -> &'static Catalog {
    static STANDARD: std::sync::OnceLock<Catalog> = std::sync::OnceLock::new();
    STANDARD.get_or_init(|| {
        let source = crate::compiler::STANDARD_SOURCE;
        let (program, parsed) = crate::compiler::parse_document(
            "lemma/units.lemma",
            source,
            &crate::compiler::ResourceLimits::representation(),
            crate::compiler::SourceType::Dependency(STANDARD_BOOK.into()),
            false,
        )
        .expect("BUG: embedded standard library must parse");
        catalog(parsed, source, &program, None).expect("BUG: valid standard library catalog")
    })
}

pub(super) fn user_catalog(
    parsed: ParseResult,
    text: &str,
    program: &Span,
    dependency: Option<&str>,
) -> Result<Catalog, Error> {
    let declarations = catalog(parsed, text, program, dependency)?;
    for ((book, _), versions) in &declarations {
        if book.as_deref() == Some(STANDARD_BOOK) {
            let first = versions
                .values()
                .next()
                .expect("BUG: a declared family has a version");
            return Err(error(
                Code::ReservedBook,
                &first.location,
                "book lemma is reserved",
            ));
        }
    }
    Ok(declarations)
}

use crate::runtime::VARIANT_PREFIX;

/// One concrete input shape per declared list. The first field selects
/// the import to project. Each import is resolved in a fresh row scope.
fn variant_specs(
    spec: &LemmaSpec,
    book: &Option<String>,
    source: &Arc<str>,
    dependency: Option<&str>,
) -> Result<BTreeMap<usize, Spec>, Error> {
    use super::parsing::{
        CommandArg, LemmaData, ParentType, PrimitiveKind, Reference,
        TypeConstraintCommand as Command,
    };
    let mut result = BTreeMap::new();
    for (label, declaration) in spec.data.iter().enumerate() {
        let DataValue::Definition {
            base: Some(ParentType::List { inner }),
            constraints,
            list,
            ..
        } = &declaration.value
        else {
            continue;
        };
        if !matches!(inner.as_ref(), ParentType::Custom { name } if name == "spec") {
            continue;
        }
        let at = span(&declaration.source_location);
        if list.is_some() {
            return Err(error(Code::InvalidList, &at,
                "Use named import options for a spec list. Keys and field rows require a single row spec.",
            ));
        }
        let mut row = LemmaSpec::new(format!("{VARIANT_PREFIX}{label}.{}", spec.name));
        row.effective_from = spec.effective_from.clone();
        row.start_line = spec.start_line;
        row.range = spec.range;
        row.source_type = spec.source_type.clone();
        row.data.push(LemmaData {
            reference: Reference::local("spec".into()),
            value: DataValue::Definition {
                base: Some(ParentType::Primitive {
                    primitive: PrimitiveKind::Text,
                }),
                constraints: None,
                value: None,
                list: None,
            },
            source_location: declaration.source_location.clone(),
        });
        let mut names = BTreeSet::new();
        for command in constraints.iter().flatten() {
            if matches!(
                command.command,
                Command::Help | Command::Minimum | Command::Maximum
            ) {
                continue;
            }
            if !matches!(command.command, Command::Option | Command::Options) {
                return Err(error(
                    Code::InvalidList,
                    &at,
                    "A spec list takes import names with -> option or -> options",
                ));
            }
            if command.args.is_empty() {
                return Err(error(
                    Code::InvalidList,
                    &span(&command.source_location),
                    "Expected a local import name",
                ));
            }
            for arg in &command.args {
                let CommandArg::Label(name) = arg else {
                    return Err(error(
                        Code::InvalidImport,
                        &at,
                        "Expected a local import name",
                    ));
                };
                if !names.insert(name) {
                    return Err(error(
                        Code::DuplicateOption,
                        &at,
                        format!("Duplicate spec list option {name}"),
                    ));
                }
                let import = spec
                    .data
                    .iter()
                    .find(|field| {
                        field.reference.name == *name
                            && matches!(field.value, DataValue::Import { .. })
                    })
                    .ok_or_else(|| missing_row_import(&at, name))?;
                row.data.push(import.clone());
            }
        }
        if names.is_empty() {
            return Err(error(
                Code::InvalidList,
                &at,
                "A spec list needs at least one import name with -> option or -> options",
            ));
        }
        result.insert(
            label,
            Spec {
                variants: BTreeMap::new(),
                dependency: dependency.map(str::to_owned),
                book: book.clone(),
                declaration: row,
                source: source.clone(),
                location: at,
            },
        );
    }
    Ok(result)
}

fn catalog(
    parsed: ParseResult,
    text: &str,
    program: &Span,
    dependency: Option<&str>,
) -> Result<Catalog, Error> {
    let source: Arc<str> = text.into();
    let mut catalog = Catalog::new();
    let mut start = 0;
    let lines: Vec<_> = text
        .split_inclusive('\n')
        .map(|line| {
            let at = Span {
                file: program.file.clone(),
                start,
                end: start + line.trim_end().len(),
            };
            start += line.len();
            at
        })
        .collect();
    for (book, specs) in parsed.books {
        let book = book.name.as_deref().or(dependency).map(str::to_owned);
        for spec in specs {
            let at = &lines[spec.start_line - 1];
            if spec.test_suite && !spec.rules.iter().any(|rule| rule.assertion) {
                return Err(error(
                    Code::InvalidTest,
                    at,
                    format!("Test spec '{}' has no tests", spec.name),
                ));
            }
            let date = spec
                .effective_from
                .as_ref()
                .map(|t| instant(t, at))
                .transpose()?;
            let versions = catalog
                .entry((book.clone(), spec.name.clone()))
                .or_default();
            if versions
                .values()
                .next()
                .is_some_and(|first| first.declaration.test_suite != spec.test_suite)
            {
                return Err(error(
                    Code::ConflictingDeclaration,
                    at,
                    "A test spec and a production spec cannot share a name",
                ));
            }
            let std::collections::btree_map::Entry::Vacant(slot) = versions.entry(date) else {
                return Err(error(
                    Code::DuplicateVersion,
                    at,
                    format!("duplicate version of {}", spec.name),
                ));
            };
            let variants = variant_specs(&spec, &book, &source, dependency)?;
            slot.insert(Arc::new(Spec {
                variants,
                dependency: dependency.map(str::to_owned),
                book: book.clone(),
                declaration: spec,
                source: source.clone(),
                location: at.clone(),
            }));
        }
    }
    Ok(catalog)
}

pub(super) fn first_start(
    catalog: &Catalog,
    book: Option<&str>,
    name: &str,
    at: Option<&Span>,
) -> Result<Option<u64>, Error> {
    let versions = book_catalog(catalog, book)
        .get(&(book.map(str::to_owned), name.to_owned()))
        .ok_or_else(|| unknown_spec(catalog, book, name, at, None))?;
    Ok(*versions
        .first_key_value()
        .expect("BUG: a family has a declaration")
        .0)
}

/// Earliest instant at or after the requested selection with a root declaration.
pub(super) fn first_covered(
    catalog: &Catalog,
    program: &Span,
    root: Selection<'_>,
) -> Result<u64, Error> {
    if root.instant >= END {
        return Err(error(
            Code::InvalidSelection,
            program,
            "invalid selection instant",
        ));
    }
    let first = first_start(
        catalog,
        root.book,
        &root.name.to_ascii_lowercase(),
        Some(program),
    )?;
    Ok(root.instant.max(first.unwrap_or(0)))
}

#[derive(Clone, Copy, PartialEq, Eq)]
pub(super) enum RootSelection {
    Declaration,
    HistoryPeriod,
}

pub(super) fn resolve_catalog<'a>(
    catalog: &mut Resolution<'a>,
    program: &Span,
    root: Selection<'_>,
    resources: &crate::compiler::ResourceLimits,
    selection: RootSelection,
) -> Result<Vec<Scope<'a>>, Error> {
    if root.instant >= END {
        return Err(error(
            Code::InvalidSelection,
            program,
            "invalid selection instant",
        ));
    }
    let mut scopes = vec![select(
        catalog,
        root.book,
        &root.name.to_ascii_lowercase(),
        root.instant,
        program,
        None,
        None,
    )?];
    let mut i = 0;
    let mut count = scopes[0].labels.len();
    if resources.max_dag_specs == 0 || count > resources.max_expression_count {
        return Err(error(
            Code::PlanningLimit,
            program,
            "root exceeds configured size limits",
        ));
    }
    let mut configured = BTreeSet::new();
    let mut listed = BTreeSet::new();
    while i < scopes.len() {
        let spec = scopes[i].spec;
        let mut recursive_rows = None;
        // A list may use a template declared later in the source. Its
        // storage must be based on the same candidates as the template.
        let declarations = spec.data.iter().enumerate();
        let imports = declarations
            .clone()
            .filter(|(_, data)| matches!(data.value, DataValue::Import { .. }));
        let fields =
            declarations.filter(|(_, data)| !matches!(data.value, DataValue::Import { .. }));
        for (label, data) in imports.chain(fields) {
            let at = span(&data.source_location);
            if !data.reference.segments.is_empty() {
                return Err(error(
                    Code::InvalidBinding,
                    &at,
                    "expected a local declaration",
                ));
            }
            let mut template = None;
            let mut follows = scopes[i].follows;
            let mut fallback = Vec::new();
            let global_alias = matches!(data.value, DataValue::Import { global: true, .. })
                .then_some(data.reference.name.as_str());
            let (mut child, is_list) = match &data.value {
                DataValue::Import {
                    spec_ref,
                    effective_ref,
                    bindings,
                    ..
                } => {
                    use crate::compiler::parsing::ParentType;
                    if spec_ref.name == spec.name
                        && data.reference.name == spec.name
                        && spec_ref.book.is_none()
                        && spec_ref.effective.is_none()
                        && effective_ref.is_none()
                        && !bindings.is_empty()
                        && spec.data.iter().any(|field| matches!(
                            &field.value,
                            DataValue::Definition { base: Some(ParentType::List { inner }), .. }
                            if matches!(inner.as_ref(), ParentType::Custom { name } if name == &spec.name)
                        ))
                    {
                        scopes[i].recursive_template = Some(label);
                        continue;
                    }
                    let book = spec_ref
                        .book
                        .as_ref()
                        .map(|r| r.name.as_str())
                        .or(scopes[i].book.as_deref());
                    let inherited = selection == RootSelection::Declaration
                        && i == 0
                        && spec_ref.effective.is_none()
                        && effective_ref.is_none();
                    if inherited || effective_ref.is_some() {
                        let mut candidates = slices(
                            catalog,
                            book,
                            &spec_ref.name,
                            &at,
                            i,
                            inherited.then_some(&scopes[i]),
                        )?;
                        if !inherited || candidates.len() > 1 {
                            let mut versions = Vec::new();
                            for (start, mut child) in candidates {
                                child.global_alias = global_alias;
                                let index =
                                    add_scope(&mut scopes, &mut count, child, &at, resources)?;
                                versions.push((start, index));
                            }
                            scopes[i].alternatives.insert(label, versions);
                            continue;
                        }
                        // No boundary in the consumer's lifetime. Keep the
                        // resolved scope and pass the actual key on to its children.
                        let (_, mut only) = candidates
                            .pop()
                            .expect("BUG: an inherited use has coverage");
                        only.key = scopes[i].key;
                        (only, false)
                    } else {
                        follows &= spec_ref.effective.is_none();
                        let key = match &spec_ref.effective {
                            Some(t) => instant(t, &at)?,
                            None => scopes[i].key,
                        };
                        (
                            select(
                                catalog,
                                book,
                                &spec_ref.name,
                                key,
                                &at,
                                Some(i),
                                spec_ref.effective.is_none().then_some(spec),
                            )?,
                            false,
                        )
                    }
                }
                DataValue::Definition {
                    base: Some(crate::compiler::parsing::ParentType::List { inner }),
                    constraints,
                    value: None,
                    list,
                } => {
                    let crate::compiler::parsing::ParentType::Custom { name } = inner.as_ref()
                    else {
                        continue;
                    };
                    if name == "spec" {
                        let storage =
                            scopes[i]
                                .variants
                                .and_then(|m| m.get(&label))
                                .ok_or_else(|| {
                                    error(
                                        Code::InvalidList,
                                        &at,
                                        "expected a spec list declaration",
                                    )
                                })?;
                        let mut raw = Scope::new(
                            &storage.declaration,
                            scopes[i].book.clone(),
                            scopes[i].effective,
                            &at,
                            Some(i),
                            scopes[i].key,
                        )?;
                        raw.variant_list = Some(label);
                        raw.next = scopes[i].next;
                        raw.inherit_selection(&scopes[i], follows);
                        let index = add_scope(&mut scopes, &mut count, raw, &at, resources)?;
                        listed.insert(index);
                        scopes[i].rows.insert(label, index);
                        scopes[i].fallback.insert(label, Vec::new());
                        scopes[i].variant_rows.insert(label, Vec::new());
                        continue;
                    }
                    let declaration = scopes[i]
                        .labels
                        .get(name.as_str())
                        .and_then(|&label| spec.data.get(label).map(|d| (label, &d.value)));
                    if matches!(declaration, Some((_, DataValue::Definition { .. }))) {
                        continue;
                    }
                    for command in constraints.iter().flatten() {
                        use crate::compiler::parsing::TypeConstraintCommand::{
                            Help, Maximum, Minimum, Option, Options,
                        };
                        match command.command {
                            Help | Minimum | Maximum => (),
                            Option | Options => {
                                return Err(error(
                                    Code::InvalidList,
                                    &at,
                                    "options do not apply to a list of spec instances",
                                ))
                            }
                            other => {
                                return Err(error(
                                    Code::InvalidList,
                                    &at,
                                    format!("{other} does not apply to a list of spec instances"),
                                ))
                            }
                        }
                    }
                    if list
                        .as_ref()
                        .is_some_and(|body| !body.option_rows.is_empty())
                    {
                        return Err(error(
                            Code::InvalidList,
                            &at,
                            "options do not apply to a list of spec instances",
                        ));
                    }
                    let imported = matches!(declaration, Some((field, DataValue::Import { .. })) if Some(field)!=scopes[i].recursive_template);
                    if !imported && name == &spec.name {
                        if list.as_ref().is_some_and(|body| !body.rows.is_empty()) {
                            return Err(error(
                                Code::InvalidList,
                                &at,
                                format!(
                                    "self-list {} cannot have written rows",
                                    data.reference.name
                                ),
                            ));
                        }
                        if let Some(key) = list.as_ref().and_then(|body| body.key.as_ref()) {
                            let site = span(&key.source_location);
                            assign_key(&mut scopes[i], &key.fields, site)?;
                            scopes[i].keyed_rows.insert(label);
                        }
                        // A configured row forwards its open lists as arguments.
                        // Their children have the unconfigured definition, so
                        // the binding on this row stops at the list boundary.
                        let row = if !configured.contains(&i) {
                            i
                        } else if let Some(row) = recursive_rows {
                            row
                        } else {
                            let s = &scopes[i];
                            let mut child = Scope::new(
                                spec,
                                s.book.clone(),
                                s.effective,
                                &s.at,
                                Some(i),
                                s.key,
                            )?;
                            child.global_alias = None;
                            child.follows = s.follows;
                            child.next = s.next;
                            let row =
                                add_child(&mut scopes, &mut count, child, &at, resources, true)?;
                            recursive_rows = Some(row);
                            row
                        };
                        scopes[i].rows.insert(label, row);
                        scopes[i].fallback.insert(label, fallback);
                        continue;
                    }
                    if let Some(body) = list {
                        for (irow, row) in body.rows.iter().enumerate() {
                            if let crate::compiler::parsing::InstanceListRow::Fields {
                                source_location,
                                ..
                            } = row
                            {
                                fallback.push((span(source_location), irow, None));
                                continue;
                            }
                            let crate::compiler::parsing::InstanceListRow::Values {
                                values,
                                source_location,
                            } = row
                            else {
                                return Err(error(
                                    Code::InvalidList,
                                    &at,
                                    "expected named template rows",
                                ));
                            };
                            let source = span(source_location);
                            for value in values {
                                let crate::compiler::parsing::WithRhs::Reference { target } = value
                                else {
                                    return Err(error(
                                        Code::InvalidImport,
                                        &source,
                                        "expected a named use",
                                    ));
                                };
                                let alias = scopes[i]
                                    .labels
                                    .get(target.name.as_str())
                                    .copied()
                                    .filter(|&l| {
                                        target.segments.is_empty()
                                            && matches!(
                                                spec.data.get(l).map(|d| &d.value),
                                                Some(DataValue::Import { .. })
                                            )
                                    })
                                    .ok_or_else(|| {
                                        error(
                                            Code::InvalidImport,
                                            &source,
                                            format!("expected a named use at {}", target.name),
                                        )
                                    })?;
                                let template = declaration.map(|(label, _)| label);
                                if scopes[i].alternatives.contains_key(&alias)
                                    && template != Some(alias)
                                {
                                    return Err(error(
                                        Code::InvalidRow,
                                        &source,
                                        "a row needs a fixed source instance",
                                    ));
                                }
                                fallback.push((
                                    source.clone(),
                                    irow,
                                    (template != Some(alias)).then_some(alias),
                                ));
                            }
                        }
                    }
                    let Some((
                        alias,
                        DataValue::Import {
                            spec_ref,
                            bindings,
                            effective_ref,
                            ..
                        },
                    )) = declaration
                    else {
                        return Err(missing_row_import(&at, name));
                    };
                    let mut key = scopes[i].key;
                    let book = scopes[i].book.as_deref();
                    let versions = scopes[i].alternatives.get(&alias);
                    follows &= spec_ref.effective.is_none()
                        && versions.is_none()
                        && effective_ref.is_none();
                    if !bindings.is_empty()
                        || versions.is_some()
                        || effective_ref.is_some()
                        || scopes[i].bound_below(alias).next().is_some()
                    {
                        template = Some(alias);
                    }
                    let book = spec_ref.book.as_ref().map(|r| r.name.as_str()).or(book);
                    let target = &spec_ref.name;
                    if let Some(versions) = versions {
                        key = scopes[versions[0].1].key;
                    }
                    if let Some(t) = &spec_ref.effective {
                        key = instant(t, &at)?
                    }
                    (
                        select(catalog, book, target, key, &at, Some(i), None)?,
                        true,
                    )
                }
                _ => continue,
            };
            if let DataValue::Definition {
                list: Some(body), ..
            } = &data.value
            {
                if let Some(key) = &body.key {
                    assign_key(&mut child, &key.fields, span(&key.source_location))?;
                    scopes[i].keyed_rows.insert(label);
                }
            }
            child.inherit_selection(&scopes[i], follows);
            child.global_alias = global_alias;
            let index = add_scope(&mut scopes, &mut count, child, &at, resources)?;
            if is_list {
                listed.insert(index);
                scopes[i].rows.insert(label, index);
                scopes[i].fallback.insert(label, fallback);
                if let Some(alias) = template {
                    if alias != label {
                        scopes[index].bound = scopes[i].bound_on(alias);
                    }
                    configured.insert(index);
                    scopes[i].templates.insert(label, alias);
                }
            } else {
                // Only a bound list needs a distinct row definition. Other
                // bindings on the use keep its ordinary recursive self-list.
                let mut bound = scopes[i].bound_on(label);
                let child = &scopes[index];
                let binds_list = bound.iter().any(|(path, _)| {
                    path.segments.is_empty()
                        && child
                            .labels
                            .get(path.name.as_str())
                            .and_then(|&field| child.spec.data.get(field))
                            .is_some_and(|input| {
                                matches!(
                                    input.value,
                                    DataValue::Definition {
                                        base: Some(
                                            crate::compiler::parsing::ParentType::List { .. }
                                        ),
                                        ..
                                    }
                                )
                            })
                });
                bound.retain(|(path, _)| !path.segments.is_empty());
                scopes[index].bound = bound;
                // The rows of a list can need storage of their own, which
                // holds the open inputs of their instances.
                if configured.contains(&i) || listed.contains(&i) || binds_list {
                    configured.insert(index);
                }
                scopes[i].children.insert(label, index);
            }
        }
        for rule in &spec.rules {
            let at = span(&rule.source_location);
            let label = scopes[i].labels[rule.name.as_str()];
            let e = &rule.expression;
            let mut cursor = e.root;
            let mut fields = None;
            while let crate::compiler::parsing::ExpressionKind::ListCommand { list, command } =
                e.table.kind(cursor)
            {
                if let crate::compiler::parsing::ListCommand::Key { fields: key } = command {
                    if fields.replace(key).is_some() {
                        return Err(error(Code::InvalidListKey, &at, "a list has one key"));
                    }
                }
                cursor = *list;
            }
            let start = e.table.kind(cursor);
            // The list that the rule starts from comes first, because it can have a key.
            let types = std::iter::once(start).chain(
                expressions(rule).flat_map(|e| e.table.ids().map(move |id| e.table.kind(id))),
            );
            for (n, kind) in types.enumerate() {
                let crate::compiler::parsing::ExpressionKind::ListType { element } = kind else {
                    continue;
                };
                let Some(name) = typed_list(element) else {
                    continue;
                };
                if scopes[i].typed_rows.contains_key(&(label, name)) {
                    continue;
                }
                let mut target = name;
                let mut follows = scopes[i].follows;
                let mut key = scopes[i].key;
                let mut book = scopes[i].book.as_deref();
                if let Some(data) = scopes[i].labels.get(target).and_then(|&l| spec.data.get(l)) {
                    let DataValue::Import {
                        spec_ref,
                        effective_ref,
                        ..
                    } = &data.value
                    else {
                        continue;
                    };
                    if effective_ref.is_some() {
                        return Err(error(
                            Code::InvalidList,
                            &at,
                            "a sealed catalog needs a fixed row definition",
                        ));
                    }
                    target = &spec_ref.name;
                    book = spec_ref.book.as_ref().map(|r| r.name.as_str()).or(book);
                    if let Some(date) = &spec_ref.effective {
                        follows = false;
                        key = instant(date, &at)?;
                    }
                } else if name != spec.name {
                    return Err(missing_row_import(&at, name));
                }
                let candidates = if selection == RootSelection::Declaration
                    && i == 0
                    && follows
                    && catalog.versions(book, target).is_some()
                {
                    slices(catalog, book, target, &at, i, Some(&scopes[i]))?
                } else {
                    let mut child = select(catalog, book, target, key, &at, Some(i), None)?;
                    child.inherit_selection(&scopes[i], follows);
                    vec![(None, child)]
                };
                let fields = fields.filter(|_| n == 0);
                let index = add_row(&mut scopes, &mut count, candidates, fields, &at, resources)?;
                scopes[i].typed_rows.insert((label, name), index);
                if n == 0 {
                    scopes[i].catalogs.insert(label, vec![index]);
                    if fields.is_some() {
                        scopes[i].keyed_rows.insert(label);
                    }
                }
            }
            if fields.is_some() && matches!(start, crate::compiler::parsing::ExpressionKind::List) {
                scopes[i].keyed_rows.insert(label);
            }
        }
        // A named instance is copied to a row. A list of its own spec has a row
        // definition for it. In any other list it gets one of its own.
        for rule in &spec.rules {
            let label = scopes[i].labels[rule.name.as_str()];
            for (n, e) in expressions(rule).enumerate() {
                for id in e.table.ids() {
                    let Some((list, path)) = named_values(e, id) else {
                        continue;
                    };
                    let mut rows = list_start(&scopes[i], rule, e, list);
                    for path in path {
                        let Some((_, sources)) = copied_use(&scopes[i], path) else {
                            continue;
                        };
                        let named = scopes[i].named_rows.get(&label).into_iter().flatten();
                        let row = match receiving_row(&scopes, rows.iter().chain(named), &sources) {
                            Some(row) => row,
                            None => {
                                let versions = scopes[i]
                                    .alternatives
                                    .values()
                                    .find(|versions| versions[0].1 == sources[0]);
                                let versions = versions
                                    .cloned()
                                    .unwrap_or_else(|| vec![(None, sources[0])]);
                                let candidates = versions
                                    .into_iter()
                                    .map(|(start, source)| {
                                        let mut row = scopes[source].clone();
                                        row.bound.clear();
                                        (start, row)
                                    })
                                    .collect();
                                let at = span(&rule.source_location);
                                let row = add_row(
                                    &mut scopes,
                                    &mut count,
                                    candidates,
                                    None,
                                    &at,
                                    resources,
                                )?;
                                scopes[i].named_rows.entry(label).or_default().push(row);
                                row
                            }
                        };
                        if !rows.contains(&row) {
                            rows.push(row);
                        }
                    }
                    if n == 0 && spine(e).any(|command| command == id) {
                        let known = scopes[i].catalogs.entry(label).or_default();
                        for row in rows {
                            if !known.contains(&row) {
                                known.push(row);
                            }
                        }
                    }
                }
            }
            // A list without a type takes its key once its instances are known.
            let e = &rule.expression;
            for id in spine(e) {
                let crate::compiler::parsing::ExpressionKind::ListCommand {
                    list,
                    command: crate::compiler::parsing::ListCommand::Key { fields },
                } = e.table.kind(id)
                else {
                    continue;
                };
                if matches!(
                    e.table.kind(list_origin(e, *list)),
                    crate::compiler::parsing::ExpressionKind::List
                ) {
                    let rows = scopes[i].catalogs.get(&label).cloned().unwrap_or_default();
                    set_key(&mut scopes, &rows, fields, &span(&rule.source_location))?;
                }
            }
        }
        // A list operation that retains its rows also retains their field and key declarations.
        let mut aliases = BTreeMap::new();
        let mut keys = BTreeMap::new();
        for rule in &spec.rules {
            let e = &rule.expression;
            let mut cursor = e.root;
            let mut selects_row = false;
            while let crate::compiler::parsing::ExpressionKind::ListCommand { list, command } =
                e.table.kind(cursor)
            {
                match command {
                    crate::compiler::parsing::ListCommand::First
                    | crate::compiler::parsing::ListCommand::Last
                    | crate::compiler::parsing::ListCommand::Find { .. }
                        if cursor == e.root =>
                    {
                        selects_row = true;
                    }
                    crate::compiler::parsing::ListCommand::Key { fields } => {
                        keys.insert(
                            scopes[i].labels[rule.name.as_str()],
                            (fields, span(&rule.source_location)),
                        );
                    }
                    crate::compiler::parsing::ListCommand::Where { .. }
                    | crate::compiler::parsing::ListCommand::Add { .. }
                    | crate::compiler::parsing::ListCommand::Sort { .. }
                    | crate::compiler::parsing::ListCommand::Top { .. } => (),
                    _ => break,
                }
                cursor = *list;
            }
            if selects_row {
                // An inline list has no source rule to follow in resolve_rule_results.
                let label = scopes[i].labels[rule.name.as_str()];
                if let Some(rows) = scopes[i].catalogs.get(&label).cloned() {
                    scopes[i].row_results.insert(label, rows);
                }
                continue;
            }
            if let crate::compiler::parsing::ExpressionKind::Reference(r) = e.table.kind(cursor) {
                if r.segments.is_empty() {
                    if let Some(&label) = scopes[i].labels.get(r.name.as_str()) {
                        aliases
                            .entry(label)
                            .or_insert_with(Vec::new)
                            .push(scopes[i].labels[rule.name.as_str()]);
                    }
                }
            }
        }
        let mut ready = scopes[i]
            .rows
            .iter()
            .map(|(&l, &row)| (l, vec![row]))
            .chain(
                scopes[i]
                    .catalogs
                    .iter()
                    .map(|(&l, rows)| (l, rows.clone())),
            )
            .collect::<Vec<_>>();
        while let Some((source, rows)) = ready.pop() {
            for target in aliases.remove(&source).into_iter().flatten() {
                let mut rows = rows.clone();
                // The rule can add instances of other specs to the rows it reads.
                for &row in scopes[i].catalogs.get(&target).into_iter().flatten() {
                    if !rows.contains(&row) {
                        rows.push(row);
                    }
                }
                if let Some((fields, at)) = keys.remove(&target) {
                    set_key(&mut scopes, &rows, fields, &at)?;
                    scopes[i].keyed_rows.insert(target);
                }
                if scopes[i].keyed_rows.contains(&source) {
                    scopes[i].keyed_rows.insert(target);
                }
                scopes[i].catalogs.insert(target, rows.clone());
                ready.push((target, rows));
            }
        }
        for rule in &spec.rules {
            for e in std::iter::once(&rule.expression).chain(
                rule.unless_clauses
                    .iter()
                    .flat_map(|clause| [&clause.condition, &clause.result]),
            ) {
                for id in e.table.ids() {
                    let crate::compiler::parsing::ExpressionKind::ListCommand {
                        list,
                        command: crate::compiler::parsing::ListCommand::Key { fields },
                    } = e.table.kind(id)
                    else {
                        continue;
                    };
                    let mut origin = *list;
                    while let crate::compiler::parsing::ExpressionKind::ListCommand {
                        list, ..
                    } = e.table.kind(origin)
                    {
                        origin = *list;
                    }
                    let crate::compiler::parsing::ExpressionKind::Reference(r) =
                        e.table.kind(origin)
                    else {
                        continue;
                    };
                    if r.segments.is_empty() {
                        if let Some(rows) = scopes[i]
                            .labels
                            .get(r.name.as_str())
                            .and_then(|&label| local_list(&scopes[i], label))
                        {
                            set_key(&mut scopes, &rows, fields, &span(&rule.source_location))?;
                        }
                    }
                }
            }
        }
        // A selectable row with imported fields needs its own definitions:
        // passing the row's open leaves adds sealed ports to its descendants.
        // The standalone use keeps its own open descendant inputs. A Core
        // definition also has one key, so independent keys require copies.
        for (list, alias) in scopes[i].templates.clone() {
            let Some(versions) = scopes[i].alternatives.get(&alias).cloned() else {
                continue;
            };
            let row = scopes[i].rows[&list];
            let distinct_keys = scopes[i].templates.iter().any(|(&other, &name)| {
                alias == name && scopes[scopes[i].rows[&other]].fields != scopes[row].fields
            });
            let mut needs_ports = false;
            for &(_, v) in &versions {
                for data in &scopes[v].spec.data {
                    if !matches!(data.value, DataValue::Definition { .. })
                        || matches!(
                            data.value,
                            DataValue::Definition {
                                base: Some(crate::compiler::parsing::ParentType::List { .. }),
                                ..
                            }
                        )
                        || inherited_fallback(&scopes, v, data)?.is_some()
                    {
                        needs_ports = true;
                        break;
                    }
                }
            }
            if list == alias || (!distinct_keys && !needs_ports) {
                continue;
            }
            for (_, v) in versions {
                let copy = scopes[v].clone();
                let site = copy.at.clone();
                let index = add_scope(&mut scopes, &mut count, copy, &site, resources)?;
                scopes[row].row_candidates.insert(v, index);
            }
        }
        i += 1;
    }
    // A row that reads a book input needs a calculated application.
    // Keep the book import off the open request row.
    // A list sealed with named uses has no request rows. Apply its
    // template directly at each copy, without a second storage instance
    // that could not read its configured unit sizes.
    let mut sealed_rows = BTreeSet::new();
    for host in 0..scopes.len() {
        for (alias, child) in scopes[host].children.clone() {
            let Some(DataValue::Import { bindings, .. }) =
                scopes[host].spec.data.get(alias).map(|d| &d.value)
            else {
                continue;
            };
            for binding in bindings {
                let crate::compiler::parsing::UsesBindingRhs::References { targets } = &binding.rhs
                else {
                    continue;
                };
                if targets.is_empty()
                    || !targets.iter().all(|r| {
                        r.segments.is_empty()
                            && scopes[host]
                                .labels
                                .get(r.name.as_str())
                                .is_some_and(|l| scopes[host].children.contains_key(l))
                    })
                {
                    continue;
                }
                let owner = binding.path.segments.iter().try_fold(child, |owner, part| {
                    let scope = &scopes[owner];
                    scope
                        .children
                        .get(scope.labels.get(part.as_str())?)
                        .copied()
                });
                let Some((child, list)) = owner.and_then(|owner| {
                    let &list = scopes[owner].labels.get(binding.path.name.as_str())?;
                    scopes[owner]
                        .rows
                        .contains_key(&list)
                        .then_some((owner, list))
                }) else {
                    continue;
                };
                sealed_rows.insert((child, list));
                if let Some(&template) = scopes[child].templates.get(&list) {
                    if !scopes[child].alternatives.contains_key(&template) {
                        scopes[child].templates.remove(&list);
                        scopes[child].fixed_templates.insert(list, template);
                    }
                }
            }
        }
    }
    let mut recursive = BTreeSet::new();
    let mut shared = BTreeMap::<usize, BTreeSet<usize>>::new();
    for d in (0..scopes.len()).rev() {
        if scopes[d].recursive_template.is_some()
            || scopes[d].children.values().any(|v| recursive.contains(v))
        {
            recursive.insert(d);
        }
        if scopes[d].spec.rules.iter().any(|rule| {
            std::iter::once(&rule.expression)
                .chain(
                    rule.unless_clauses
                        .iter()
                        .flat_map(|c| [&c.condition, &c.result]),
                )
                .any(|expr| {
                    expr.table.ids().any(|id| {
                        use crate::compiler::parsing::ExpressionKind::*;
                        match expr.table.kind(id) {
                            Reference(r) => r.name == "now" && r.segments.is_empty(),
                            DateCalendar(..) | DateRelative(..) | PastFutureRange(..) => true,
                            _ => false,
                        }
                    })
                })
        }) {
            shared.entry(d).or_default();
        }
        for (&field, &child) in &scopes[d].children {
            if scopes[child].global_alias.is_some() {
                shared.entry(d).or_default().insert(field);
            } else if shared.contains_key(&child) {
                shared.entry(d).or_default();
            }
        }
    }
    for d in 0..scopes.len() {
        for (&list, &row) in &scopes[d].rows.clone() {
            if d != row
                && shared.contains_key(&row)
                && !scopes[row].rows.values().any(|&child| child == row)
                && !scopes[d].mapped_list(list)
                && !sealed_rows.contains(&(d, list))
            {
                scopes[d].book_rows.insert(list);
            }
        }
        let lists = scopes[d]
            .templates
            .keys()
            .chain(&scopes[d].book_rows)
            .copied()
            .collect::<Vec<_>>();
        for list in lists {
            if scopes[d].mapped_children.contains_key(&list) {
                continue;
            }
            let row = scopes[d].rows[&list];
            let mut sealed = BTreeMap::<usize, BTreeSet<usize>>::new();
            let mut pending = vec![row];
            while let Some(owner) = pending.pop() {
                if let Some(fields) = shared.get(&owner) {
                    sealed.insert(owner, fields.clone());
                    pending.extend(
                        scopes[owner]
                            .children
                            .values()
                            .copied()
                            .filter(|&v| scopes[v].global_alias.is_none()),
                    );
                }
            }
            if let Some(&alias) = scopes[d]
                .templates
                .get(&list)
                .filter(|&&alias| alias != list)
            {
                let DataValue::Import { bindings, .. } = &scopes[d].spec.data[alias].value else {
                    unreachable!("BUG: a row template is an import")
                };
                // Mapping a separate storage row would create its recursive
                // children before the parent's bindings are in scope. For
                // supplied rows, capture direct bindings on the list instead.
                let inherited = scopes[d].bound_below(alias).collect::<Vec<_>>();
                if recursive.contains(&row)
                    && sealed.is_empty()
                    && inherited.is_empty()
                    && !scopes[d].alternatives.contains_key(&alias)
                    && bindings
                        .iter()
                        .all(|b| scopes[row].row_input(&b.path).is_some())
                {
                    scopes[d].templates.remove(&list);
                    scopes[d].direct_templates.insert(list, alias);
                    continue;
                }
                for binding in bindings {
                    seal_path(
                        &scopes,
                        &mut sealed,
                        row,
                        &binding.path,
                        &span(&binding.source_location),
                    )?;
                }
                for (path, at) in &inherited {
                    seal_path(&scopes, &mut sealed, row, path, at)?;
                }
            }
            if let Some(alias) = scopes[d]
                .templates
                .get(&list)
                .copied()
                .filter(|l| scopes[d].alternatives.contains_key(l))
            {
                prepare_selection_storage(
                    &mut scopes,
                    d,
                    alias,
                    row,
                    sealed,
                    &mut count,
                    resources,
                )?;
                let versions = &scopes[d].alternatives[&alias];
                let s = &scopes[row];
                let mut keys = Vec::new();
                for &(_, v) in versions {
                    let v = s.row_candidates.get(&v).copied().unwrap_or(v);
                    let fields = s
                        .fields
                        .iter()
                        .map(|&field| {
                            let data = s.spec.data.get(field).ok_or_else(|| {
                                error(
                                    Code::InvalidListKey,
                                    &s.at,
                                    "selectable row keys must name input fields",
                                )
                            })?;
                            let name = data.reference.name.as_str();
                            scopes[v]
                                .labels
                                .get(name)
                                .copied()
                                .filter(|&l| {
                                    l < scopes[v].spec.data.len()
                                        && !scopes[v].children.contains_key(&l)
                                })
                                .ok_or_else(|| {
                                    error(
                                        Code::InvalidListKey,
                                        &scopes[v].at,
                                        format!("selectable row key requires input {name}"),
                                    )
                                })
                        })
                        .collect::<Result<Vec<_>, Error>>()?;
                    if !fields.is_empty() {
                        assert!(
                            scopes[v].fields.is_empty() || scopes[v].fields == fields,
                            "BUG: selectable lists with different keys have separate definitions"
                        );
                        keys.push((v, fields));
                    }
                }
                for (v, fields) in keys {
                    scopes[v].fields = fields;
                }
                continue;
            }
            // Binding expressions run on the calculated parent. Split the
            // inputs of every child with bindings, even when the expression
            // reads both a shared input and data local to the row.
            let mut storage = Vec::new();
            while let Some((owner, mut fields)) = sealed.pop_first() {
                // Keep the wrapper in row storage. Inherited constraints can
                // reference its units even when all descendants are shared.
                for (&field, &child) in &scopes[owner].children {
                    let wrapper = &scopes[child];
                    if wrapper.global_alias.is_some() && !wrapper.children.is_empty() {
                        fields.remove(&field);
                        let shared = sealed.entry(child).or_default();
                        shared.extend((0..wrapper.spec.data.len()).filter(|label| {
                            wrapper
                                .children
                                .get(label)
                                .is_none_or(|&v| scopes[v].global_alias.is_some())
                        }));
                    }
                }
                seal_children(&scopes, &mut sealed, owner)?;
                storage.push((owner, fields));
            }
            for (owner, fields) in storage.into_iter().rev() {
                let mut raw = scopes[owner].clone();
                // Storage holds each inner list once. Its owning calculated
                // instance maps the configured template over those rows.
                // A nested selectable template, like its list copies, stores
                // only open inputs. Its selector runs in the calculated row.
                for (&list, &alias) in &raw.templates {
                    if raw.alternatives.remove(&alias).is_some() {
                        raw.children.insert(alias, raw.rows[&list]);
                    }
                }
                raw.templates.clear();
                raw.book_rows.clear();
                let mut copies = Vec::new();
                for child in raw.children.values_mut() {
                    if let Some(storage) = scopes[*child].storage {
                        *child = storage;
                        copies.push(storage);
                    }
                }
                raw.fields.clear();
                raw.open_fields = Some(
                    (0..raw.spec.data.len())
                        .filter(|i| !fields.contains(i) && raw.recursive_template != Some(*i))
                        .collect(),
                );
                // Request rows need unit tables to decode supplied amounts. A
                // table-only copy exposes no book inputs, and the
                // calculated row reads the sizes that depend on them.
                for (&field, child) in &mut raw.children {
                    let source = &scopes[*child];
                    if source.global_alias.is_none()
                        || !source.children.is_empty()
                        || !source.alternatives.is_empty()
                    {
                        continue;
                    }
                    let declares_units = source.spec.data.iter().any(|input| {
                        matches!(&input.value, DataValue::Definition { constraints: Some(constraints), .. }
                            if constraints.iter().any(|command| {
                                command.command
                                    == crate::compiler::parsing::TypeConstraintCommand::Unit
                            }))
                    });
                    if !declares_units {
                        continue;
                    }
                    let mut table = source.clone();
                    table.open_fields = Some(BTreeSet::new());
                    let at = table.at.clone();
                    *child = add_scope(&mut scopes, &mut count, table, &at, resources)?;
                    copies.push(*child);
                    raw.open_fields
                        .as_mut()
                        .expect("BUG: row storage has open fields")
                        .insert(field);
                }
                defer_selections(&mut scopes, owner, &mut raw, &mut count, resources)?;
                let at = raw.at.clone();
                let storage = add_scope(&mut scopes, &mut count, raw, &at, resources)?;
                for child in copies {
                    scopes[child].parent = Some(storage);
                }
                scopes[owner].storage = Some(storage);
            }
        }
    }
    for d in 0..scopes.len() {
        for list in scopes[d].variant_rows.keys().copied().collect::<Vec<_>>() {
            let raw = &scopes[scopes[d].rows[&list]];
            let mut rows = Vec::new();
            for label in 1..raw.spec.data.len() {
                if let Some(versions) = raw.alternatives.get(&label) {
                    rows.extend(versions.iter().map(|(_, v)| *v));
                } else {
                    rows.push(raw.children[&label]);
                }
            }
            scopes[d].variant_rows.insert(list, rows);
        }
    }
    // A rule used as an argument can supply either one instance or a list.
    // Resolve those sources before linking their destinations. Other programs
    // need only the final pass over the linked rows.
    if scopes.iter().enumerate().any(|(host, scope)| {
        scope.children.iter().any(|(&alias, &child)| {
            let Some(DataValue::Import { bindings, .. }) =
                scope.spec.data.get(alias).map(|d| &d.value)
            else {
                return false;
            };
            bindings.iter().any(|binding| {
                let UsesBindingRhs::References { targets } = &binding.rhs else {
                    return false;
                };
                let [target] = targets.as_slice() else {
                    return false;
                };
                binding_member(&scopes, child, &binding.path).is_some_and(|(d, l)| {
                    scopes[d].rows.contains_key(&l) || scopes[d].children.contains_key(&l)
                }) && binding_member(&scopes, host, target)
                    .is_some_and(|(d, l)| l >= scopes[d].spec.data.len())
            })
        })
    }) {
        resolve_instances(&mut scopes)?;
    }
    expand_import_bindings(&mut scopes)?;
    link_list_arguments(&mut scopes, resources)?;
    resolve_instances(&mut scopes)?;
    let mut aliases = BTreeMap::new();
    for scope in &scopes {
        let Some(alias) = scope.global_alias else {
            continue;
        };
        let owner = scope.parent.expect("BUG: global alias has a consumer");
        let target = (&scope.book, &scope.spec.name);
        if aliases
            .insert((&scopes[owner].book, alias), target)
            .is_some_and(|other| other != target)
        {
            return Err(error(
                Code::InvalidBookInput,
                &scope.at,
                format!("global alias {alias} refers to different specs in the same book"),
            ));
        }
    }
    Ok(scopes)
}

/// The expressions of a rule: its value, and the condition and value of each branch.
fn expressions(rule: &LemmaRule) -> impl Iterator<Item = &Expression> {
    std::iter::once(&rule.expression).chain(
        rule.unless_clauses
            .iter()
            .flat_map(|clause| [&clause.condition, &clause.result]),
    )
}

/// The same expressions in the same order, to change them.
fn expressions_mut(rule: &mut LemmaRule) -> impl Iterator<Item = &mut Expression> {
    std::iter::once(&mut rule.expression).chain(
        rule.unless_clauses
            .iter_mut()
            .flat_map(|clause| [&mut clause.condition, &mut clause.result]),
    )
}

/// The named values that a list command adds, with the list that receives them.
fn named_values(
    e: &Expression,
    id: ExprId,
) -> Option<(
    ExprId,
    impl Iterator<Item = &crate::compiler::parsing::Reference>,
)> {
    use crate::compiler::parsing::{ExpressionKind as Expr, ListAddRows, ListCommand};
    let Expr::ListCommand {
        list,
        command: ListCommand::Add {
            rows: ListAddRows::Values(values),
        },
    } = e.table.kind(id)
    else {
        return None;
    };
    let paths = values
        .iter()
        .filter_map(|&value| match e.table.kind(value) {
            Expr::Reference(path) => Some(path),
            _ => None,
        });
    Some((*list, paths))
}

/// The list commands of an expression, from the last to the first.
fn spine(e: &Expression) -> impl Iterator<Item = ExprId> + '_ {
    let next = |id: ExprId| match e.table.kind(id) {
        crate::compiler::parsing::ExpressionKind::ListCommand { list, .. } => Some((id, *list)),
        _ => None,
    };
    std::iter::successors(next(e.root), move |&(_, list)| next(list)).map(|(id, _)| id)
}

/// The expression that a chain of list commands starts from.
fn list_origin(e: &Expression, mut id: ExprId) -> ExprId {
    while let crate::compiler::parsing::ExpressionKind::ListCommand { list, .. } = e.table.kind(id)
    {
        id = *list;
    }
    id
}

/// The rows of a list that the spec itself declares or gives.
fn local_list(scope: &Scope, label: usize) -> Option<Vec<usize>> {
    scope
        .variant_rows
        .get(&label)
        .cloned()
        .or_else(|| scope.rows.get(&label).map(|&row| vec![row]))
        .or_else(|| scope.catalogs.get(&label).cloned())
}

/// The rows that a list in a rule starts from, as far as the spec itself shows them.
fn list_start<'a>(
    scope: &Scope<'a>,
    rule: &'a LemmaRule,
    e: &'a Expression,
    list: ExprId,
) -> Vec<usize> {
    use crate::compiler::parsing::ExpressionKind as Expr;
    let mut label = scope.labels[rule.name.as_str()];
    let mut start = e.table.kind(list_origin(e, list));
    // Each step reads another rule. A cycle is reported with the calculation.
    for _ in 0..=scope.spec.rules.len() {
        match start {
            Expr::ListType { element } => {
                return typed_list(element)
                    .and_then(|name| scope.typed_rows.get(&(label, name)))
                    .map(|&row| vec![row])
                    .unwrap_or_default();
            }
            Expr::Reference(path) if path.segments.is_empty() => {
                let Some(&source) = scope.labels.get(path.name.as_str()) else {
                    break;
                };
                if let Some(rows) = local_list(scope, source) {
                    return rows;
                }
                let Some(rule) = source
                    .checked_sub(scope.spec.data.len())
                    .map(|index| &scope.spec.rules[index])
                else {
                    break;
                };
                label = source;
                let e = &rule.expression;
                start = e.table.kind(list_origin(e, e.root));
            }
            _ => break,
        }
    }
    Vec::new()
}

/// Add one row definition, with a definition for each version that its spec can have.
fn add_row<'a>(
    scopes: &mut Vec<Scope<'a>>,
    count: &mut usize,
    candidates: Vec<(Option<u64>, Scope<'a>)>,
    fields: Option<&Vec<crate::compiler::parsing::Reference>>,
    at: &Span,
    resources: &crate::compiler::ResourceLimits,
) -> Result<usize, Error> {
    let mut versions = Vec::new();
    for (start, mut child) in candidates {
        if let Some(fields) = fields {
            assign_key(&mut child, fields, at.clone())?;
        }
        let index = add_scope(scopes, count, child, at, resources)?;
        versions.push((start, index));
    }
    let index = versions[0].1;
    if versions.len() > 1 {
        scopes[index].catalog_versions = versions;
    }
    Ok(index)
}

/// Give the rows of a list their key. The fields are those of one spec.
fn set_key(
    scopes: &mut [Scope],
    rows: &[usize],
    fields: &[crate::compiler::parsing::Reference],
    at: &Span,
) -> Result<(), Error> {
    if rows.is_empty() {
        return Ok(());
    }
    if instances::mixed(scopes, rows) {
        return Err(instances::mixed_key(scopes, rows, at));
    }
    for &row in rows {
        for (_, other) in scopes[row].catalog_versions.clone().into_iter().skip(1) {
            assign_key(&mut scopes[other], fields, at.clone())?;
        }
        assign_key(&mut scopes[row], fields, at.clone())?;
    }
    Ok(())
}

type Readers = BTreeMap<(usize, usize), BTreeSet<(usize, usize)>>;

/// The names in the value of a rule. They read no row around them.
struct RuleNames<'r> {
    reader: (usize, usize),
    readers: &'r mut Readers,
}

impl instances::Names for RuleNames<'_> {
    fn field(
        &self,
        _path: &crate::compiler::parsing::Reference,
    ) -> Result<Option<instances::Field>, Error> {
        Ok(None)
    }

    fn read(&mut self, rule: (usize, usize)) {
        self.readers.entry(rule).or_default().insert(self.reader);
    }
}

/// Find the instances that every rule can give, in all of its branches. A rule
/// is read again only when a rule that it reads turns out to give more.
fn resolve_instances(scopes: &mut [Scope]) -> Result<(), Error> {
    use crate::compiler::parsing::ExpressionKind as Expr;
    let mut rules = Vec::new();
    for (d, scope) in scopes.iter_mut().enumerate() {
        scope.catalogs.clear();
        scope.row_results.clear();
        for (n, rule) in scope.spec.rules.iter().enumerate() {
            let gives = |e: &Expression| {
                matches!(
                    e.root_kind(),
                    Expr::Reference(_)
                        | Expr::Member { .. }
                        | Expr::List
                        | Expr::ListType { .. }
                        | Expr::ListCommand { .. }
                )
            };
            if gives(&rule.expression) || rule.unless_clauses.iter().any(|c| gives(&c.result)) {
                rules.push((d, scope.spec.data.len() + n));
            }
        }
    }
    let mut readers = Readers::new();
    let mut waiting = rules.iter().copied().collect::<BTreeSet<_>>();
    let mut queue = std::collections::VecDeque::from(rules);
    while let Some((d, label)) = queue.pop_front() {
        waiting.remove(&(d, label));
        let scope = &scopes[d];
        let rule = &scope.spec.rules[label - scope.spec.data.len()];
        let at = span(&rule.source_location);
        let known = scope
            .catalogs
            .get(&label)
            .or_else(|| scope.row_results.get(&label));
        let mut result: Option<instances::Instances> = None;
        for e in std::iter::once(&rule.expression)
            .chain(rule.unless_clauses.iter().map(|clause| &clause.result))
        {
            let mut expressions = instances::Expressions {
                scopes,
                d,
                rule: label,
                table: &e.table,
                known: BTreeMap::new(),
            };
            let mut names = RuleNames {
                reader: (d, label),
                readers: &mut readers,
            };
            let found = expressions.at(e.root, &at, &mut names);
            // A failing path is reported when the expression itself is lowered.
            let Some(found) = found.ok().flatten() else {
                continue;
            };
            match &mut result {
                None => result = Some(found),
                Some(result) if result.list == found.list => {
                    let keyed = result.keyed || found.keyed;
                    result.extend(&found.rows);
                    if keyed && instances::mixed(scopes, &result.rows) {
                        return Err(instances::mixed_key(scopes, &result.rows, &at));
                    }
                }
                Some(_) => (),
            }
        }
        let Some(result) = result.filter(|result| !result.rows.is_empty()) else {
            continue;
        };
        if known.is_some_and(|known| known.len() == result.rows.len()) {
            continue;
        }
        let scope = &mut scopes[d];
        if result.list {
            if result.keyed {
                scope.keyed_rows.insert(label);
            }
            scope.catalogs.insert(label, result.rows);
        } else {
            scope.row_results.insert(label, result.rows);
        }
        for &reader in readers.get(&(d, label)).into_iter().flatten() {
            if waiting.insert(reader) {
                queue.push_back(reader);
            }
        }
    }
    Ok(())
}

/// Resolve a binding path through the caller's selected imports.
pub(super) fn binding_member(
    scopes: &[Scope],
    mut owner: usize,
    path: &Reference,
) -> Option<(usize, usize)> {
    for name in &path.segments {
        let scope = &scopes[owner];
        owner = *scope.children.get(scope.labels.get(name.as_str())?)?;
    }
    Some((owner, *scopes[owner].labels.get(path.name.as_str())?))
}

/// A whole import supplies its open inputs lazily. Keeping the receiving
/// application local gives each copy its own instance and row paths.
fn expand_import_bindings(scopes: &mut [Scope]) -> Result<(), Error> {
    for host in 0..scopes.len() {
        let mut expanded = BTreeMap::new();
        for (&alias, &child) in &scopes[host].children {
            let Some(DataValue::Import { bindings, .. }) =
                scopes[host].spec.data.get(alias).map(|d| &d.value)
            else {
                continue;
            };
            let mut result = Vec::new();
            let mut start = 0;
            for (index, binding) in bindings.iter().enumerate() {
                let Some((owner, field)) = binding_member(scopes, child, &binding.path) else {
                    continue;
                };
                let Some(&receiver) = scopes[owner].children.get(&field) else {
                    continue;
                };
                if scopes[owner].rows.contains_key(&field) {
                    continue;
                }
                let UsesBindingRhs::References { targets } = &binding.rhs else {
                    continue;
                };
                let [target] = targets.as_slice() else {
                    continue;
                };
                let at = span(&binding.source_location);
                let Some((source, label)) = binding_member(scopes, host, target) else {
                    continue;
                };
                let sources = super::lower::instances_of(&scopes[source], label);
                if sources.is_empty() {
                    continue;
                }
                if sources
                    .iter()
                    .any(|&v| !std::ptr::eq(scopes[v].spec, scopes[receiver].spec))
                {
                    return Err(error(
                        Code::InvalidBinding,
                        &at,
                        format!(
                            "{} requires an instance of {}, got {}",
                            binding.path,
                            scopes[receiver].identity(),
                            instances::names(scopes, &sources)
                        ),
                    ));
                }
                if !scopes[owner].bound_on(field).is_empty() {
                    return Err(error(
                        Code::DuplicateBinding,
                        &at,
                        format!("{} already has bindings", binding.path),
                    ));
                }
                result.extend_from_slice(&bindings[start..index]);
                start = index + 1;
                let project = |prefix: &Reference, path: &Reference| {
                    let mut segments = prefix.full_path();
                    segments.extend_from_slice(&path.segments);
                    Reference {
                        segments,
                        name: path.name.clone(),
                    }
                };
                for (_, path) in
                    super::lower::inherited_inputs(scopes, receiver, std::iter::empty(), true)
                {
                    result.push(UsesBinding {
                        path: project(&binding.path, &path),
                        rhs: UsesBindingRhs::References {
                            targets: vec![project(target, &path)],
                        },
                        source_location: binding.source_location.clone(),
                    });
                }
            }
            if start != 0 {
                result.extend_from_slice(&bindings[start..]);
                expanded.insert(alias, result);
            }
        }
        scopes[host].expanded_bindings = expanded;
    }
    Ok(())
}

fn link_list_arguments(
    scopes: &mut [Scope],
    resources: &crate::compiler::ResourceLimits,
) -> Result<(), Error> {
    let mut links = BTreeMap::new();
    let mut copies = vec![Vec::new(); scopes.len()];
    let mut own_rows = BTreeMap::<usize, (usize, Vec<usize>)>::new();
    let mut placed = Vec::new();
    let mut sites = scopes.iter().map(|s| s.at.clone()).collect::<Vec<_>>();
    for (host, scope) in scopes.iter().enumerate() {
        for (&list, &alias) in &scope.templates {
            if let Some(&source) = scope.children.get(&alias) {
                placed.push((scope.rows[&list], source));
            }
        }
        for (&list, rows) in &scope.fallback {
            for &(_, _, alias) in rows {
                if let Some(source) = alias.and_then(|a| scope.children.get(&a)) {
                    placed.push((scope.rows[&list], *source));
                }
            }
        }
        for (&alias, &child) in &scope.children {
            let Some(DataValue::Import { bindings, .. }) =
                scope.spec.data.get(alias).map(|d| &d.value)
            else {
                continue;
            };
            for b in scope.expanded_bindings.get(&alias).unwrap_or(bindings) {
                let Some(child) = b.path.segments.iter().try_fold(child, |d, part| {
                    let owner = &scopes[d];
                    owner
                        .children
                        .get(owner.labels.get(part.as_str())?)
                        .copied()
                }) else {
                    continue;
                };
                let Some(&label) = scopes[child].labels.get(b.path.name.as_str()) else {
                    continue;
                };
                let Some(&declared) = scopes[child].rows.get(&label) else {
                    continue;
                };
                let at = span(&b.source_location);
                let crate::compiler::parsing::UsesBindingRhs::References { targets } = &b.rhs
                else {
                    return Err(error(
                        Code::InvalidList,
                        &at,
                        "expected a list or named use",
                    ));
                };
                sites[child] = at.clone();
                let mut source = None;
                let mut forwarded = None;
                for r in targets {
                    let mut origin = host;
                    for name in &r.segments {
                        let owner = &scopes[origin];
                        origin = *owner
                            .labels
                            .get(name.as_str())
                            .and_then(|l| owner.children.get(l))
                            .ok_or_else(|| {
                                error(Code::InvalidImport, &at, format!("unknown instance {name}"))
                            })?;
                    }
                    let owner = &scopes[origin];
                    let &member = owner.labels.get(r.name.as_str()).ok_or_else(|| {
                        error(
                            Code::InvalidRow,
                            &at,
                            format!("unknown row source {}", r.name),
                        )
                    })?;
                    if owner.alternatives.contains_key(&member) && !owner.inherited(member) {
                        return Err(error(
                            Code::InvalidBinding,
                            &at,
                            format!(
                                "cannot seal `uses {}` into a list: it uses `-> effective`",
                                r.name
                            ),
                        ));
                    }
                    let rows = if let Some(rows) = owner.singleton_source(member, r) {
                        if targets.len() != 1 {
                            return Err(error(
                                Code::InvalidList,
                                &at,
                                "expected one list or a sequence of named uses",
                            ));
                        }
                        forwarded = Some((origin, member));
                        rows.to_vec()
                    } else if let Some(&target) = owner.children.get(&member) {
                        copies[child].push(target);
                        placed.push((declared, target));
                        if std::ptr::eq(scopes[declared].spec, scopes[child].spec) {
                            own_rows
                                .entry(child)
                                .or_insert_with(|| (label, Vec::new()))
                                .1
                                .push(target);
                        }
                        vec![if declared == child { target } else { declared }]
                    } else {
                        if targets.len() != 1 {
                            return Err(error(
                                Code::InvalidList,
                                &at,
                                "expected one list or a sequence of named uses",
                            ));
                        }
                        forwarded = Some((origin, member));
                        local_list(owner, member).ok_or_else(|| {
                            error(Code::InvalidList, &at, "expected a list or named use")
                        })?
                    };
                    if instances::mixed(scopes, &rows) {
                        return Err(error(
                            Code::InvalidRow,
                            &at,
                            format!(
                                "{} takes instances of {}. {r} holds instances of {}",
                                b.path,
                                scopes[declared].identity(),
                                instances::names(scopes, &rows)
                            ),
                        ));
                    }
                    let row = rows[0];
                    let instance = owner.children.get(&member).copied().unwrap_or(row);
                    if !std::ptr::eq(scopes[declared].spec, scopes[instance].spec)
                        || scopes[child].keyed_rows.contains(&label)
                            && scopes[declared].fields != scopes[instance].fields
                            && !owner.children.contains_key(&member)
                    {
                        return Err(error(
                            Code::InvalidRow,
                            &at,
                            "The row spec or key does not match the receiving list.",
                        ));
                    }
                    source.get_or_insert(row);
                }
                if let Some(row) = source {
                    if links.insert((child, label), (row, forwarded)).is_some() {
                        return Err(error(Code::DuplicateBinding, &at, "duplicate list binding"));
                    }
                }
            }
        }
    }
    // Appended field pairs may forward another instance's list, just
    // like a list argument on a named use. Link to its actual row definition.
    for scope in scopes.iter() {
        for rule in &scope.spec.rules {
            let expression = &rule.expression;
            let Some(rows) = scope.catalogs.get(&scope.labels[rule.name.as_str()]) else {
                continue;
            };
            let mut cursor = expression.root;
            while let crate::compiler::parsing::ExpressionKind::ListCommand { list, command } =
                expression.table.kind(cursor)
            {
                cursor = *list;
                if let crate::compiler::parsing::ListCommand::Add {
                    rows: crate::compiler::parsing::ListAddRows::Values(values),
                } = command
                {
                    for &value in values {
                        if let crate::compiler::parsing::ExpressionKind::Reference(reference) =
                            expression.table.kind(value)
                        {
                            if let Some((_, sources)) = copied_use(scope, reference) {
                                let row = receiving_row(scopes, rows, &sources);
                                placed.extend(
                                    row.filter(|_| sources.len() == 1)
                                        .map(|row| (row, sources[0])),
                                );
                            }
                        }
                    }
                }
                let crate::compiler::parsing::ListCommand::Add {
                    rows: crate::compiler::parsing::ListAddRows::FieldPairs(pairs),
                } = command
                else {
                    continue;
                };
                for (field, id) in pairs {
                    let crate::compiler::parsing::ExpressionKind::Reference(reference) =
                        expression.table.kind(*id)
                    else {
                        continue;
                    };
                    let Some(owner) = reference.segments.iter().try_fold(scope, |s, part| {
                        Some(&scopes[*s.children.get(s.labels.get(part.as_str())?)?])
                    }) else {
                        continue;
                    };
                    let Some(member) = owner.labels.get(reference.name.as_str()) else {
                        continue;
                    };
                    let Some(targets) = local_list(owner, *member)
                        .filter(|targets| !instances::mixed(scopes, targets))
                    else {
                        continue;
                    };
                    let target = targets[0];
                    // The type of the list says which spec builds a row of values.
                    let row = rows[0];
                    let versions = &scopes[row].catalog_versions;
                    for row in std::iter::once(row).chain(versions.iter().skip(1).map(|&(_, v)| v))
                    {
                        let Some(&label) =
                            scopes[row].labels.get(field.name.as_str()).filter(|label| {
                                field.segments.is_empty() && scopes[row].rows.contains_key(label)
                            })
                        else {
                            continue;
                        };
                        let expected = &scopes[scopes[row].rows[&label]];
                        if std::ptr::eq(expected.spec, scopes[target].spec)
                            && expected.fields == scopes[target].fields
                        {
                            links.entry((row, label)).or_insert((target, None));
                        }
                    }
                }
            }
        }
    }
    // Each named occurrence creates its own application, including every
    // nested occurrence. Check the expanded size before building the tree.
    let mut sizes = vec![0usize; scopes.len()];
    let limit = resources.max_expression_count;
    let mut total = 0usize;
    let mut depths = vec![0usize; scopes.len()];
    for i in super::lower::evidence::dependency_order(copies.clone(), 0..scopes.len(), |i| {
        sites[i].clone()
    })? {
        // Rows of a recursive list have one definition. The deepest of them has
        // a definition for every level that the others need.
        if let Some((label, sources)) = own_rows.get(&i) {
            let mut deepest = sources[0];
            for &source in sources {
                if depths[source] > depths[deepest] {
                    deepest = source;
                }
            }
            depths[i] = 1 + depths[deepest];
            if scopes[i].rows[label] == i {
                links.insert((i, *label), (deepest, None));
            }
        }
        for &source in &copies[i] {
            sizes[i] += 1 + sizes[source];
            if sizes[i] > limit - total {
                return Err(error(
                    Code::PlanningLimit,
                    &sites[i],
                    "expanded calculation exceeds configured size limits",
                ));
            }
        }
        total += sizes[i];
    }
    // A row that itself carries a bound list needs the same element
    // definition as the named source's list. The instance remains fresh.
    placed.sort_by_key(|&(_, alias)| std::cmp::Reverse(depths[alias]));
    for (row, alias) in placed {
        for &field in scopes[alias].rows.keys() {
            if let Some(&(target, _)) = links.get(&(alias, field)) {
                links
                    .entry((row, field))
                    .or_insert((target, Some((alias, field))));
            } else if row != alias
                && scopes[alias].rows[&field] == alias
                && scopes[row].rows.get(&field) == Some(&row)
            {
                // The source fills its own self-list. The copy reads those
                // rows, so its list has their definition.
                links
                    .entry((row, field))
                    .or_insert((alias, Some((alias, field))));
            }
        }
    }
    let names = links.keys().copied().collect::<Vec<_>>();
    let dependencies = links
        .values()
        .map(|(_, source)| {
            source
                .and_then(|m| names.binary_search(&m).ok())
                .into_iter()
                .collect()
        })
        .collect();
    for index in super::lower::evidence::dependency_order(dependencies, 0..names.len(), |i| {
        sites[names[i].0].clone()
    })? {
        let (child, label) = names[index];
        let (declared, source) = links[&(child, label)];
        let row = source
            .and_then(|(owner, field)| scopes[owner].rows.get(&field))
            .copied()
            .unwrap_or(declared);
        // A key on an expression is a view. Its scan runs on the forwarded
        // row definition, while numbered lookup on the source stays numbered.
        if source.is_some() {
            let target = scopes[child].rows[&label];
            if !scopes[target].fields.is_empty() {
                if !scopes[row].fields.is_empty() && scopes[row].fields != scopes[target].fields {
                    return Err(error(
                        Code::InvalidListKey,
                        &sites[child],
                        "a row definition has one key",
                    ));
                }
                scopes[row].fields = scopes[target].fields.clone();
            }
        }
        if let Some((origin, member)) =
            source.filter(|_| scopes[child].templates.contains_key(&label))
        {
            let target = scopes[child].rows[&label];
            if let Some(raw) = scopes[target].storage {
                let open = scopes[raw]
                    .open_fields
                    .as_ref()
                    .expect("BUG: template storage fields");
                let owner = &scopes[origin];
                let check = |name: &str| -> Result<(), Error> {
                    if scopes[target]
                        .labels
                        .get(name)
                        .is_some_and(|l| !open.contains(l))
                    {
                        return Err(error(
                            Code::DuplicateBinding,
                            &sites[child],
                            format!("a value is filled once: {name} is bound by the list template"),
                        ));
                    }
                    Ok(())
                };
                if let Some(rows) = owner.fallback.get(&member) {
                    for &(_, index, alias) in rows {
                        if let Some(alias) = alias {
                            if let DataValue::Import { bindings, .. } =
                                &owner.spec.data[alias].value
                            {
                                for b in bindings {
                                    check(&b.path.name)?;
                                }
                            }
                        } else if let DataValue::Definition {
                            list: Some(list), ..
                        } = &owner.spec.data[member].value
                        {
                            if let crate::compiler::parsing::InstanceListRow::Fields {
                                bindings,
                                ..
                            } = &list.rows[index]
                            {
                                for b in bindings {
                                    check(&b.path.name)?;
                                }
                            }
                        }
                    }
                } else if let Some(rule) = member
                    .checked_sub(owner.spec.data.len())
                    .and_then(|l| owner.spec.rules.get(l))
                {
                    let expression = &rule.expression;
                    let mut cursor = expression.root;
                    while let crate::compiler::parsing::ExpressionKind::ListCommand {
                        list,
                        command,
                    } = expression.table.kind(cursor)
                    {
                        cursor = *list;
                        if let crate::compiler::parsing::ListCommand::Add {
                            rows: crate::compiler::parsing::ListAddRows::FieldPairs(pairs),
                        } = command
                        {
                            for (field, _) in pairs {
                                check(&field.name)?;
                            }
                        }
                    }
                }
                scopes[child].forwarded_rows.insert(label, row);
                if let Some(raw) = scopes[child].storage {
                    scopes[raw].rows.insert(label, row);
                }
                continue;
            }
        }
        scopes[child].rows.insert(label, row);
        if let Some(raw) = scopes[child].storage {
            scopes[raw].rows.insert(label, row);
        }
    }
    Ok(())
}

/// Positions of named rows that require a single version of the receiving list.
/// Only the cross-period comparison needs a copy without these rows.
enum GivenRows {
    Bindings(usize, Vec<bool>),
    List(usize),
    Fields(usize, usize, ExprId, Vec<bool>),
}

impl GivenRows {
    fn remove(self, spec: &mut LemmaSpec) {
        use super::parsing::{ExpressionKind, ListAddRows, ListCommand};

        fn remove_marked<T>(values: &mut Vec<T>, marks: Vec<bool>) {
            let mut marks = marks.into_iter();
            values.retain(|_| !marks.next().expect("BUG: one mark per value"));
        }

        match self {
            Self::Bindings(index, marks) => {
                let DataValue::Import { bindings, .. } = &mut spec.data[index].value else {
                    unreachable!("BUG: the copy has the same import");
                };
                remove_marked(bindings, marks);
            }
            Self::List(index) => {
                let DataValue::Definition {
                    list: Some(body), ..
                } = &mut spec.data[index].value
                else {
                    unreachable!("BUG: the copy has the same list");
                };
                body.rows.clear();
            }
            Self::Fields(index, position, id, marks) => {
                let e = expressions_mut(&mut spec.rules[index])
                    .nth(position)
                    .expect("BUG: the copy has the same expressions");
                let ExpressionKind::ListCommand {
                    command:
                        ListCommand::Add {
                            rows: ListAddRows::FieldPairs(pairs),
                        },
                    ..
                } = e.table.kind_mut(id)
                else {
                    unreachable!("BUG: the copy has the same commands");
                };
                remove_marked(pairs, marks);
            }
        }
    }
}

fn given_rows(catalog: &mut Resolution, version: &Spec) -> Vec<GivenRows> {
    use crate::compiler::parsing::{
        ExpressionKind, InstanceListRow, ListAddRows, ListCommand, UsesBindingRhs, WithRhs,
    };
    let source = &version.declaration;
    let owner = (version.book.clone(), source);
    let mut edits = Vec::new();
    for (index, data) in source.data.iter().enumerate() {
        match &data.value {
            DataValue::Import { bindings, .. } => {
                let given = bindings
                    .iter()
                    .map(|binding| {
                        matches!(binding.rhs, UsesBindingRhs::References { .. }) && {
                            let owners = named_versions(catalog, &owner, &data.reference.name);
                            names_instance_list(catalog, owners, &binding.path)
                        }
                    })
                    .collect::<Vec<_>>();
                if given.contains(&true) {
                    edits.push(GivenRows::Bindings(index, given));
                }
            }
            DataValue::Definition {
                list: Some(body), ..
            } => {
                let named = body.rows.iter().any(|row| match row {
                    InstanceListRow::Values { values, .. } => values.iter().any(|value| {
                        matches!(value, WithRhs::Reference { target }
                        if target.segments.is_empty()
                            && source.data.iter().any(|data| {
                                data.reference.name == target.name
                                    && matches!(data.value, DataValue::Import { .. })
                            }))
                    }),
                    InstanceListRow::Fields { .. } => false,
                });
                if named {
                    edits.push(GivenRows::List(index));
                }
            }
            _ => (),
        }
    }
    let rows = row_specs(catalog, &owner);
    for (index, rule) in source.rules.iter().enumerate() {
        for (position, e) in expressions(rule).enumerate() {
            for id in e.table.ids() {
                let ExpressionKind::ListCommand {
                    command:
                        ListCommand::Add {
                            rows: ListAddRows::FieldPairs(pairs),
                        },
                    ..
                } = e.table.kind(id)
                else {
                    continue;
                };
                let given = pairs
                    .iter()
                    .map(|(field, value)| {
                        matches!(e.table.kind(*value), ExpressionKind::Reference(_))
                            && names_instance_list(catalog, rows.clone(), field)
                    })
                    .collect::<Vec<_>>();
                if given.contains(&true) {
                    edits.push(GivenRows::Fields(index, position, id, given));
                }
            }
        }
    }
    edits
}

type Owner<'s> = (Option<String>, &'s LemmaSpec);

/// The versions of the spec that a local `uses` or a list type names.
fn named_versions<'a>(
    catalog: &mut Resolution<'a>,
    (book, spec): &Owner,
    name: &str,
) -> Vec<Owner<'a>> {
    let declared = spec.data.iter().find(|data| data.reference.name == name);
    let (book, name) = match declared.map(|data| &data.value) {
        Some(DataValue::Import { spec_ref, .. }) => (
            spec_ref
                .book
                .as_ref()
                .map(|r| r.name.as_str())
                .or(book.as_deref()),
            spec_ref.name.as_str(),
        ),
        Some(_) => return Vec::new(),
        None if name == spec.name => (book.as_deref(), name),
        None => return Vec::new(),
    };
    catalog
        .versions(book, name)
        .into_iter()
        .flat_map(|versions| versions.values())
        .map(|version| (version.book.clone(), &version.declaration))
        .collect()
}

/// Whether a path from any of the owners names a list of spec instances.
fn names_instance_list<'a>(
    catalog: &mut Resolution<'a>,
    mut owners: Vec<Owner<'a>>,
    path: &crate::compiler::parsing::Reference,
) -> bool {
    use crate::compiler::parsing::ParentType;
    for name in &path.segments {
        let mut next = Vec::new();
        for owner in &owners {
            next.extend(named_versions(catalog, owner, name));
        }
        owners = next;
    }
    owners.iter().any(|owner| {
        owner.1.data.iter().any(|field| {
            field.reference.name == path.name
                && matches!(&field.value, DataValue::Definition {
                    base: Some(ParentType::List { inner }), ..
                } if matches!(inner.as_ref(), ParentType::Custom { name }
                    if !named_versions(catalog, owner, name).is_empty()))
        })
    })
}

/// The versions of the specs whose rows the lists of a spec hold.
fn row_specs<'a>(catalog: &mut Resolution<'a>, owner: &Owner) -> Vec<Owner<'a>> {
    use crate::compiler::parsing::ExpressionKind;
    let data = owner.1.data.iter().filter_map(|data| match &data.value {
        DataValue::Definition {
            base: Some(base), ..
        } => instances::typed_list(base),
        _ => None,
    });
    let rules = owner.1.rules.iter().flat_map(expressions).flat_map(|e| {
        e.table.ids().filter_map(|id| match e.table.kind(id) {
            ExpressionKind::ListType { element } => instances::typed_list(element),
            _ => None,
        })
    });
    data.chain(rules)
        .collect::<BTreeSet<_>>()
        .into_iter()
        .flat_map(|name| named_versions(catalog, owner, name))
        .collect()
}

/// The same catalog, with a root that gives no rows. Planning the root for each period
/// does not compare the versions of its imports. This root reads all of them at once,
/// so its plan does. `None` if no version of the root has several periods.
fn compared_versions(
    specs: &Catalog,
    mut rows: BTreeMap<Option<u64>, Vec<GivenRows>>,
    request: Selection<'_>,
    scopes: &[Scope],
) -> Option<Catalog> {
    let versions = scopes[0]
        .alternatives
        .get(&0)
        .filter(|_| scopes[0].spec.name == "#family")?;
    if !versions
        .windows(2)
        .any(|pair| std::ptr::eq(scopes[pair[0].1].spec, scopes[pair[1].1].spec))
    {
        return None;
    }
    let family = (
        request.book.map(str::to_owned),
        request.name.to_ascii_lowercase(),
    );
    let mut resolution = Resolution::new(specs);
    let mut compared = specs.clone();
    for (start, version) in compared
        .get_mut(&family)
        .expect("BUG: a resolved root is in the catalog")
    {
        // Variant lists already require periods, so discovery skipped them.
        let edits = rows.remove(start).unwrap_or_else(|| {
            assert!(
                !version.variants.is_empty(),
                "BUG: ordinary versions were scanned"
            );
            given_rows(&mut resolution, version)
        });
        if !edits.is_empty() {
            let spec = &mut Arc::make_mut(version).declaration;
            for edit in edits {
                edit.remove(spec);
            }
        }
    }
    Some(compared)
}

/// Resolve one version of the root for each period in which its imports have one version.
fn periods<'a>(
    catalog: &mut Resolution<'a>,
    at: &Span,
    request: Selection<'_>,
    mut start: Option<u64>,
    resources: &crate::compiler::ResourceLimits,
    batches: &mut Vec<(Option<u64>, Vec<Scope<'a>>)>,
) -> Result<(), Error> {
    loop {
        let batch = resolve_catalog(
            catalog,
            at,
            Selection {
                instant: start.unwrap_or(0),
                ..request
            },
            resources,
            RootSelection::HistoryPeriod,
        )?;
        let end = batch[0].next;
        let next = batch.iter().filter_map(|scope| scope.next).min();
        batches.push((start, batch));
        if next == end {
            return Ok(());
        }
        start = next;
    }
}

/// Check the interfaces of imports across periods before emitting the selected family.
pub(super) fn family<'a>(
    catalog: &mut Resolution<'a>,
    at: &Span,
    request: Selection<'_>,
    resources: &crate::compiler::ResourceLimits,
    wrapper: &'a mut LemmaSpec,
) -> Result<Vec<Scope<'a>>, Error> {
    let mut rows = BTreeMap::new();
    let scopes = family_scopes(catalog, at, request, resources, wrapper, &mut rows)?;
    if let Some(compared) = compared_versions(catalog.specs, rows, request, &scopes) {
        let mut comparison = LemmaSpec::new("#family".into());
        let other = family_scopes(
            &mut Resolution::new(&compared),
            at,
            request,
            resources,
            &mut comparison,
            &mut BTreeMap::new(),
        )?;
        let graph = super::lower::lower(&other)?;
        super::lower::emit(graph, other, at.clone(), resources, None)?;
    }
    Ok(scopes)
}

/// The public root is an ordinary selected application. Resolve each consumer
/// in its own interval before joining the scopes so its reads are checked
/// against exactly the versions it can observe.
fn family_scopes<'a>(
    catalog: &mut Resolution<'a>,
    at: &Span,
    request: Selection<'_>,
    resources: &crate::compiler::ResourceLimits,
    wrapper: &'a mut LemmaSpec,
    rows: &mut BTreeMap<Option<u64>, Vec<GivenRows>>,
) -> Result<Vec<Scope<'a>>, Error> {
    use super::parsing::{source::SourceType, LemmaData, Reference, SpecRef};
    let name = request.name.to_ascii_lowercase();
    let book = request.book.map(str::to_owned);
    let versions = catalog.versions(request.book, &name);
    let mut needs_periods = |catalog: &mut Resolution, start, version: &Spec| {
        !version.variants.is_empty()
            || !rows
                .entry(start)
                .or_insert_with(|| given_rows(catalog, version))
                .is_empty()
    };
    let fills = versions.is_some_and(|versions| {
        versions
            .iter()
            .any(|(&start, version)| needs_periods(catalog, start, version))
    });
    let Some(versions) = versions.filter(|v| fills || v.len() > 1) else {
        return resolve_catalog(catalog, at, request, resources, RootSelection::Declaration);
    };
    let active = select(
        catalog,
        request.book,
        &name,
        request.instant,
        at,
        None,
        None,
    )?;
    let first = *versions.first_key_value().expect("BUG: nonempty family").0;
    let mut batches = Vec::new();
    for (&start, version) in versions {
        if needs_periods(catalog, start, version) {
            periods(catalog, at, request, start, resources, &mut batches)?;
            continue;
        }
        let instant = if active.effective == start {
            request.instant
        } else {
            start.unwrap_or(0)
        };
        let batch = resolve_catalog(
            catalog,
            at,
            Selection { instant, ..request },
            resources,
            RootSelection::Declaration,
        )?;
        batches.push((start, batch));
    }
    if batches.len() == 1 {
        let (_, batch) = batches.pop().expect("BUG: one period");
        return Ok(batch);
    }
    wrapper.data.push(LemmaData {
        reference: Reference::local("#root".into()),
        value: DataValue::import(SpecRef::same_book(name)),
        source_location: Source::new(
            active
                .spec
                .source_type
                .clone()
                .unwrap_or(SourceType::Volatile),
            super::parsing::Span {
                start: active.at.start,
                end: active.at.end,
                line: active.spec.start_line,
                col: 1,
            },
        ),
    });
    let mut scopes = vec![Scope::new(
        wrapper,
        book,
        first,
        &active.at,
        None,
        request.instant,
    )?];
    let mut alternatives = Vec::new();
    for (start, mut batch) in batches {
        let offset = scopes.len();
        if batch.len() > resources.max_dag_specs.saturating_sub(offset) {
            return Err(error(
                Code::PlanningLimit,
                at,
                "family exceeds configured size limits",
            ));
        }
        for scope in &mut batch {
            scope.shift(offset);
            scope.follows = false;
            scope.request_root = offset;
        }
        batch[0].parent = Some(0);
        alternatives.push((if start == first { None } else { start }, offset));
        scopes.extend(batch);
    }
    scopes[0].alternatives.insert(0, alternatives);
    scopes[0].select_metadata();
    Ok(scopes)
}

pub(super) fn public_root(scopes: &[Scope]) -> usize {
    if scopes[0].spec.name == "#family" {
        scopes[0].children[&0]
    } else {
        0
    }
}
