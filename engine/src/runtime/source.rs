//! Source locations are byte ranges. Each root stores one range per occurrence
//! in preorder, visiting operands in Core order, including repeated operands.
use super::{storage::Allocation, ExecutionPlan, LoadError, RequestError};
use crate::verified::eval::{
    context::Ctx,
    heap::{Req, Seg},
    request::Request,
    storage::{append, Stop, Storage},
    table::KeyTable,
};
use crate::verified::ir::program::{Node, Program};
use crate::verified::plan::{
    occurrences::{part, part_len, Direct},
    premises::TableBuffer,
    reports::{Reason, Report, Spot},
};
use std::collections::{BTreeMap, BTreeSet};

#[derive(Debug, Clone, PartialEq, Eq, serde::Serialize, serde::Deserialize)]
#[serde(deny_unknown_fields)]
pub struct Span {
    pub file: String,
    pub start: usize,
    pub end: usize,
}

impl Span {
    pub(super) fn try_copy(&self, host: &mut impl TableBuffer<u8>) -> Result<Self, Stop> {
        Ok(Self {
            file: copy_name(&self.file, host)?,
            start: self.start,
            end: self.end,
        })
    }

    fn valid(&self) -> bool {
        !self.file.is_empty() && self.start < self.end
    }
}

#[derive(serde::Serialize, serde::Deserialize)]
#[serde(deny_unknown_fields)]
pub struct Identity {
    pub repository: Option<String>,
    pub name: String,
    /// UTC microseconds from 0001-01-01. Undated declarations have no lower bound.
    pub effective_from: Option<u64>,
}

/// Interpretation of a scalar duration in the source language.
#[derive(Clone, Copy, PartialEq, Eq, serde::Serialize, serde::Deserialize)]
pub enum Temporal {
    Plain,
    Date,
    Time,
}

#[derive(serde::Serialize, serde::Deserialize)]
#[serde(deny_unknown_fields)]
pub struct Declaration {
    /// Public reads of this input use the member that checks or configures it.
    pub response: Option<usize>,
    pub temporal: Temporal,
    pub name: String,
    pub occurrences: Vec<Span>,
}

pub struct DefinitionSource {
    pub identity: Identity,
    pub span: Span,
    pub members: BTreeMap<usize, Declaration>,
    pub applications: BTreeMap<usize, String>,
    pub sizes: BTreeMap<(usize, usize), Declaration>,
}

pub struct Sources {
    /// Calendar applications map to the definition and member that requested the calculation.
    pub calendar_subjects: BTreeMap<String, (usize, String)>,
    /// Authored requirements, indexed from goal::FIRST_MESSAGE.
    pub messages: Vec<String>,
    /// The default selection instant of the root, in UTC microseconds from year one.
    pub selection: u64,
    /// Half-open interval supported by the private effective input.
    /// Without it only the compiled instant is valid.
    pub selection_window: Option<(u64, u64)>,
    /// Application choices driven by the request instant, by definition and label.
    pub inherited: BTreeSet<(usize, usize)>,
    pub program: Span,
    pub definitions: Vec<DefinitionSource>,
    pub measures: Vec<Span>,
}

pub struct Diagnostic {
    pub report: Report,
    pub span: Span,
}

#[derive(Debug, PartialEq, Eq, PartialOrd, Ord, Clone)]
pub enum Segment {
    Application(String),
    Member(String),
    Position(usize),
}

/// Labels sorted by the names in the admitted source map.
pub(super) struct Names {
    members: Vec<usize>,
    applications: Vec<usize>,
    repository_inputs: Vec<usize>,
}

// Compare without allocating normalized copies during checked input resolution.
fn compare_names(left: &str, right: &str) -> std::cmp::Ordering {
    let folded = |byte: u8| byte.to_ascii_lowercase();
    left.bytes().map(folded).cmp(right.bytes().map(folded))
}

fn compare_path<'a>(name: &str, mut parts: impl Iterator<Item = &'a str>) -> std::cmp::Ordering {
    use std::cmp::Ordering;
    for segment in name.split('.') {
        let Some(part) = parts.next() else {
            return Ordering::Greater;
        };
        let order = compare_names(segment, part);
        if !order.is_eq() {
            return order;
        }
    }
    if parts.next().is_some() {
        Ordering::Less
    } else {
        Ordering::Equal
    }
}

fn qualified(name: &str) -> Option<(&str, &str)> {
    if name.starts_with('#') {
        return None;
    }
    name.rsplit_once('.')
}

/// Add the segments of the name of a shared input.
fn shared_path(
    name: &str,
    path: &mut Vec<Segment>,
    host: &mut impl PathBuffers,
) -> Result<(), Stop> {
    let (prefix, field) = qualified(name).expect("BUG: a shared input has a qualified name");
    for part in prefix.split('.') {
        let name = copy_name(part, host)?;
        host.put(path, Segment::Application(name))?;
    }
    let name = copy_name(field, host)?;
    host.put(path, Segment::Member(name))
}

impl Declaration {
    /// The segments that a caller path has for this member beyond the first.
    pub(super) fn extra_segments(&self) -> usize {
        qualified(&self.name).map_or(0, |(prefix, _)| prefix.split('.').count())
    }
}

pub(super) fn copy_name(name: &str, host: &mut impl TableBuffer<u8>) -> Result<String, Stop> {
    let bytes = crate::verified::plan::types::copy_slice(name.as_bytes(), host)?;
    Ok(String::from_utf8(bytes).expect("BUG: copied a valid UTF-8 name"))
}

pub(super) trait PathBuffers: TableBuffer<u8> {
    fn put<T>(&mut self, values: &mut Vec<T>, value: T) -> Result<(), Stop>;
}

impl PathBuffers for Direct {
    fn put<T>(&mut self, values: &mut Vec<T>, value: T) -> Result<(), Stop> {
        values.push(value);
        Ok(())
    }
}

impl<M: Storage> PathBuffers for M {
    fn put<T>(&mut self, values: &mut Vec<T>, value: T) -> Result<(), Stop> {
        append(self, values, value)?;
        Ok(())
    }
}

/// The caller path of a path, the key to which it leads and the definition there. The key is
/// empty for the start of the path and for a qualified member of the root.
type CallerKey = (Vec<Segment>, Vec<Seg>, usize);

enum PathError {
    Invalid,
    Storage(Stop),
}

impl From<Stop> for PathError {
    fn from(reason: Stop) -> Self {
        Self::Storage(reason)
    }
}

fn resolved<T>(result: Result<T, PathError>) -> Result<Option<T>, Stop> {
    match result {
        Ok(value) => Ok(Some(value)),
        Err(PathError::Invalid) => Ok(None),
        Err(PathError::Storage(reason)) => Err(reason),
    }
}

/// A step of a caller path.
enum Step<'a> {
    /// The selected version of the root, or the shared input that the path starts with.
    Fixed(Seg),
    Named(&'a Segment),
}

/// One cursor per active application choice. The last choice varies fastest.
/// A new parent always starts its children at their first alternatives.
pub(crate) struct KeyResolution<'a> {
    plan: &'a ExecutionPlan,
    path: &'a [Segment],
    instant: u64,
    choices: Vec<(usize, usize)>,
    finished: bool,
    /// The definition of the row from which the path starts, or none for the root.
    start: Option<usize>,
    /// The definition that the last key leads to. A label at the end is a member of it.
    pub(crate) site: usize,
}

impl KeyResolution<'_> {
    fn advance(&mut self) {
        while let Some((index, len)) = self.choices.last_mut() {
            *index += 1;
            if *index < *len {
                return;
            }
            self.choices.pop();
        }
        self.finished = true;
    }

    pub(super) fn next_on(
        &mut self,
        host: &mut impl PathBuffers,
    ) -> Result<Option<Vec<Seg>>, Stop> {
        let plan = self.plan;
        while !self.finished {
            let shared = plan
                .definition_at(self.instant)
                .filter(|_| self.start.is_none())
                .and_then(|d| plan.names[d].shared(&plan.sources.definitions[d], self.path));
            if let Some((label, _)) = shared.filter(|&(_, len)| len == self.path.len()) {
                let mut key = Vec::new();
                if let Some(app) = plan.root_application(self.instant) {
                    host.put(&mut key, Seg::Application(app))?;
                }
                host.put(&mut key, Seg::Label(label))?;
                self.finished = true;
                self.site = plan
                    .definition_at(self.instant)
                    .expect("BUG: a shared input belongs to the selected definition");
                return Ok(Some(key));
            }
            let mut index = 0;
            let root = plan
                .root_application(self.instant)
                .filter(|_| self.start.is_none());
            let (shared, rest) = shared.map_or((None, self.path), |(label, len)| {
                (Some(Step::Fixed(Seg::Label(label))), &self.path[len..])
            });
            let parts = root
                .map(|app| Step::Fixed(Seg::Application(app)))
                .into_iter()
                .chain(shared)
                .chain(rest.iter().map(Step::Named));
            let result = resolved(
                plan.translate(self.start, parts, false, host, |d, s, host| {
                    let names = &plan.names[d];
                    let s = match s {
                        Step::Fixed(s) => return Ok(s),
                        Step::Named(s) => s,
                    };
                    Ok(match s {
                        Segment::Member(name) => {
                            Seg::Label(plan.public_member(d, name).ok_or(PathError::Invalid)?)
                        }
                        Segment::Position(i) => Seg::Position(*i),
                        Segment::Application(name) => {
                            if let Some((label, apps)) = names
                                .member(&plan.sources.definitions[d], name)
                                .and_then(|l| {
                                    plan.rows.alternatives.get(&(d, l)).map(|apps| (l, apps))
                                })
                            {
                                if let Some(app) =
                                    plan.inherited_application((d, label), self.instant)
                                {
                                    Seg::Application(app)
                                } else {
                                    if apps.is_empty() {
                                        return Err(PathError::Invalid);
                                    }
                                    if index == self.choices.len() {
                                        host.put(&mut self.choices, (0, apps.len()))?;
                                    }
                                    let app = apps[self.choices[index].0];
                                    index += 1;
                                    Seg::Application(app)
                                }
                            } else {
                                let l = names
                                    .application(&plan.sources.definitions[d], name)
                                    .ok_or(PathError::Invalid)?;
                                if plan.rows.mapped.contains_key(&(d, l))
                                    || plan.rows.reverse.contains_key(&(d, l))
                                    || plan.rows.alias.contains_key(&(d, l))
                                {
                                    return Err(PathError::Invalid);
                                }
                                Seg::Application(l)
                            }
                        }
                    })
                }),
            )?;
            self.advance();
            if let Some((key, site)) = result {
                self.site = site;
                return Ok(Some(key));
            }
        }
        Ok(None)
    }
}

impl Iterator for KeyResolution<'_> {
    type Item = Vec<Seg>;
    fn next(&mut self) -> Option<Self::Item> {
        self.next_on(&mut Direct)
            .unwrap_or_else(|_| unreachable!("BUG: a direct path buffer cannot refuse a write"))
    }
}

/// The labels in the order of their names, which must differ.
fn labels_by_name(
    host: &mut impl Storage,
    mut named: Vec<(&str, usize)>,
    order: impl Fn(&str, &str) -> std::cmp::Ordering,
) -> Result<Vec<usize>, LoadError> {
    named.sort_unstable_by(|a, b| order(a.0, b.0));
    if named
        .windows(2)
        .any(|w| w[0].0.eq_ignore_ascii_case(w[1].0))
    {
        return Err(LoadError::Representation("invalid source map"));
    }
    let mut labels = host.fresh(named.len())?;
    labels.extend(named.iter().map(|&(_, label)| label));
    Ok(labels)
}

impl Names {
    fn index(host: &mut impl Storage, src: &DefinitionSource) -> Result<Self, LoadError> {
        let shared = src
            .members
            .values()
            .filter(|m| qualified(&m.name).is_some())
            .count();
        let mut members = host.fresh(src.members.len() - shared)?;
        let mut repository_inputs = host.fresh(shared)?;
        for (&id, member) in &src.members {
            if qualified(&member.name).is_some() {
                repository_inputs.push((member.name.as_str(), id));
            } else {
                members.push((member.name.as_str(), id));
            }
        }
        let mut applications = host.fresh(src.applications.len())?;
        applications.extend(
            src.applications
                .iter()
                .map(|(&id, name)| (name.as_str(), id)),
        );
        Ok(Self {
            members: labels_by_name(host, members, compare_names)?,
            applications: labels_by_name(host, applications, compare_names)?,
            repository_inputs: labels_by_name(host, repository_inputs, |a, b| {
                compare_path(a, b.split('.'))
            })?,
        })
    }

    fn member(&self, src: &DefinitionSource, name: &str) -> Option<usize> {
        let i = self
            .members
            .binary_search_by(|id| compare_names(&src.members[id].name, name))
            .ok()?;
        Some(self.members[i])
    }

    fn application(&self, src: &DefinitionSource, name: &str) -> Option<usize> {
        let i = self
            .applications
            .binary_search_by(|id| compare_names(&src.applications[id], name))
            .ok()?;
        Some(self.applications[i])
    }

    /// The shared input that a path starts with, and the number of segments of its name.
    fn shared(&self, src: &DefinitionSource, path: &[Segment]) -> Option<(usize, usize)> {
        if self.repository_inputs.is_empty() {
            return None;
        }
        let end = path
            .iter()
            .position(|s| !matches!(s, Segment::Application(_)))?;
        let (Segment::Member(field), prefix) = (&path[end], &path[..end]) else {
            return None;
        };
        if !matches!(path.get(end + 1), None | Some(Segment::Position(_))) {
            return None;
        }
        let parts = prefix
            .iter()
            .map(|s| match s {
                Segment::Application(name) => name.as_str(),
                _ => unreachable!("BUG: checked application path"),
            })
            .chain([field.as_str()]);
        let i = self
            .repository_inputs
            .binary_search_by(|id| compare_path(&src.members[id].name, parts.clone()))
            .ok()?;
        Some((self.repository_inputs[i], end + 1))
    }
}

impl DefinitionSource {
    pub fn label(&self, name: &str) -> Option<usize> {
        self.members
            .iter()
            .find_map(|(&l, m)| m.name.eq_ignore_ascii_case(name).then_some(l))
    }
}

pub(super) struct Basis {
    key: (usize, usize),
    owner: usize,
    declaration: Declaration,
}

/// Walk in the order of the declaration spans, retaining repeated operands.
fn source_order<E: From<Stop>, M: Storage>(
    host: &mut M,
    stack: &mut Vec<usize>,
    program: &Program,
    root: usize,
    mut visit: impl FnMut(usize, usize, &mut M) -> Result<(), E>,
) -> Result<(), E> {
    append(host, stack, root)?;
    let mut offset = 0;
    while let Some(expr) = stack.pop() {
        visit(offset, expr, host)?;
        offset += 1;
        let node = &program.exprs.nodes[expr];
        for i in (0..part_len(node)).rev() {
            append(host, stack, part(node, i))?;
        }
    }
    Ok(())
}

fn distinct_names<'a>(
    host: &mut impl Storage,
    names: impl ExactSizeIterator<Item = &'a String>,
) -> Result<bool, Stop> {
    let mut sorted = host.fresh(names.len())?;
    sorted.extend(names);
    sorted.sort_unstable();
    Ok(sorted.windows(2).all(|pair| pair[0] != pair[1]))
}

impl Sources {
    pub(crate) fn calendar_caller(&self, path: &[Segment]) -> Option<(usize, &Identity, &str)> {
        if self.calendar_subjects.is_empty() {
            return None;
        }
        path.iter().enumerate().find_map(|(i, part)| {
            let Segment::Application(name) = part else {
                return None;
            };
            let (d, subject) = self.calendar_subjects.get(name)?;
            Some((i, &self.definitions[*d].identity, subject.as_str()))
        })
    }

    pub(super) fn take_bases(&mut self, host: &mut impl Storage) -> Result<Vec<Basis>, Stop> {
        let mut bases = Vec::new();
        for (d, src) in self.definitions.iter_mut().enumerate() {
            for (key, mut decl) in src.sizes.extract_if(.., |_, decl| {
                decl.name.starts_with(crate::runtime::BASIS_PREFIX)
            }) {
                decl.name.drain(..crate::runtime::BASIS_PREFIX.len());
                append(
                    host,
                    &mut bases,
                    Basis {
                        key,
                        owner: d,
                        declaration: decl,
                    },
                )?;
            }
        }
        bases.sort_unstable_by_key(|b| (b.key, b.owner));
        Ok(bases)
    }

    pub(super) fn check(
        &self,
        host: &mut impl Storage,
        p: &Program,
        sizes: &[u64],
    ) -> Result<Vec<Names>, LoadError> {
        let invalid = LoadError::Representation("invalid source map");
        if self.selection >= crate::runtime::END_OF_DATES
            || self.selection_window.is_some_and(|(start, end)| {
                !(start..end).contains(&self.selection) || end > crate::runtime::END_OF_DATES
            })
            || !self.program.valid()
            || self.definitions.len() != p.definitions.len()
            || p.root >= self.definitions.len()
            || self.measures.len() != p.measures.len()
            || !self.measures.iter().all(Span::valid)
        {
            return Err(invalid);
        }
        let mut referenced = host.fresh(self.messages.len())?;
        referenced.resize(self.messages.len(), false);
        for node in &p.exprs.nodes {
            if let Node::Violate(label, _, _) = node {
                if let Some(i) = label.checked_sub(crate::runtime::goal::FIRST_MESSAGE) {
                    if i >= self.messages.len() {
                        return Err(invalid);
                    }
                    referenced[i] = true;
                }
            }
        }
        if referenced.contains(&false) || !distinct_names(host, self.messages.iter())? {
            return Err(invalid);
        }
        if self.definitions[p.root]
            .identity
            .effective_from
            .is_some_and(|start| start > self.selection_window.map_or(self.selection, |w| w.0))
        {
            return Err(invalid);
        }
        let mut names = host.fresh(self.definitions.len())?;
        let mut units = None;
        let mut stack = Vec::new();
        for (d, (def, src)) in p.definitions.iter().zip(&self.definitions).enumerate() {
            if !src.span.valid()
                || src.identity.name.is_empty()
                || src
                    .identity
                    .repository
                    .as_ref()
                    .is_some_and(String::is_empty)
                || src
                    .identity
                    .effective_from
                    .is_some_and(|t| t >= crate::runtime::END_OF_DATES)
                || src.members.len() != def.members.len()
                || src.sizes.len() != def.tables.iter().map(|t| t.rows.len()).sum::<usize>()
            {
                return Err(invalid);
            }
            for member in &def.members {
                use crate::verified::ir::syntax::{Elem, Meas, Ty};
                if !src.members.contains_key(&member.about) {
                    return Err(invalid);
                }
                let Some(decl) = src.members.get(&member.label) else {
                    return Err(invalid);
                };
                if let Some(target) = decl.response {
                    let Some(response) = src.members.get(&target) else {
                        return Err(invalid);
                    };
                    if target == member.label
                        || response.response.is_some()
                        || response.temporal != decl.temporal
                        || !def
                            .members
                            .iter()
                            .any(|m| m.label == target && m.about == member.label)
                    {
                        return Err(invalid);
                    }
                }
                if decl.temporal != Temporal::Plain
                    && !matches!(&member.ty, Ty::Elem(Elem::Measure(Meas::Dimension(dim))) if dim.as_slice()==[(0,1)])
                {
                    return Err(invalid);
                }
            }
            if src
                .sizes
                .values()
                .any(|decl| decl.temporal != Temporal::Plain || decl.response.is_some())
            {
                return Err(invalid);
            }
            for table in &def.tables {
                for row in &table.rows {
                    let key = (table.measure, row.name);
                    let entries = match &mut units {
                        Some(entries) => entries,
                        None => units.insert(KeyTable::try_new(host)?),
                    };
                    if let Some(name) = src
                        .sizes
                        .get(&key)
                        .and_then(|decl| decl.name.strip_prefix(crate::runtime::BASIS_PREFIX))
                    {
                        use crate::verified::math::rationals::{one, same};
                        if name.is_empty()
                            || !matches!(
                                p.measures.get(table.measure),
                                Some(crate::verified::ir::program::MeasureDecl::Own)
                            )
                            || !matches!(p.exprs.nodes.get(row.size),Some(Node::Number(n)) if same(n,&one()))
                        {
                            return Err(LoadError::Representation("invalid private unit basis"));
                        }
                        // Only the instances of one spec version share a basis.
                        let private = (key.0, key.1, 1);
                        if let Some(first) = entries.get(private) {
                            let (first, own) = (&self.definitions[first].identity, &src.identity);
                            if first.repository != own.repository
                                || first.name != own.name
                                || first.effective_from != own.effective_from
                            {
                                return Err(LoadError::Representation(
                                    "a private unit basis links two declarations",
                                ));
                            }
                        } else if !entries.try_insert(private, d, host)? {
                            return Err(LoadError::Representation("invalid private unit basis"));
                        }
                    } else {
                        entries.try_insert((key.0, key.1, 0), 0, host)?;
                    }
                }
            }
            let mut applications = host.fresh(src.applications.len())?;
            applications.extend(src.applications.keys().map(|&id| (id, false)));
            let members = def
                .members
                .iter()
                .map(|m| (m.expr, src.members.get(&m.label)));
            let units = def.tables.iter().flat_map(|t| {
                t.rows
                    .iter()
                    .map(move |r| (r.size, src.sizes.get(&(t.measure, r.name))))
            });
            for (expr, decl) in members.chain(units) {
                let Some(decl) = decl else {
                    return Err(invalid);
                };
                if decl.name.is_empty()
                    || decl.occurrences.len() as u64 != sizes[expr]
                    || !decl.occurrences.iter().all(Span::valid)
                {
                    return Err(invalid);
                }
                source_order(host, &mut stack, p, expr, |_, i, _| {
                    if let Node::Apply(_, label, _) = &p.exprs.nodes[i] {
                        let j = applications
                            .binary_search_by_key(label, |&(id, _)| id)
                            .map_err(|_| LoadError::Representation("invalid source map"))?;
                        applications[j].1 = true;
                    }
                    Ok::<(), LoadError>(())
                })?;
            }
            if applications.iter().any(|&(_, found)| !found)
                || src.applications.values().any(String::is_empty)
            {
                return Err(invalid);
            }
            names.push(Names::index(host, src)?);
        }
        if units.is_some_and(|table| {
            table.entries.iter().any(|entry| {
                let (m, u, private) = entry.key;
                private == 1 && table.get((m, u, 0)).is_some()
            })
        }) {
            return Err(LoadError::Representation(
                "private unit basis conflicts with an authored unit",
            ));
        }
        for (application, (d, subject)) in &self.calendar_subjects {
            let Some(src) = self.definitions.get(*d) else {
                return Err(invalid);
            };
            let Some(id) = names[*d].application(src, application) else {
                return Err(invalid);
            };
            if src.applications[&id] != *application
                || !(names[*d].member(src, subject).is_some()
                    || src.sizes.values().any(|decl| decl.name == *subject))
            {
                return Err(invalid);
            }
        }
        Ok(names)
    }

    pub(super) fn diagnose(
        &self,
        host: &mut impl Storage,
        p: &Program,
        sizes: &[u64],
        report: Report,
    ) -> Result<Diagnostic, Stop> {
        use Reason::*;
        let (spot, path): (_, &[usize]) = match &report.reason {
            AnnotationShape(v) | UnresolvedName(v) | UnknownDefinition(v)
            | DuplicateArgument(v) | ArgumentNotGiven(v) | ApplicationOpen(v) | Rank(v)
            | NoType(v) | SizeNoType(v) => (report.spot, v),
            _ => (report.spot, &[]),
        };
        let locate = |mut expr: usize| {
            let mut offset = 0;
            for &i in path {
                let node = &p.exprs.nodes[expr];
                if i >= part_len(node) {
                    break;
                }
                offset += 1 + (0..i).map(|k| sizes[part(node, k)]).sum::<u64>();
                expr = part(node, i);
            }
            usize::try_from(offset)
                .expect("BUG: an admitted declaration has fewer occurrences than 2^32")
        };
        let span = match spot {
            Spot::Program => &self.program,
            Spot::Measure(m) => &self.measures[m],
            Spot::Definition(d) => &self.definitions[d].span,
            Spot::Member(d, l) => {
                let m = p.definitions[d]
                    .members
                    .iter()
                    .find(|m| m.label == l)
                    .expect("BUG: reported member exists");
                &self.definitions[d].members[&l].occurrences[locate(m.expr)]
            }
            Spot::Size(d, m, u) => {
                let row = p.definitions[d]
                    .tables
                    .iter()
                    .filter(|t| t.measure == m)
                    .flat_map(|t| &t.rows)
                    .find(|r| r.name == u)
                    .expect("BUG: reported unit exists");
                &self.definitions[d].sizes[&(m, u)].occurrences[locate(row.size)]
            }
        };
        Ok(Diagnostic {
            report,
            span: span.try_copy(host)?,
        })
    }
}

impl ExecutionPlan {
    pub(super) fn basis(&self, key: (usize, usize)) -> Option<&Declaration> {
        let index = self.bases.binary_search_by_key(&key, |b| b.key).ok()?;
        Some(&self.bases[index].declaration)
    }

    pub fn sources(&self) -> &Sources {
        &self.sources
    }

    /// Translate a caller key or instance path. Intake checks supply permissions.
    pub fn key(&self, path: &[Segment]) -> Option<Vec<Seg>> {
        self.key_at(self.sources.selection, path)
    }

    /// Resolve a caller path against the same selection used by evaluate_at.
    pub fn key_at(&self, instant: u64, path: &[Segment]) -> Option<Vec<Seg>> {
        self.key_on(instant, path, &mut Direct)
            .unwrap_or_else(|_| unreachable!("BUG: a direct path buffer cannot refuse a write"))
    }

    pub(super) fn key_on(
        &self,
        instant: u64,
        path: &[Segment],
        host: &mut impl PathBuffers,
    ) -> Result<Option<Vec<Seg>>, Stop> {
        if !self.covers(instant) {
            return Ok(None);
        }
        if let (None, [Segment::Member(name)]) = (self.rows.family, path) {
            let Some(label) = self.public_member(self.prepared.program.root, name) else {
                return Ok(None);
            };
            let mut key = Vec::new();
            host.put(&mut key, Seg::Label(label))?;
            return Ok(Some(key));
        }
        self.resolve_keys(path, instant).next_on(host)
    }

    /// Resolve a public root member for traces and dependency queries.
    pub fn label(&self, name: &str) -> Option<usize> {
        self.label_at(self.sources.selection, name)
    }

    pub fn label_at(&self, instant: u64, name: &str) -> Option<usize> {
        self.public_member(self.definition_at(instant)?, name)
    }

    /// The public root definition selected at a covered instant.
    pub fn definition_at(&self, instant: u64) -> Option<usize> {
        if !self.covers(instant) {
            return None;
        }
        let d = self.prepared.program.root;
        let Some(app) = self.root_application(instant) else {
            return Some(d);
        };
        Ctx::new(&self.prepared, &Request::new()).applied_definition(d, app)
    }

    fn root_application(&self, instant: u64) -> Option<usize> {
        let d = self.prepared.program.root;
        let label = self.rows.family?;
        Some(
            self.inherited_application((d, label), instant)
                .expect("BUG: family root inherits the effective instant"),
        )
    }

    fn inherited_application(&self, key: (usize, usize), instant: u64) -> Option<usize> {
        let starts = self.rows.inherited.get(&key)?;
        Some(self.rows.alternatives[&key][starts.partition_point(|&start| start <= instant)])
    }

    #[cfg(feature = "compiler")]
    pub(crate) fn inherited_definition(&self, key: (usize, usize), instant: u64) -> Option<usize> {
        let app = self.inherited_application(key, instant)?;
        Some(
            Ctx::new(&self.prepared, &Request::new())
                .applied_definition(key.0, app)
                .expect("BUG: admitted import has a target"),
        )
    }

    pub(crate) fn public_member(&self, d: usize, name: &str) -> Option<usize> {
        let l = self.names[d].member(&self.sources.definitions[d], name)?;
        (!self.rows.private_inputs.contains_key(&(d, l))).then_some(l)
    }

    /// Resolve each selected application separately. Members can have different
    /// labels in different versions, even for an identical caller path.
    pub fn keys(&self, path: &[Segment]) -> Vec<Vec<Seg>> {
        self.resolve_keys(path, self.sources.selection).collect()
    }

    pub(crate) fn resolve_keys<'a>(
        &'a self,
        path: &'a [Segment],
        instant: u64,
    ) -> KeyResolution<'a> {
        self.resolve_below(None, path, instant)
    }

    /// The keys of a path below a row of this definition, or from the root.
    pub(crate) fn resolve_below<'a>(
        &'a self,
        start: Option<usize>,
        path: &'a [Segment],
        instant: u64,
    ) -> KeyResolution<'a> {
        KeyResolution {
            plan: self,
            path,
            instant,
            choices: Vec::new(),
            finished: false,
            start,
            site: start.unwrap_or(self.prepared.program.root),
        }
    }

    pub fn caller_path(&self, path: &[Seg]) -> Option<Vec<Segment>> {
        self.caller_path_below(None, path)
    }

    /// The caller path of a key below a row of this definition, or from the root.
    pub(crate) fn caller_path_below(
        &self,
        start: Option<usize>,
        path: &[Seg],
    ) -> Option<Vec<Segment>> {
        resolved(self.resolve_path(start, path, true, &mut Direct))
            .map(|path| path.map(|(caller, ..)| caller))
            .unwrap_or_else(|_| unreachable!("BUG: a direct path buffer cannot refuse a write"))
    }

    pub(super) fn input_path(
        &self,
        start: Option<usize>,
        path: &[Seg],
        host: &mut impl Storage,
    ) -> Result<Option<CallerKey>, Stop> {
        resolved(self.resolve_path(start, path, false, host))
    }

    fn resolve_path(
        &self,
        start: Option<usize>,
        path: &[Seg],
        public: bool,
        host: &mut impl PathBuffers,
    ) -> Result<CallerKey, PathError> {
        let mut result = Vec::new();
        if path.is_empty() {
            return Ok((
                result,
                Vec::new(),
                start.unwrap_or(self.prepared.program.root),
            ));
        }
        if let Some((Seg::Label(label), prefix)) = path
            .split_last()
            .filter(|_| start.is_none())
            .filter(|(_, p)| p.is_empty() || self.rows.family.is_some() && p.len() == 1)
        {
            let d = if prefix.is_empty() {
                self.prepared.program.root
            } else {
                self.site_at(prefix).ok_or(PathError::Invalid)?
            };
            let root = &self.sources.definitions[d];
            let name = &root.members.get(label).ok_or(PathError::Invalid)?.name;
            if qualified(name).is_some() {
                shared_path(name, &mut result, host)?;
                return Ok((result, Vec::new(), d));
            }
        }
        let (key, site) = self.translate(start, path.iter(), public, host, |d, s, host| {
            let src = &self.sources.definitions[d];
            if let Seg::Application(id) = s {
                // Storage uses a separate application for each permitted import.
                // The selected application is the caller's row, at the same path.
                if public && src.identity.name.starts_with(super::VARIANT_PREFIX) {
                    return Ok(*s);
                }
                if let Some((l, _)) = self.rows.mapped.get(&(d, *id)) {
                    if !public {
                        return Err(PathError::Invalid);
                    }
                    let name =
                        copy_name(&src.members.get(l).ok_or(PathError::Invalid)?.name, host)?;
                    host.put(&mut result, Segment::Member(name))?;
                    return Ok(*s);
                }
                if let Some(l) = self.rows.alias.get(&(d, *id)) {
                    if d == self.prepared.program.root && self.rows.family == Some(*l) {
                        return Ok(*s);
                    }
                    let name =
                        copy_name(&src.members.get(l).ok_or(PathError::Invalid)?.name, host)?;
                    host.put(&mut result, Segment::Application(name))?;
                    return Ok(*s);
                }
                let start = result.len();
                for row in self.rows.ancestry(d, *id) {
                    let owner = &self.sources.definitions[row.owner];
                    host.put(&mut result, Segment::Position(row.position))?;
                    let name = copy_name(
                        &owner.members.get(&row.list).ok_or(PathError::Invalid)?.name,
                        host,
                    )?;
                    host.put(&mut result, Segment::Member(name))?;
                }
                if result.len() > start {
                    result[start..].reverse();
                    return Ok(*s);
                }
            }
            let part = match s {
                Seg::Application(l) => Segment::Application(copy_name(
                    src.applications.get(l).ok_or(PathError::Invalid)?,
                    host,
                )?),
                Seg::Label(l) => {
                    if let Some(&(list, pos)) = self.rows.cell_positions.get(&(d, *l)) {
                        let name = copy_name(
                            &src.members.get(&list).ok_or(PathError::Invalid)?.name,
                            host,
                        )?;
                        host.put(&mut result, Segment::Member(name))?;
                        host.put(&mut result, Segment::Position(pos))?;
                        return Ok(*s);
                    }
                    let label = match self.rows.private_inputs.get(&(d, *l)) {
                        Some(Some(source)) if public => source,
                        _ => l,
                    };
                    let name = &src.members.get(label).ok_or(PathError::Invalid)?.name;
                    if qualified(name).is_some() {
                        shared_path(name, &mut result, host)?;
                        return Ok(*s);
                    }
                    Segment::Member(copy_name(name, host)?)
                }
                Seg::Position(i) => Segment::Position(*i),
            };
            host.put(&mut result, part)?;
            Ok(*s)
        })?;
        Ok((result, key, site))
    }

    fn translate<T, M: PathBuffers>(
        &self,
        start: Option<usize>,
        path: impl Iterator<Item = T>,
        public: bool,
        host: &mut M,
        mut segment: impl FnMut(usize, T, &mut M) -> Result<Seg, PathError>,
    ) -> Result<(Vec<Seg>, usize), PathError> {
        let request = Request::new();
        let ctx = Ctx::new(&self.prepared, &request);
        let mut d = start.unwrap_or(ctx.program.root);
        let mut out = Vec::new();
        let mut mapped = false;
        let mut caller = d;
        for part in path {
            let mut s = segment(d, part, host)?;
            if (mapped || matches!(out.last(), Some(Seg::Label(_))))
                != matches!(s, Seg::Position(_))
            {
                return Err(PathError::Invalid);
            }
            if let (Some(Seg::Label(list)), Seg::Position(pos)) = (out.last(), s) {
                let nested = match out.as_slice() {
                    [.., Seg::Application(parent), _] => {
                        self.rows.nested((caller, *parent, *list), pos)
                    }
                    _ => None,
                };
                if let Some(&cell) = self.rows.cells.get(&(d, *list, pos)) {
                    out.pop();
                    s = Seg::Label(cell);
                } else if let Some(&app) = nested {
                    out.truncate(out.len() - 2);
                    d = caller;
                    s = Seg::Application(app);
                } else if let Some(&app) = self.rows.fixed.get(&(d, *list, pos)) {
                    out.pop();
                    s = Seg::Application(app);
                }
            }
            match s {
                Seg::Application(n) => {
                    caller = d;
                    if let Some(&(_, target)) = self.rows.mapped.get(&(d, n)) {
                        if !public {
                            return Err(PathError::Invalid);
                        }
                        mapped = true;
                        d = target;
                    } else {
                        d = ctx.applied_definition(d, n).ok_or(PathError::Invalid)?;
                    }
                }
                // A map body appends its binder position after selecting
                // the application. This position does not enter a new site.
                Seg::Position(i) if mapped => {
                    if i == 0 {
                        return Err(PathError::Invalid);
                    }
                    mapped = false;
                }
                Seg::Position(i) => {
                    if i == 0 {
                        return Err(PathError::Invalid);
                    }
                    let Some(Seg::Label(list)) = out.last() else {
                        unreachable!("BUG: a row follows a list")
                    };
                    d = *self
                        .rows
                        .children
                        .get(&(d, *list))
                        .ok_or(PathError::Invalid)?;
                }
                Seg::Label(_) => {}
            }
            host.put(&mut out, s)?;
        }
        (!mapped).then_some((out, d)).ok_or(PathError::Invalid)
    }
}

/// A stated or built-in requirement, its caller path and the enclosing
/// list operations, in the order reported by Core. IDs belong to this answer.
pub struct ViolationSource<'a> {
    pub path: Vec<Segment>,
    pub enclosing: &'a [crate::verified::eval::heap::Enclosing],
    pub message: Option<&'a str>,
    pub requirement: &'a crate::verified::eval::heap::Req,
}

impl<P: std::ops::Deref<Target = ExecutionPlan>> crate::runtime::Response<P> {
    pub fn sources(&self) -> &Sources {
        self.plan.sources()
    }

    /// An admitted root value has no sources. An unknown label returns None.
    pub fn violations(
        &self,
        label: usize,
    ) -> Result<Option<Vec<ViolationSource<'_>>>, RequestError> {
        self.violations_on(label, &mut Allocation::Growing)
    }

    pub(super) fn violations_on(
        &self,
        label: usize,
        host: &mut impl Storage,
    ) -> Result<Option<Vec<ViolationSource<'_>>>, RequestError> {
        let Some(outcome) = self.outcome(label) else {
            return Ok(None);
        };
        Ok(Some(self.outcome_sources_on(outcome, host)?))
    }

    pub fn violations_at(
        &mut self,
        path: &[Segment],
    ) -> Result<Option<Vec<ViolationSource<'_>>>, RequestError> {
        let mut host = Allocation::Growing;
        let Some((_, outcome)) = self.resolve_on(path, &mut host)? else {
            return Ok(None);
        };
        Ok(Some(self.outcome_sources_on(outcome, &mut host)?))
    }

    /// Resolve the ordered sources of an outcome from this answer's own heap.
    #[cfg(feature = "compiler")]
    pub(crate) fn outcome_sources(
        &self,
        outcome: crate::runtime::Outcome,
    ) -> Vec<ViolationSource<'_>> {
        self.outcome_sources_on(outcome, &mut Direct)
            .unwrap_or_else(|_| unreachable!("BUG: direct source storage cannot refuse a write"))
    }

    pub(super) fn outcome_sources_on(
        &self,
        outcome: crate::runtime::Outcome,
        host: &mut (impl PathBuffers + crate::verified::plan::typing::Slot<Seg>),
    ) -> Result<Vec<ViolationSource<'_>>, Stop> {
        use crate::verified::eval::{cells::try_path_segments, heap::Cell, outcome::Outcome};
        let Outcome::Violation(id) = outcome else {
            return Ok(Vec::new());
        };
        let mut result = Vec::new();
        for &source in self.heap.sources_of(id) {
            let Cell::Source(subject, ref requirement) = self.heap.cells[source] else {
                unreachable!("BUG: a violation contains only sources")
            };
            let Cell::Subject(path, member, enclosing) = self.heap.cells[subject] else {
                unreachable!("BUG: a source has a subject")
            };
            let mut segments = try_path_segments(&self.heap, path, host)?;
            if let Some(l) = member {
                host.put(&mut segments, Seg::Label(l))?;
            }
            let (mut path, ..) = resolved(self.plan.resolve_path(None, &segments, true, host))?
                .expect("BUG: admitted source path has a caller mapping");
            if let Some((prefix, _, subject)) = self.sources().calendar_caller(&path) {
                path.truncate(prefix);
                let name = copy_name(subject, host)?;
                host.put(&mut path, Segment::Member(name))?;
            }
            host.put(
                &mut result,
                ViolationSource {
                    path,
                    enclosing: self.heap.enclosings_of(enclosing),
                    message: match requirement {
                        Req::Stated(goal, _) => goal
                            .checked_sub(crate::runtime::goal::FIRST_MESSAGE)
                            .and_then(|i| self.plan.sources.messages.get(i))
                            .map(String::as_str)
                            .or_else(|| {
                                let range = match member {
                                    Some(label) => {
                                        let ctx = Ctx::new(&self.plan.prepared, &self.request);
                                        let root = ctx.site_of(&segments[..segments.len() - 1]);
                                        root.and_then(|d| ctx.member(d, label)).is_some_and(|m| {
                                            matches!(
                                                m.ty,
                                                crate::verified::ir::syntax::Ty::Elem(
                                                    crate::verified::ir::syntax::Elem::Range(_)
                                                )
                                            )
                                        })
                                    }
                                    None => false,
                                };
                                super::Requirement::from(requirement).bound_message(range)
                            }),
                        _ => None,
                    },
                    requirement,
                },
            )?;
        }
        Ok(result)
    }
}

/// A source occurrence compatible with a place in a Core explanation.
/// Interned expressions can have several occurrences in the same declaration.
#[derive(Clone, Copy)]
pub struct Origin<'a> {
    pub declaration: &'a str,
    pub span: &'a Span,
}

/// The steps of a result in evaluation order. Steps of one instance share its place.
pub struct Trace<'a> {
    /// The instances, each after the instance that it is below.
    pub instances: Vec<TraceInstance>,
    pub steps: Vec<TraceStep<'a>>,
}

/// Where the caller finds an instance. It stores its own part of the path only, so the size of a
/// trace does not grow with the length of its paths.
pub struct TraceInstance {
    /// The position in [`Trace::instances`] of the row that it is below, or none from the root.
    pub above: Option<usize>,
    /// The caller path from there.
    pub parts: Vec<Segment>,
}

impl Trace<'_> {
    /// The caller path of the instance that a step belongs to.
    pub fn instance(&self, step: &TraceStep<'_>) -> Vec<Segment> {
        let mut path = Vec::new();
        let mut at = Some(step.instance);
        while let Some(index) = at {
            let TraceInstance { above, parts } = &self.instances[index];
            path.extend(parts.iter().rev().cloned());
            at = *above;
        }
        path.reverse();
        path
    }
}

/// The instances of a trace, found by their Core path.
struct TracedInstances {
    instances: Vec<TraceInstance>,
    /// The definition that each caller path leads to.
    sites: Vec<usize>,
    /// The index of a path: 1 for a row that other paths can start from, and 0 otherwise.
    known: KeyTable,
}

impl<'a> std::ops::Deref for Trace<'a> {
    type Target = [TraceStep<'a>];
    fn deref(&self) -> &Self::Target {
        &self.steps
    }
}

/// A step keeps Core's result and ordered reads together with the caller's
/// instance and list positions (nearest binder first).
pub struct TraceStep<'a> {
    pub step: crate::verified::eval::outcome::Explained,
    pub node: &'a Node,
    pub definition: usize,
    pub owner: Option<usize>,
    /// The step returns the value of its owning member.
    pub member_root: bool,
    pub identity: &'a Identity,
    /// Its position in [`Trace::instances`].
    pub instance: usize,
    pub positions: Vec<usize>,
    pub origins: Vec<Origin<'a>>,
}

impl<'a> crate::runtime::Answer<'a> {
    pub fn trace(&mut self, label: usize) -> Result<Option<Trace<'a>>, RequestError> {
        let mut host = Allocation::Growing;
        let Some(root) = self.root(label) else {
            return Ok(None);
        };
        let steps = self.explain_on(root, &mut host)?;
        self.trace_steps(self.plan, steps, &mut host).map(Some)
    }
}

impl crate::runtime::SharedAnswer {
    pub fn trace_at(&mut self, path: &[Segment]) -> Result<Option<Trace<'_>>, RequestError> {
        self.trace_at_on(path, &mut Allocation::Growing)
    }

    pub(super) fn trace_at_on(
        &mut self,
        path: &[Segment],
        host: &mut impl Storage,
    ) -> Result<Option<Trace<'_>>, RequestError> {
        let steps = match self.resolve_on(path, host)? {
            Some((Some(target), _)) => self.explain_on(target, host)?,
            Some((None, _)) => Vec::new(),
            None => return Ok(None),
        };
        self.trace_steps(&self.plan, steps, host).map(Some)
    }

    pub fn trace(&mut self, label: usize) -> Result<Option<Trace<'_>>, RequestError> {
        let mut host = Allocation::Growing;
        let Some(root) = self.root(label) else {
            return Ok(None);
        };
        let steps = self.explain_on(root, &mut host)?;
        self.trace_steps(&self.plan, steps, &mut host).map(Some)
    }
}

impl<P> crate::runtime::Response<P> {
    /// Resolve only the places reached from this result. The artifact supplies
    /// the occurrence ranges even when the source document is unavailable.
    fn trace_steps<'a, M: Storage>(
        &self,
        plan: &'a ExecutionPlan,
        steps: Vec<crate::runtime::Explained>,
        host: &mut M,
    ) -> Result<Trace<'a>, RequestError> {
        use crate::verified::eval::cells::{
            frame_instance, frame_owner, instance_definition, instance_path, try_positions,
        };
        let ctx = Ctx::new(&plan.prepared, &self.request);
        // The literal one is interned with ordinary unit sizes. Attribute
        // it to a private basis only in frames that actually read the basis.
        if steps.is_empty() {
            return Ok(Trace {
                instances: Vec::new(),
                steps: Vec::new(),
            });
        }
        let mut used_bases = Vec::new();
        if !plan.bases.is_empty() {
            for step in &steps {
                if let Node::SizeOf(m, u) = ctx.program.exprs.nodes[step.place.expr] {
                    if plan.basis((m, u)).is_some() {
                        append(host, &mut used_bases, (step.place.frame, (m, u)))?;
                    }
                }
            }
        }
        used_bases.sort_unstable();
        let mut groups = KeyTable::try_new(host)?;
        let mut sites = KeyTable::try_new(host)?;
        let mut occurrences: Vec<Vec<Origin>> = Vec::new();
        let mut result = host.fresh(steps.len())?;
        let mut traced = TracedInstances {
            instances: Vec::new(),
            sites: Vec::new(),
            known: KeyTable::try_new(host)?,
        };
        let mut stack = Vec::new();
        for step in steps {
            let frame = step.place.frame;
            let instance = frame_instance(&self.heap, frame);
            let d = instance_definition(&self.heap, instance);
            let src = &plan.sources.definitions[d];
            let owner = frame_owner(&self.heap, frame);
            let basis_frame = (owner.is_none() && !used_bases.is_empty()).then_some(frame);
            let key = match owner {
                Some(label) => (d, 1, label),
                None => (d, 0, basis_frame.unwrap_or(0)),
            };
            let group = match groups.get(key) {
                Some(group) => group,
                None => {
                    let group = groups.entries.len();
                    groups.try_insert(key, group, host)?;
                    let mut add = |expr, decl: &'a Declaration| {
                        source_order(host, &mut stack, ctx.program, expr, |offset, site, host| {
                            let key = (group, site, 0);
                            let index = match sites.get(key) {
                                Some(i) => i,
                                None => {
                                    let i = occurrences.len();
                                    append(host, &mut occurrences, Vec::new())?;
                                    sites.try_insert(key, i, host)?;
                                    i
                                }
                            };
                            append(
                                host,
                                &mut occurrences[index],
                                Origin {
                                    declaration: &decl.name,
                                    span: &decl.occurrences[offset],
                                },
                            )?;
                            Ok::<(), Stop>(())
                        })
                    };
                    if let Some(l) = owner {
                        let expr = ctx.member_expr(d, l).expect("BUG: frame owner is a member");
                        add(expr, &src.members[&l])?;
                    } else {
                        let bases = plan.bases.iter().filter_map(|basis| {
                            (basis.owner == d
                                && used_bases.binary_search(&(frame, basis.key)).is_ok())
                            .then_some((&basis.key, &basis.declaration))
                        });
                        for (&(m, u), decl) in src.sizes.iter().chain(bases) {
                            let expr = ctx
                                .size_row(d, m, u)
                                .expect("BUG: admitted unit has a size");
                            add(expr, decl)?;
                        }
                    }
                    group
                }
            };
            let origins = match ctx.program.exprs.nodes[step.place.expr] {
                Node::SizeOf(m, u) => {
                    let decl = src
                        .sizes
                        .get(&(m, u))
                        .or_else(|| plan.basis((m, u)))
                        .expect("BUG: admitted unit has a declaration");
                    let mut origins = host.fresh(1)?;
                    origins.push(Origin {
                        declaration: &decl.name,
                        span: &decl.occurrences[0],
                    });
                    origins
                }
                _ => {
                    let i = sites
                        .get((group, step.place.expr, 0))
                        .expect("BUG: explained expression occurs in its owning declaration");
                    let mut origins = host.fresh(occurrences[i].len())?;
                    origins.extend_from_slice(&occurrences[i]);
                    origins
                }
            };
            let caller =
                self.traced(plan, instance_path(&self.heap, instance), &mut traced, host)?;
            result.push(TraceStep {
                node: &plan.prepared.program.exprs.nodes[step.place.expr],
                definition: d,
                owner,
                member_root: owner
                    .is_some_and(|label| ctx.member_expr(d, label) == Some(step.place.expr)),
                step,
                identity: &src.identity,
                instance: caller,
                positions: try_positions(&self.heap, frame, host)?,
                origins,
            });
        }
        Ok(Trace {
            instances: traced.instances,
            steps: result,
        })
    }

    /// The instance of a Core path. A path is translated from the nearest row above it, so a
    /// chain of rows costs one step for each row.
    fn traced(
        &self,
        plan: &ExecutionPlan,
        path: usize,
        traced: &mut TracedInstances,
        host: &mut impl Storage,
    ) -> Result<usize, RequestError> {
        use crate::verified::eval::cells::path_step;
        let known = |kind| traced.known.get((path, kind, 0));
        if let Some(known) = known(0).or_else(|| known(1)) {
            return Ok(known);
        }
        // The parts from the last to the first, and for each row the number of parts after it.
        let mut parts = Vec::new();
        let mut rows = Vec::new();
        let mut above = None;
        append(host, &mut rows, (path, 0))?;
        let mut at = path;
        while let Some((before, part)) = path_step(&self.heap, at) {
            if at != path && matches!(part, Seg::Position(_)) {
                above = traced.known.get((at, 1, 0));
                if above.is_some() {
                    break;
                }
                append(host, &mut rows, (at, parts.len()))?;
            }
            append(host, &mut parts, part)?;
            at = before;
        }
        parts.reverse();
        let mut start = 0;
        for &(path, after) in rows.iter().rev() {
            let end = parts.len() - after;
            let site = above.map(|row| traced.sites[row]);
            let (caller, key, site) =
                resolved(plan.resolve_path(site, &parts[start..end], true, host))?
                    .expect("BUG: admitted instance has a caller path");
            let index = append(
                host,
                &mut traced.instances,
                TraceInstance {
                    above,
                    parts: caller,
                },
            )?;
            append(host, &mut traced.sites, site)?;
            // Only a plain row determines its fields by its definition alone.
            let plain = matches!(key.last(), Some(Seg::Position(_)));
            if plain || after == 0 {
                traced
                    .known
                    .try_insert((path, usize::from(plain), 0), index, host)?;
            }
            if after == 0 {
                return Ok(index);
            }
            if plain {
                above = Some(index);
                start = end;
            }
        }
        unreachable!("BUG: the path itself has no parts after it")
    }
}

/// Parse a caller path with one-based row positions, such as `staff.2.salary`.
pub fn segments(path: &str) -> Option<Vec<Segment>> {
    checked_segments(path, &mut Direct)
        .unwrap_or_else(|_| unreachable!("BUG: a direct path buffer cannot refuse a write"))
}

pub(super) fn checked_segments(
    path: &str,
    host: &mut impl PathBuffers,
) -> Result<Option<Vec<Segment>>, Stop> {
    let mut parts = Vec::new();
    for piece in path_parts(path) {
        let Some((name, application, position)) = piece else {
            return Ok(None);
        };
        let mut bytes = host.fresh(name.len())?;
        bytes.extend_from_slice(name.as_bytes());
        bytes.make_ascii_lowercase();
        let name = String::from_utf8(bytes).expect("BUG: ASCII case conversion preserves UTF-8");
        host.put(&mut parts, named_segment(name, application))?;
        if let Some(i) = position {
            host.put(&mut parts, Segment::Position(i))?;
        }
    }
    Ok(Some(parts))
}

fn named_segment(name: String, application: bool) -> Segment {
    if application {
        Segment::Application(name)
    } else {
        Segment::Member(name)
    }
}

type PathPart<'a> = (&'a str, bool, Option<usize>);

fn path_parts(path: &str) -> impl Iterator<Item = Option<PathPart<'_>>> {
    let mut names = path.split('.').peekable();
    std::iter::from_fn(move || {
        let name = names.next()?;
        if name.is_empty()
            || name.starts_with('#')
            || name.contains(['[', ']'])
            || name.bytes().all(|c| c.is_ascii_digit())
        {
            return Some(None);
        }
        let part = if let Some(digits) = names.next_if(|s| s.bytes().all(|c| c.is_ascii_digit())) {
            digits
                .parse::<std::num::NonZeroUsize>()
                .ok()
                .map(|pos| (name, false, Some(pos.get())))
        } else {
            Some((name, names.peek().is_some(), None))
        };
        Some(part)
    })
}

/// Render a caller path using Lemma field and row syntax.
pub fn path_string(path: &[Segment]) -> String {
    path_string_on(path, &mut Direct)
        .unwrap_or_else(|_| unreachable!("BUG: admitted path length fits a string"))
}

pub(super) fn path_string_on(
    path: &[Segment],
    host: &mut impl TableBuffer<u8>,
) -> Result<String, Stop> {
    use std::fmt::Write;
    let mut length: usize = 0;
    for part in path {
        let bytes = match part {
            Segment::Member(name) | Segment::Application(name) => {
                length = length
                    .checked_add(usize::from(length != 0))
                    .ok_or(Stop::Index)?;
                name.len()
            }
            Segment::Position(i) => 2 + i.checked_ilog10().unwrap_or(0) as usize,
        };
        length = length.checked_add(bytes).ok_or(Stop::Index)?;
    }
    let mut result = String::from_utf8(host.fresh(length)?).expect("BUG: fresh bytes are empty");
    for part in path {
        match part {
            Segment::Member(name) | Segment::Application(name) => {
                if !result.is_empty() {
                    result.push('.');
                }
                result.push_str(name);
            }
            Segment::Position(i) => {
                write!(result, ".{i}").expect("BUG: writing to a string cannot fail")
            }
        }
    }
    Ok(result)
}
