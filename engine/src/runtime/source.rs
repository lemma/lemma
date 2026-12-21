//! Source locations are byte ranges. Each root stores one range per occurrence
//! in preorder, visiting operands in Core order, including repeated operands.
use super::{ExecutionPlan, LoadError, RequestError};
use crate::verified::eval::{
    context::Ctx,
    heap::{Req, Seg},
    request::Request,
};
use crate::verified::ir::program::{Node, Program};
use crate::verified::plan::{
    occurrences::node_parts,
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

/// The first label for each name, in the same order as the source tables.
pub(super) struct Names {
    pub members: BTreeMap<String, usize>,
    applications: BTreeMap<String, usize>,
    repository_inputs: BTreeMap<Vec<Segment>, usize>,
}

fn repository_path(name: &str) -> Option<Vec<Segment>> {
    let (prefix, field) = name.rsplit_once('.')?;
    Some(
        prefix
            .split('.')
            .map(|s| Segment::Application(s.into()))
            .chain(std::iter::once(Segment::Member(field.into())))
            .collect(),
    )
}

impl From<&DefinitionSource> for Names {
    fn from(src: &DefinitionSource) -> Self {
        let mut repository_inputs = BTreeMap::new();
        let mut members = BTreeMap::new();
        let mut applications = BTreeMap::new();
        for (&id, member) in &src.members {
            if let Some(path) = repository_path(&member.name) {
                repository_inputs.entry(path).or_insert(id);
            } else {
                members.entry(member.name.clone()).or_insert(id);
            }
        }
        for (&id, name) in &src.applications {
            applications.entry(name.clone()).or_insert(id);
        }
        Self {
            members,
            applications,
            repository_inputs,
        }
    }
}

impl DefinitionSource {
    pub fn label(&self, name: &str) -> Option<usize> {
        self.members
            .iter()
            .find_map(|(&l, m)| (m.name == name).then_some(l))
    }
}

pub(super) type Bases = BTreeMap<(usize, usize), (usize, Declaration)>;

/// Walk in the order of the declaration spans, retaining repeated operands.
fn source_order(program: &Program, root: usize) -> impl Iterator<Item = usize> + '_ {
    let mut stack = vec![root];
    std::iter::from_fn(move || {
        let expr = stack.pop()?;
        stack.extend(node_parts(&program.exprs.nodes[expr]).into_iter().rev());
        Some(expr)
    })
}

impl Sources {
    pub(super) fn take_bases(&mut self) -> Bases {
        let mut bases = Bases::new();
        for (d, src) in self.definitions.iter_mut().enumerate() {
            for (key, mut decl) in src.sizes.extract_if(.., |_, decl| {
                decl.name.starts_with(crate::runtime::BASIS_PREFIX)
            }) {
                decl.name.drain(..crate::runtime::BASIS_PREFIX.len());
                bases.insert(key, (d, decl));
            }
        }
        bases
    }

    pub(super) fn check(&self, p: &Program, sizes: &[u64]) -> Result<(), LoadError> {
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
        let mut referenced = BTreeSet::new();
        for node in &p.exprs.nodes {
            if let Node::Violate(label, _, _) = node {
                if let Some(i) = label.checked_sub(crate::runtime::goal::FIRST_MESSAGE) {
                    if i >= self.messages.len() {
                        return Err(invalid);
                    }
                    referenced.insert(i);
                }
            }
        }
        if referenced.len() != self.messages.len()
            || self.messages.iter().collect::<BTreeSet<_>>().len() != self.messages.len()
        {
            return Err(invalid);
        }
        if self.definitions[p.root]
            .identity
            .effective_from
            .is_some_and(|start| start > self.selection_window.map_or(self.selection, |w| w.0))
        {
            return Err(invalid);
        }
        let mut private = BTreeSet::new();
        let mut public = BTreeSet::new();
        for (def, src) in p.definitions.iter().zip(&self.definitions) {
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
                            || !private.insert(key)
                        {
                            return Err(LoadError::Representation("invalid private unit basis"));
                        }
                    } else {
                        public.insert(key);
                    }
                }
            }
            let mut names = BTreeSet::new();
            let mut applications = BTreeSet::new();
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
                for i in source_order(p, expr) {
                    if let Node::Apply(_, label, _) = &p.exprs.nodes[i] {
                        applications.insert(*label);
                    }
                }
            }
            if !applications.iter().eq(src.applications.keys())
                || !src.members.values().all(|m| names.insert(&m.name))
            {
                return Err(invalid);
            }
            names.clear();
            if !src
                .applications
                .values()
                .all(|s| !s.is_empty() && names.insert(s))
            {
                return Err(invalid);
            }
        }
        if !private.is_disjoint(&public) {
            return Err(LoadError::Representation(
                "private unit basis conflicts with an authored unit",
            ));
        }
        Ok(())
    }

    pub(super) fn diagnose(&self, p: &Program, sizes: &[u64], report: Report) -> Diagnostic {
        use Reason::*;
        let (spot, path): (_, &[usize]) = match &report.reason {
            AnnotationShape(v) | UnresolvedName(v) | UnknownDefinition(v)
            | DuplicateArgument(v) | ArgumentNotGiven(v) | ApplicationOpen(v) | Rank(v)
            | NoType(v) | SizeNoType(v) => (report.spot, v),
            _ => (report.spot, &[]),
        };
        let locate = |mut expr: usize, decl: &Declaration| {
            let mut offset = 0;
            for &i in path {
                let parts = node_parts(&p.exprs.nodes[expr]);
                let Some(&next) = parts.get(i) else { break };
                offset += 1 + parts[..i].iter().map(|&id| sizes[id]).sum::<u64>();
                expr = next;
            }
            let offset = usize::try_from(offset)
                .expect("BUG: an admitted declaration has fewer occurrences than 2^32");
            decl.occurrences[offset].clone()
        };
        let span = match spot {
            Spot::Program => self.program.clone(),
            Spot::Measure(m) => self.measures[m].clone(),
            Spot::Definition(d) => self.definitions[d].span.clone(),
            Spot::Member(d, l) => {
                let m = p.definitions[d]
                    .members
                    .iter()
                    .find(|m| m.label == l)
                    .expect("BUG: reported member exists");
                locate(m.expr, &self.definitions[d].members[&l])
            }
            Spot::Size(d, m, u) => {
                let row = p.definitions[d]
                    .tables
                    .iter()
                    .filter(|t| t.measure == m)
                    .flat_map(|t| &t.rows)
                    .find(|r| r.name == u)
                    .expect("BUG: reported unit exists");
                locate(row.size, &self.definitions[d].sizes[&(m, u)])
            }
        };
        Diagnostic { report, span }
    }
}

impl ExecutionPlan {
    pub fn sources(&self) -> &Sources {
        &self.sources
    }

    /// Translate a caller key or instance path. Intake checks supply permissions.
    pub fn key(&self, path: &[Segment]) -> Option<Vec<Seg>> {
        self.key_at(self.sources.selection, path)
    }

    /// Resolve a caller path against the same selection used by evaluate_at.
    pub fn key_at(&self, instant: u64, path: &[Segment]) -> Option<Vec<Seg>> {
        if !self.covers(instant) {
            return None;
        }
        if let (None, [Segment::Member(name)]) = (self.rows.family, path) {
            let d = self.prepared.program.root;
            return Some(vec![Seg::Label(self.public_member(d, name)?)]);
        }
        self.resolve_keys(path, instant).next()
    }

    /// Resolve a public root member for traces and dependency queries.
    pub fn label(&self, name: &str) -> Option<usize> {
        self.label_at(self.sources.selection, name)
    }

    pub fn label_at(&self, instant: u64, name: &str) -> Option<usize> {
        self.public_member(self.definition_at(instant)?, &name.to_ascii_lowercase())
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
            self.rows.alternatives[&(d, label)]
                [self.rows.inherited[&(d, label)].partition_point(|&start| start <= instant)],
        )
    }

    pub(super) fn public_member(&self, d: usize, name: &str) -> Option<usize> {
        let &l = self.names[d].members.get(name)?;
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
    ) -> impl Iterator<Item = Vec<Seg>> + 'a {
        let shared = self
            .definition_at(instant)
            .and_then(|d| self.names[d].repository_inputs.get(path))
            .copied();
        let prefix = self
            .rows
            .family
            .map(|_| Segment::Application("#root".into()));
        let mut pending = vec![Vec::<usize>::new()];
        std::iter::from_fn(move || loop {
            let choices = pending.pop()?;
            if let Some(label) = shared {
                return Some(
                    self.root_application(instant)
                        .map(Seg::Application)
                        .into_iter()
                        .chain([Seg::Label(label)])
                        .collect(),
                );
            }
            let mut index = 0;
            let resolved = self.translate(prefix.iter().chain(path), false, |d, s| {
                let names = &self.names[d];
                Some(match s {
                    Segment::Member(name) => Seg::Label(self.public_member(d, name)?),
                    Segment::Position(i) => Seg::Position(*i),
                    Segment::Application(name) => {
                        if let Some((label, apps)) =
                            names.members.get(name).copied().and_then(|l| {
                                self.rows.alternatives.get(&(d, l)).map(|apps| (l, apps))
                            })
                        {
                            if let Some(starts) = self.rows.inherited.get(&(d, label)) {
                                Seg::Application(
                                    apps[starts.partition_point(|&start| start <= instant)],
                                )
                            } else if let Some(&app) = choices.get(index) {
                                index += 1;
                                Seg::Application(app)
                            } else {
                                for &app in apps.iter().rev() {
                                    let mut next = choices.clone();
                                    next.push(app);
                                    pending.push(next);
                                }
                                return None;
                            }
                        } else {
                            let &l = names.applications.get(name)?;
                            if self.rows.mapped.contains_key(&(d, l))
                                || self.rows.reverse.contains_key(&(d, l))
                                || self.rows.alias.contains_key(&(d, l))
                            {
                                return None;
                            }
                            Seg::Application(l)
                        }
                    }
                })
            });
            if resolved.is_some() {
                return resolved;
            }
        })
    }

    pub fn caller_path(&self, path: &[Seg]) -> Option<Vec<Segment>> {
        self.resolve_path(path, true)
    }

    pub(super) fn input_path(&self, path: &[Seg]) -> Option<Vec<Segment>> {
        self.resolve_path(path, false)
    }

    fn resolve_path(&self, path: &[Seg], public: bool) -> Option<Vec<Segment>> {
        let mut result = Vec::new();
        if path.is_empty() {
            return Some(result);
        }
        if let Some((Seg::Label(label), prefix)) = path
            .split_last()
            .filter(|(_, p)| p.is_empty() || self.rows.family.is_some() && p.len() == 1)
        {
            let d = if prefix.is_empty() {
                self.prepared.program.root
            } else {
                self.site_at(prefix)?
            };
            let root = &self.sources.definitions[d];
            let name = &root.members.get(label)?.name;
            if let Some(path) = repository_path(name) {
                return Some(path);
            }
        }
        self.translate(path.iter(), public, |d, s| {
            let src = &self.sources.definitions[d];
            if let Seg::Application(id) = s {
                if let Some((l, _)) = self.rows.mapped.get(&(d, *id)) {
                    if !public {
                        return None;
                    }
                    result.push(Segment::Member(src.members.get(l)?.name.clone()));
                    return Some(*s);
                }
                if let Some(l) = self.rows.alias.get(&(d, *id)) {
                    if d == self.prepared.program.root && self.rows.family == Some(*l) {
                        return Some(*s);
                    }
                    result.push(Segment::Application(src.members.get(l)?.name.clone()));
                    return Some(*s);
                }
                let start = result.len();
                for row in self.rows.ancestry(d, *id) {
                    let owner = &self.sources.definitions[row.owner];
                    result.push(Segment::Position(row.position));
                    result.push(Segment::Member(owner.members.get(&row.list)?.name.clone()));
                }
                if result.len() > start {
                    result[start..].reverse();
                    return Some(*s);
                }
            }
            result.push(match s {
                Seg::Application(l) => Segment::Application(src.applications.get(l)?.clone()),
                Seg::Label(l) => {
                    if let Some(&(list, pos)) = self.rows.cell_positions.get(&(d, *l)) {
                        result.push(Segment::Member(src.members.get(&list)?.name.clone()));
                        result.push(Segment::Position(pos));
                        return Some(*s);
                    }
                    let label = match self.rows.private_inputs.get(&(d, *l)) {
                        Some(Some(source)) if public => source,
                        _ => l,
                    };
                    Segment::Member(src.members.get(label)?.name.clone())
                }
                Seg::Position(i) => Segment::Position(*i),
            });
            Some(*s)
        })?;
        Some(result)
    }

    fn translate<T>(
        &self,
        path: impl Iterator<Item = T>,
        public: bool,
        mut segment: impl FnMut(usize, T) -> Option<Seg>,
    ) -> Option<Vec<Seg>> {
        let request = Request::new();
        let ctx = Ctx::new(&self.prepared, &request);
        let mut d = ctx.program.root;
        let mut out = Vec::new();
        let mut mapped = false;
        let mut caller = d;
        for part in path {
            let mut s = segment(d, part)?;
            if (mapped || matches!(out.last(), Some(Seg::Label(_))))
                != matches!(s, Seg::Position(_))
            {
                return None;
            }
            if let (Some(Seg::Label(list)), Seg::Position(pos)) = (out.last(), s) {
                let nested = match out.as_slice() {
                    [.., Seg::Application(parent), _] => {
                        self.rows.nested.get(&(caller, *parent, *list, pos))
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
                            return None;
                        }
                        mapped = true;
                        d = target;
                    } else {
                        d = ctx.applied_definition(d, n)?;
                    }
                }
                // A map body appends its binder position after selecting
                // the application. This position does not enter a new site.
                Seg::Position(i) if mapped => {
                    if i == 0 {
                        return None;
                    }
                    mapped = false;
                }
                Seg::Position(i) => {
                    if i == 0 {
                        return None;
                    }
                    let Some(Seg::Label(list)) = out.last() else {
                        unreachable!("BUG: a row follows a list")
                    };
                    d = *self.rows.children.get(&(d, *list))?;
                }
                Seg::Label(_) => {}
            }
            out.push(s);
        }
        (!mapped).then_some(out)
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
    pub fn violations(&self, label: usize) -> Option<Vec<ViolationSource<'_>>> {
        Some(self.outcome_sources(self.outcome(label)?))
    }

    pub fn violations_at(
        &mut self,
        path: &[Segment],
    ) -> Result<Option<Vec<ViolationSource<'_>>>, RequestError> {
        let outcome = self.outcome_at(path)?;
        Ok(outcome.map(|outcome| self.outcome_sources(outcome)))
    }

    /// Resolve the ordered sources of an outcome from this answer's own heap.
    pub fn outcome_sources(&self, outcome: crate::runtime::Outcome) -> Vec<ViolationSource<'_>> {
        use crate::verified::eval::{cells::path_segments, heap::Cell, outcome::Outcome};
        let Outcome::Violation(id) = outcome else {
            return Vec::new();
        };
        let mut result = Vec::new();
        for &source in self.heap.sources_of(id) {
            let Cell::Source(subject, ref requirement) = self.heap.cells[source] else {
                unreachable!("BUG: a violation contains only sources")
            };
            let Cell::Subject(path, member, enclosing) = self.heap.cells[subject] else {
                unreachable!("BUG: a source has a subject")
            };
            let mut segments = path_segments(&self.heap, path);
            if let Some(l) = member {
                segments.push(Seg::Label(l));
            }
            result.push(ViolationSource {
                path: self
                    .plan
                    .caller_path(&segments)
                    .expect("BUG: admitted source path has a caller mapping"),
                enclosing: self.heap.enclosings_of(enclosing),
                message: match requirement {
                    Req::Stated(goal, _) => goal
                        .checked_sub(crate::runtime::goal::FIRST_MESSAGE)
                        .and_then(|i| self.plan.sources.messages.get(i))
                        .map(String::as_str),
                    _ => None,
                },
                requirement,
            });
        }
        result
    }
}

/// A source occurrence compatible with a place in a Core explanation.
/// Interned expressions can have several occurrences in the same declaration.
#[derive(Clone, Copy)]
pub struct Origin<'a> {
    pub declaration: &'a str,
    pub span: &'a Span,
}

/// A step keeps Core's result and ordered reads together with the caller's
/// instance path and list positions (nearest binder first).
pub struct TraceStep<'a> {
    pub step: crate::verified::eval::outcome::Explained,
    pub node: &'a Node,
    pub definition: usize,
    pub owner: Option<usize>,
    /// The step returns the value of its owning member.
    pub member_root: bool,
    pub identity: &'a Identity,
    pub instance: Vec<Segment>,
    pub positions: Vec<usize>,
    pub origins: Vec<Origin<'a>>,
}

impl<'a> crate::runtime::Answer<'a> {
    pub fn trace(&mut self, label: usize) -> Result<Option<Vec<TraceStep<'a>>>, RequestError> {
        let steps = self.explain(label)?;
        Ok(steps.map(|steps| self.trace_steps(self.plan, steps)))
    }
}

impl crate::runtime::SharedAnswer {
    pub fn trace_at(
        &mut self,
        path: &[Segment],
    ) -> Result<Option<Vec<TraceStep<'_>>>, RequestError> {
        let steps = match self.resolve_outcome(path)? {
            Some((Some(target), _)) => self.explain_place(target)?,
            Some((None, _)) => Vec::new(),
            None => return Ok(None),
        };
        Ok(Some(self.trace_steps(&self.plan, steps)))
    }

    pub fn trace(&mut self, label: usize) -> Result<Option<Vec<TraceStep<'_>>>, RequestError> {
        let steps = self.explain(label)?;
        Ok(steps.map(|steps| self.trace_steps(&self.plan, steps)))
    }
}

impl<P> crate::runtime::Response<P> {
    /// Resolve only the places reached from this result. The artifact supplies
    /// the occurrence ranges even when the source document is unavailable.
    fn trace_steps<'a>(
        &self,
        plan: &'a ExecutionPlan,
        steps: Vec<crate::runtime::Explained>,
    ) -> Vec<TraceStep<'a>> {
        use crate::verified::eval::cells::{
            frame_instance, frame_owner, frame_positions, instance_definition, instance_path,
            path_segments,
        };
        let ctx = Ctx::new(&plan.prepared, &self.request);
        // The literal one is interned with ordinary unit sizes. Attribute
        // it to a private basis only in frames that actually read the basis.
        let mut used_bases = BTreeSet::new();
        if !plan.bases.is_empty() {
            for step in &steps {
                if let Node::SizeOf(m, u) = ctx.program.exprs.nodes[step.place.expr] {
                    if plan.bases.contains_key(&(m, u)) {
                        used_bases.insert((step.place.frame, (m, u)));
                    }
                }
            }
        }
        let mut indexes = BTreeMap::new();
        let mut result = Vec::with_capacity(steps.len());
        for step in steps {
            let frame = step.place.frame;
            let instance = frame_instance(&self.heap, frame);
            let d = instance_definition(&self.heap, instance);
            let src = &plan.sources.definitions[d];
            let owner = frame_owner(&self.heap, frame);
            let basis_frame = (owner.is_none() && !used_bases.is_empty()).then_some(frame);
            let index = indexes.entry((d, owner, basis_frame)).or_insert_with(|| {
                let mut index = BTreeMap::<usize, Vec<Origin>>::new();
                let mut add = |expr, decl: &'a Declaration| {
                    for (site, span) in source_order(ctx.program, expr).zip(&decl.occurrences) {
                        index.entry(site).or_default().push(Origin {
                            declaration: &decl.name,
                            span,
                        });
                    }
                };
                if let Some(l) = owner {
                    let expr = ctx.member_expr(d, l).expect("BUG: frame owner is a member");
                    add(expr, &src.members[&l]);
                } else {
                    let bases = plan.bases.iter().filter_map(|(key, (owner, decl))| {
                        (*owner == d && used_bases.contains(&(frame, *key))).then_some((key, decl))
                    });
                    for (&(m, u), decl) in src.sizes.iter().chain(bases) {
                        let expr = ctx
                            .size_row(d, m, u)
                            .expect("BUG: admitted unit has a size");
                        add(expr, decl);
                    }
                }
                index
            });
            let origins = match ctx.program.exprs.nodes[step.place.expr] {
                Node::SizeOf(m, u) => {
                    let decl = src
                        .sizes
                        .get(&(m, u))
                        .or_else(|| plan.bases.get(&(m, u)).map(|(_, decl)| decl))
                        .expect("BUG: admitted unit has a declaration");
                    vec![Origin {
                        declaration: &decl.name,
                        span: &decl.occurrences[0],
                    }]
                }
                _ => index
                    .get(&step.place.expr)
                    .expect("BUG: explained expression occurs in its owning declaration")
                    .clone(),
            };
            let path = path_segments(&self.heap, instance_path(&self.heap, instance));
            result.push(TraceStep {
                node: &plan.prepared.program.exprs.nodes[step.place.expr],
                definition: d,
                owner,
                member_root: owner
                    .is_some_and(|label| ctx.member_expr(d, label) == Some(step.place.expr)),
                step,
                identity: &src.identity,
                instance: plan
                    .caller_path(&path)
                    .expect("BUG: admitted instance has a caller path"),
                positions: frame_positions(&self.heap, frame),
                origins,
            });
        }
        result
    }
}

/// Parse a caller path with one-based row positions, such as `staff.2.salary`.
pub fn segments(path: &str) -> Option<Vec<Segment>> {
    let mut parts = Vec::new();
    let mut names = path.split('.').peekable();
    while let Some(name) = names.next() {
        if name.is_empty()
            || name.starts_with('#')
            || name.contains(['[', ']'])
            || name.bytes().all(|c| c.is_ascii_digit())
        {
            return None;
        }
        let name = name.to_ascii_lowercase();
        if let Some(digits) = names.next_if(|s| s.bytes().all(|c| c.is_ascii_digit())) {
            let position = digits.parse::<std::num::NonZeroUsize>().ok()?;
            parts.push(Segment::Member(name));
            parts.push(Segment::Position(position.get()));
        } else if names.peek().is_some() {
            parts.push(Segment::Application(name));
        } else {
            parts.push(Segment::Member(name));
        }
    }
    Some(parts)
}

/// Render a caller path using Lemma field and row syntax.
pub fn path_string(path: &[Segment]) -> String {
    use std::fmt::Write;
    let mut result = String::new();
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
    result
}
