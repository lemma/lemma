//! Emit children before parents. Recursive row reads share the rank of their member.
//! A request list and every name reading it share the admitted row ceiling.
use super::{dates::duration, error, Artifact, Error, Form, Graph, Scope, Span};
use crate::runtime::{
    ir::{
        annotations::{AnnNode, Annotations, MemberAnn, SizeAnn, UnitRank},
        program::{
            Argument, Branch, Definition, Exprs, Factor, Member, Node, Program, Table, UnitRow,
        },
        syntax::{Direction, Elem, Meas, Op, RangeOf, Ty},
    },
    plan::types::{
        callee, clone_elem, elem_sub, inst_defs, key_part_elem, key_part_of, literal_of, op_type,
        union_sets, Literal,
    },
};
use crate::runtime::{Declaration, DefinitionSource, Identity, Sources, Temporal};
use crate::DiagnosticKind as Code;
use std::{collections::BTreeMap, sync::Arc};

pub(super) struct Ordering {
    pub(super) nodes: Vec<usize>,
    pub(super) recursive: BTreeMap<usize, usize>,
    groups: Vec<usize>,
}

// Strongly connected components in dependency-first order. Only projections
// through a row of this definition may close a cycle within a component.
fn components(deps: &[Vec<usize>], roots: impl Iterator<Item = usize>) -> Vec<usize> {
    let mut users = vec![vec![]; deps.len()];
    let mut seen = vec![false; deps.len()];
    let mut finish = Vec::new();
    for (i, inputs) in deps.iter().enumerate() {
        for &input in inputs {
            users[input].push(i);
        }
    }
    for i in roots {
        let mut stack = vec![(i, false)];
        while let Some((id, exit)) = stack.pop() {
            if exit {
                finish.push(id);
            } else if !std::mem::replace(&mut seen[id], true) {
                stack.push((id, true));
                stack.extend(deps[id].iter().map(|&j| (j, false)));
            }
        }
    }
    let mut groups = vec![usize::MAX; deps.len()];
    for (group, id) in finish.into_iter().enumerate().rev() {
        let mut stack = vec![id];
        while let Some(j) = stack.pop() {
            if groups[j] == usize::MAX {
                groups[j] = group;
                stack.extend(&users[j]);
            }
        }
    }
    groups
}

pub(super) fn dependencies(g: &Graph, scopes: &[Scope]) -> Vec<Vec<usize>> {
    let mut dependencies: Vec<_> = g
        .nodes
        .iter()
        .map(|o| {
            let mut deps = o.parts.clone();
            if let Form::Compound(_, fs) = &o.form {
                for ((unit, _), &receiver) in fs.iter().zip(&o.parts) {
                    deps.extend(g.measures.size_ids(receiver, unit));
                }
            }
            if let Form::NamedUnit(u) = o.form {
                deps.extend(g.measures.size_ids(o.parts[0], &u));
            }
            if let Form::Index(d, fields) | Form::Unique(d, fields) = &o.form {
                deps.extend(fields.iter().map(|&l| g.roots[&(*d, l)]));
                for &v in g.row_versions.get(d).into_iter().flatten() {
                    deps.extend(
                        scopes[v]
                            .fields
                            .iter()
                            .map(|&l| g.roots[&(v, g.checked_field(v, l))]),
                    );
                }
            }
            if let Form::Across(ds, l) = &o.form {
                deps.extend(ds.iter().map(|&d| g.roots[&(d, *l)]));
            }
            if let Form::AddedItems(operand)
            | Form::Binder(operand, _)
            | Form::Selection(_, operand)
            | Form::CastReadsUnit(operand)
            | Form::Violation(_, operand) = o.form
            {
                deps.push(operand)
            }
            if let Form::Name(m) | Form::Projection(m) = o.form {
                deps.push(g.roots[&m])
            }
            deps
        })
        .collect();
    for (&id, &offset) in &g.clock_offsets {
        dependencies[id].push(offset);
    }
    for (m, &arg) in &g.bindings {
        dependencies[g.roots[m]].push(arg)
    }
    for (m, arg) in &g.arguments {
        dependencies[g.roots[m]].push(*arg);
    }
    for (&(d, list), bindings) in &g.row_wiring {
        let row = g.request_row(scopes, (d, list));
        for &(target, source) in bindings {
            dependencies[g.roots[&(row, target)]].push(g.roots[&(d, source)]);
        }
    }
    dependencies
}

// A bound input that names a caller member can read it at the original
// receiver. This avoids ranking the read above unrelated arguments.
fn project_arguments(
    nodes: &mut [super::Occurrence],
    roots: &BTreeMap<super::MemberId, usize>,
    groups: &[usize],
) -> bool {
    let mut changed = false;
    for id in 0..nodes.len() {
        let Form::Projection((child, label)) = nodes[id].form else {
            continue;
        };
        if groups[id] == usize::MAX
            || !matches!(
                nodes[roots[&(child, label)]].form,
                Form::Given(..) | Form::Argument(_)
            )
        {
            continue;
        }
        let receiver = &nodes[nodes[id].parts[0]];
        let (alias, local) = match receiver.form {
            Form::Name(m) => (m, true),
            Form::Projection(m) => (m, false),
            _ => continue,
        };
        let app = roots[&alias];
        if groups[id] != groups[app] {
            continue;
        }
        let Form::Application(owner, _, ref labels) = nodes[app].form else {
            continue;
        };
        if owner != child {
            continue;
        }
        let Some(index) = labels.iter().position(|&l| l == label) else {
            continue;
        };
        let Form::Name(source) = nodes[nodes[app].parts[index]].form else {
            continue;
        };
        if source.0 != alias.0 {
            continue;
        }
        let parts = receiver.parts.clone();
        nodes[id].form = if local {
            Form::Name(source)
        } else {
            Form::Projection(source)
        };
        nodes[id].parts = parts;
        changed = true;
    }
    changed
}

/// Keep the resolved edges, without expanding a transitive set per rule.
#[derive(Default)]
pub(crate) struct References {
    pub inputs: BTreeMap<String, Vec<usize>>,
    pub numbered: BTreeMap<(usize, usize), (usize, usize)>,
    /// The inputs that a request can supply, with their nodes.
    pub writable: BTreeMap<(usize, usize), usize>,
    pub rules: BTreeMap<usize, BTreeMap<String, usize>>,
    pub edges: Vec<Vec<usize>>,
    /// Reads of a member through a row of the spec's own type, with that member.
    pub row_reads: std::collections::BTreeSet<(usize, usize)>,
    /// Members of such rows with the value that the instance passes to them.
    pub row_values: std::collections::BTreeSet<(usize, usize)>,
    pub users: std::sync::OnceLock<Vec<Vec<usize>>>,
}

impl References {
    fn new(g: &Graph, scopes: &[Scope]) -> Result<Self, Error> {
        let mut edges = dependencies(g, scopes);
        // An instance does not read its arguments. Its members read them.
        for (i, node) in g.nodes.iter().enumerate() {
            let Form::Application(d, _, labels) = &node.form else {
                continue;
            };
            edges[i].drain(..node.parts.len());
            for (&label, &arg) in labels.iter().zip(&node.parts) {
                edges[g.roots[&(*d, label)]].push(arg);
            }
        }
        // A request can write an amount in a unit that data sizes.
        for (&key, &id) in &g.roots {
            if !matches!(g.nodes[id].form, Form::Given(..) | Form::Rows(_))
                || key.1 >= scopes[key.0].spec.data.len()
            {
                continue;
            }
            if let Some((owner, measure)) = g.amount_table(scopes, key, &g.nodes[id].at)? {
                let units = g.dynamic_units(owner, measure);
                edges[id].extend(units.iter().map(|(_, unit)| unit.size));
            }
        }
        let mut refs = Self {
            edges,
            ..Self::default()
        };
        for (d, scope) in scopes.iter().enumerate() {
            if scope.request_root == d {
                refs.rules.entry(d).or_default();
            }
            for &row in scope.rows.values() {
                refs.rules
                    .entry(scopes[row].storage.unwrap_or(row))
                    .or_default();
            }
        }
        for (&(d, list), values) in &g.row_wiring {
            if g.request_row(scopes, (d, list)) == d {
                refs.row_values.extend(
                    values
                        .iter()
                        .map(|&(target, source)| (g.roots[&(d, target)], g.roots[&(d, source)])),
                );
            }
        }
        for (&(d, label), &id) in &g.roots {
            if label < scopes[d].spec.data.len() {
                if g.numbered.fixed((d, label)) {
                    refs.numbered.insert(
                        (d, label),
                        (scopes[d].rows[&label], scopes[d].fallback[&label].len()),
                    );
                }
                if !matches!(g.nodes[id].form, Form::Given(..) | Form::Rows(_))
                    || g.bindings.contains_key(&(d, label))
                    || scopes[d]
                        .open_fields
                        .as_ref()
                        .is_some_and(|open| !open.contains(&label))
                {
                    continue;
                }
                refs.writable.insert((d, label), id);
                if let Some(path) = member_path(scopes, d, label) {
                    refs.inputs.entry(path).or_default().push(id);
                }
            } else if let Some(rules) = refs.rules.get_mut(&scopes[d].storage.unwrap_or(d)) {
                if let Some(rule) = scopes[d].spec.rules.get(label - scopes[d].spec.data.len()) {
                    rules.insert(rule.name.clone(), id);
                }
            }
        }
        for (&d, extra) in &g.extra {
            for (&label, name) in extra {
                if !name.starts_with('#') && g.book_declarations.contains_key(&(d, name.clone())) {
                    refs.inputs
                        .entry(name.clone())
                        .or_default()
                        .push(g.roots[&(d, label)]);
                }
            }
        }
        Ok(refs)
    }

    fn prune(&mut self, g: &Graph, results: &[Option<Emitted>], constants: &BTreeMap<usize, bool>) {
        let own_row = |i: usize| matches!(&results[i], Some(r) if matches!(r.elem, Elem::Row(_)));
        for (i, node) in g.nodes.iter().enumerate() {
            let mut receiver = i;
            while let Form::Projection(_) = g.nodes[receiver].form {
                receiver = g.nodes[receiver].parts[0];
                if own_row(receiver) {
                    if let Form::Projection(m) = node.form {
                        self.row_reads.insert((i, g.roots[&m]));
                    }
                    break;
                }
            }
        }
        let edges = &mut self.edges;
        for (i, node) in g.nodes.iter().enumerate() {
            if !matches!(node.form, Form::Choose) {
                continue;
            }
            let rest = edges[i].split_off(node.parts.len());
            edges[i].clear();
            let mut fallback = true;
            for branch in node.parts[1..].rchunks_exact(2) {
                let guard = branch[0];
                let known = match g.nodes[guard].form {
                    Form::Boolean(b) => Some(b),
                    _ => results[guard]
                        .as_ref()
                        .and_then(|r| constants.get(&r.expr).copied()),
                };
                match known {
                    Some(false) => continue,
                    Some(true) => {
                        edges[i].push(branch[1]);
                        fallback = false;
                        break;
                    }
                    _ => edges[i].extend_from_slice(branch),
                }
            }
            if fallback {
                edges[i].push(node.parts[0]);
            }
            edges[i].extend(rest);
        }
    }
}

pub(super) fn order(g: &mut Graph, scopes: &[Scope]) -> Result<Ordering, Error> {
    g.type_vetoes()?;
    let mut dependencies = dependencies(g, scopes);
    if !g.indexes.is_empty()
        || !g.copied_lists.is_empty()
        || (!g.bindings.is_empty() && !g.measures.tables.is_empty())
    {
        let groups = components(&dependencies, g.roots.values().copied());
        let forwarded = project_arguments(&mut g.nodes, &g.roots, &groups);
        let rows = !g.copied_lists.is_empty() && g.specialize_rows(scopes, &groups);
        let units = g.static_receivers(scopes, &groups);
        let lookups = !g.indexes.is_empty() && g.split_lookups(scopes, &groups);
        if units || rows || forwarded || lookups {
            dependencies = self::dependencies(g, scopes);
        }
    }
    // Supplied amounts may name only unit rows below the input's rank.
    // Visit literal sizes first, then computed sizes and their dependencies
    // before unrelated inputs, even when no fallback mentions the unit.
    let sizes = g.measures.tables.values().flatten().map(|(_, u)| u.size);
    let ordered_sizes = sizes
        .clone()
        .filter(|&i| matches!(g.nodes[i].form, Form::Number(_)))
        .chain(sizes)
        .collect::<Vec<_>>();
    let roots = ordered_sizes
        .iter()
        .copied()
        .chain(g.roots.values().copied());
    let mut recursive = BTreeMap::new();
    let mut groups = Vec::new();
    if scopes
        .iter()
        .enumerate()
        .any(|(d, s)| s.rows.values().any(|&r| r == d))
    {
        groups = components(&dependencies, roots.clone());
        if project_arguments(&mut g.nodes, &g.roots, &groups) {
            dependencies = self::dependencies(g, scopes);
            groups = components(&dependencies, roots.clone());
        }
        // A component may move to a strict child or to its immediate
        // parent. Mixing directions would permit a child to feed its own
        // inherited argument. Leave that cycle for the ordinary diagnostic.
        let descends = g
            .nodes
            .iter()
            .enumerate()
            .filter_map(|(i, o)| {
                if let Form::Projection(m) = o.form {
                    if groups[g.roots[&m]] == groups[i] {
                        return Some(groups[i]);
                    }
                }
                None
            })
            .collect::<std::collections::BTreeSet<_>>();
        let mut inherits = std::collections::BTreeSet::new();
        for (&(d, list), bindings) in &g.row_wiring {
            if scopes[d].rows[&list] != d {
                continue;
            }
            for &(target, source) in bindings {
                let child = g.roots[&(d, target)];
                let owner = g.roots[&(d, source)];
                if groups[child] == groups[owner] {
                    inherits.insert(groups[child]);
                    if descends.contains(&groups[child]) {
                        continue;
                    }
                    let edge = dependencies[child]
                        .iter()
                        .rposition(|&i| i == owner)
                        .expect("BUG: row argument dependency");
                    dependencies[child].remove(edge);
                }
            }
        }
        for (i, o) in g.nodes.iter().enumerate() {
            if let Form::Projection(m) = o.form {
                let root = g.roots[&m];
                if groups[root] == groups[i]
                    && groups[o.parts[0]] != groups[i]
                    && !inherits.contains(&groups[i])
                {
                    dependencies[i].retain(|&j| j != root);
                    recursive.insert(i, root);
                }
            }
        }
    }
    let mut nodes = ordered_nodes(dependencies, roots).map_err(|cycle| {
        let sites = cycle.iter().map(|&i| g.nodes[i].at.clone()).collect();
        let participants: std::collections::BTreeSet<_> = cycle.into_iter().collect();
        let mut rules = Vec::new();
        let mut data = Vec::new();
        for (&(definition, label), node) in &g.roots {
            if !participants.contains(node) {
                continue;
            }
            let label = g.about.get(&(definition, label)).copied().unwrap_or(label);
            if let Some(path) = member_path(scopes, definition, label) {
                if label < scopes[definition].spec.data.len() {
                    data.push(path);
                } else {
                    rules.push(path);
                }
            }
        }
        let context = (rules.is_empty()
            && !data.is_empty()
            && participants.iter().all(|&i| {
                matches!(
                    g.nodes[i].form,
                    Form::Name(_) | Form::Projection(_) | Form::Given(..)
                )
            }))
        .then(|| format!("Circular data reference ({})", data.join(", ")));
        Error::Cycle(crate::compiler::Cycle {
            sites,
            rules,
            data,
            context,
        })
    })?;
    if !groups.is_empty() && (!recursive.is_empty() || !g.row_wiring.is_empty()) {
        nodes.sort_by_key(|&i| groups[i]);
    }
    Ok(Ordering {
        nodes,
        recursive,
        groups,
    })
}

fn member_path(scopes: &[Scope], mut definition: usize, label: usize) -> Option<String> {
    let scope = &scopes[definition];
    let name = if let Some(field) = scope.spec.data.get(label) {
        field.reference.name.as_str()
    } else {
        scope
            .spec
            .rules
            .get(label - scope.spec.data.len())?
            .name
            .as_str()
    };
    let mut names = vec![name];
    while let Some(parent) = scopes[definition].parent {
        let owner = &scopes[parent];
        if owner.spec.name == "#family" {
            break;
        }
        let alias = owner
            .children
            .iter()
            .chain(&owner.rows)
            .find_map(|(&alias, &child)| (child == definition).then_some(alias))
            .or_else(|| {
                owner.alternatives.iter().find_map(|(&alias, versions)| {
                    (owner.inherited(alias)
                        && versions.iter().any(|&(_, child)| child == definition))
                    .then_some(alias)
                })
            })?;
        names.push(&owner.spec.data.get(alias)?.reference.name);
        definition = parent;
    }
    names.reverse();
    Some(names.join("."))
}

pub(crate) fn dependency_order(
    dependencies: Vec<Vec<usize>>,
    roots: impl IntoIterator<Item = usize>,
    span: impl Fn(usize) -> Span,
) -> Result<Vec<usize>, Error> {
    ordered_nodes(dependencies, roots)
        .map_err(|cycle| Error::cycle(cycle.into_iter().map(span).collect()))
}

pub(super) fn ordered_nodes(
    mut dependencies: Vec<Vec<usize>>,
    roots: impl IntoIterator<Item = usize>,
) -> Result<Vec<usize>, Vec<usize>> {
    let mut done = vec![false; dependencies.len()];
    let mut active = vec![false; dependencies.len()];
    let mut ordered = Vec::new();
    for root in roots {
        if done[root] {
            continue;
        }
        let mut stack = vec![root];
        while let Some(&id) = stack.last() {
            active[id] = true;
            if let Some(dep) = dependencies[id].pop() {
                if active[dep] {
                    let start = stack
                        .iter()
                        .position(|&i| i == dep)
                        .expect("BUG: active dependency missing from stack");
                    return Err(stack.split_off(start));
                }
                if !done[dep] {
                    stack.push(dep)
                }
            } else {
                active[id] = false;
                done[id] = true;
                ordered.push(id);
                stack.pop();
            }
        }
    }
    Ok(ordered)
}

pub(super) struct Emitted {
    format_input: Option<Arc<[crate::runtime::Segment]>>,
    expr: usize,
    ann: usize,
    elem: Elem,
    list: bool,
    temporal: Temporal,
}

impl Emitted {
    pub(super) fn element(&self) -> &Elem {
        &self.elem
    }

    /// Whether this is one value that can have a unit.
    pub(super) fn plain_unit(&self) -> bool {
        !self.list
            && self.temporal == Temporal::Plain
            && matches!(
                self.elem,
                Elem::Measure(_) | Elem::Range(RangeOf::Measure(_))
            )
    }

    pub(super) fn input(&self) -> Option<&Arc<[crate::runtime::Segment]>> {
        self.format_input.as_ref()
    }

    fn type_name(&self) -> String {
        if self.list {
            return "list".to_owned();
        }
        self.primitive_kind()
            .map_or_else(|| "spec instance".to_owned(), |kind| kind.to_string())
    }

    fn primitive_kind(&self) -> Option<crate::compiler::parsing::PrimitiveKind> {
        if self.list {
            return None;
        }
        self.element_kind()
    }

    fn element_kind(&self) -> Option<crate::compiler::parsing::PrimitiveKind> {
        use crate::compiler::parsing::PrimitiveKind as Kind;
        let temporal = self.temporal;
        let elem = &self.elem;
        Some(match elem {
            Elem::Boolean => Kind::Boolean,
            Elem::Number => Kind::Number,
            Elem::Text => Kind::Text,
            Elem::Measure(Meas::Ratio) => Kind::Ratio,
            Elem::Measure(_) => match temporal {
                Temporal::Date => Kind::Date,
                Temporal::Time => Kind::Time,
                Temporal::Plain => Kind::Measure,
            },
            Elem::Range(RangeOf::Number) => Kind::NumberRange,
            Elem::Range(RangeOf::Measure(Meas::Ratio)) => Kind::RatioRange,
            Elem::Range(RangeOf::Measure(_)) => match temporal {
                Temporal::Date => Kind::DateRange,
                Temporal::Time => Kind::TimeRange,
                Temporal::Plain => Kind::MeasureRange,
            },
            Elem::Inst(_) | Elem::Row(_) => return None,
        })
    }

    fn is_date(&self) -> bool {
        !self.list && self.temporal == Temporal::Date && super::units::date_type(&self.elem)
    }
    fn ty(&self) -> Ty {
        if self.list {
            Ty::List(clone_elem(&self.elem))
        } else {
            Ty::Elem(clone_elem(&self.elem))
        }
    }
}

pub(super) fn check_time_offsets(
    at: &Span,
    left: Option<&crate::compiler::literals::TimezoneValue>,
    right: Option<&crate::compiler::literals::TimezoneValue>,
) -> Result<(), Error> {
    if left.map_or(0, |z| z.offset_minutes) != right.map_or(0, |z| z.offset_minutes) {
        return Err(error(
            Code::InvalidRange,
            at,
            "time range endpoints must have the same timezone offset",
        ));
    }
    Ok(())
}

fn range_requirement(kind: &RangeOf, temporal: Temporal) -> &'static str {
    match kind {
        RangeOf::Number => "a number range requires two bare numbers",
        RangeOf::Measure(Meas::Ratio) => {
            "a ratio range requires a ratio unit such as % on both endpoints"
        }
        RangeOf::Measure(_) if temporal == Temporal::Time => "a time range requires two times",
        RangeOf::Measure(_) if temporal == Temporal::Date => "a date range requires two dates",
        RangeOf::Measure(_) => "a measure range requires compatible units on both endpoints",
    }
}

pub(super) fn input_mismatch(context: &str, elem: &Elem, temporal: Temporal) -> String {
    let requirement = match elem {
        Elem::Boolean => "a boolean",
        Elem::Text => "text",
        Elem::Number => "a number",
        Elem::Measure(Meas::Ratio) => "a ratio",
        Elem::Measure(_) if temporal == Temporal::Date => "a date",
        Elem::Measure(_) if temporal == Temporal::Time => "a time",
        Elem::Measure(_) => "a compatible measure unit",
        Elem::Range(kind) => {
            return format!(
                "Invalid {context} because {}.",
                range_requirement(kind, temporal)
            );
        }
        Elem::Inst(_) | Elem::Row(_) => "a compatible instance",
    };
    format!("This {context} requires {requirement}.")
}

pub(super) fn temporal_type(elem: &Elem, time: bool, duration: bool) -> Temporal {
    if time {
        Temporal::Time
    } else if !duration && super::checks::calendar_input(elem) {
        Temporal::Date
    } else {
        Temporal::Plain
    }
}

// Infer a recursive read from an independent result branch, an operand
// whose type must match the result, or the operator's fixed result type.
// After emission the member itself must have exactly the inferred type.
fn recursive_type(
    g: &Graph,
    results: &[Option<Emitted>],
    root: usize,
) -> Result<(Elem, Temporal), Error> {
    let mut pending = vec![root];
    let mut seen = std::collections::BTreeSet::new();
    while let Some(i) = pending.pop() {
        if !seen.insert(i) {
            continue;
        }
        if let Some(value) = &results[i] {
            return Ok((clone_elem(&value.elem), value.temporal));
        }
        let o = &g.nodes[i];
        match o.form {
            Form::Name(m) | Form::Projection(m) => pending.push(g.roots[&m]),
            Form::Choose => pending.extend(o.parts.iter().step_by(2).rev()),
            Form::Additive(..) | Form::Primitive(Op::Add | Op::Sub) => {
                pending.extend(o.parts.iter().rev())
            }
            Form::Primitive(Op::Mul | Op::Div) => {
                // A numerical scale leaves the other operand's dimension
                // unchanged. Follow it through factored row totals.
                let number = |id: usize| {
                    matches!(
                        results[id].as_ref().map(|value| &value.elem),
                        Some(Elem::Number)
                    )
                };
                if number(o.parts[1]) {
                    pending.push(o.parts[0]);
                } else if matches!(o.form, Form::Primitive(Op::Mul)) && number(o.parts[0]) {
                    pending.push(o.parts[1]);
                }
            }
            Form::Given(m, Some(ref ty)) => {
                return Ok((
                    clone_elem(ty),
                    temporal_type(ty, g.times.contains(&m), g.durations.contains(&m)),
                ))
            }
            Form::Items(ref ty) => {
                return Ok((
                    clone_elem(ty),
                    temporal_type(ty, g.time_items.contains(&i), g.duration_items.contains(&i)),
                ))
            }
            Form::First | Form::Last | Form::Top | Form::Filter | Form::Sort(_) => {
                pending.push(o.parts[0])
            }
            Form::Append => pending.extend(&o.parts),
            Form::Map | Form::Sum | Form::Product => pending.push(o.parts[1]),
            Form::Primitive(Op::ToNumber | Op::TextLength) => {
                return Ok((Elem::Number, Temporal::Plain))
            }
            Form::All
            | Form::Any
            | Form::IsVeto
            | Form::Junction(_)
            | Form::Contains(_)
            | Form::WidthCheck(..)
            | Form::Compare(..)
            | Form::Primitive(Op::Lt | Op::Le | Op::Gt | Op::Ge | Op::Is | Op::Not) => {
                return Ok((Elem::Boolean, Temporal::Plain))
            }
            _ => {}
        }
    }
    Err(error(
        Code::UnresolvedDataType,
        &g.nodes[root].at,
        "Cannot determine the data type of this recursive property.",
    ))
}

impl Graph {
    pub(super) fn range_bounds(&mut self, at: &Span, range: usize) -> [usize; 2] {
        use crate::compiler::parsing::RangeBound::{Lower, Upper};
        [Lower, Upper].map(|bound| self.push(at, Form::Endpoint(bound), vec![range]))
    }

    pub(super) fn range_span(&mut self, at: &Span, range: usize) -> usize {
        let [lo, hi] = self.range_bounds(at, range);
        self.push(at, Form::Primitive(Op::Sub), vec![hi, lo])
    }

    fn calendar_amount(&self, item: &Emitted) -> bool {
        !item.list && item.temporal == Temporal::Plain && self.measures.is_calendar(&item.elem)
    }

    fn expand_ranges<'s, 'a>(
        &mut self,
        i: usize,
        get: impl Fn(usize) -> &'s Emitted,
        scopes: &mut Vec<Scope<'a>>,
        calendar_spec: &'a crate::compiler::parsing::LemmaSpec,
    ) -> Result<(), Error> {
        let (d, op, comparison) = match self.nodes[i].form {
            Form::Additive(d, op) => (d, op, false),
            Form::Compare(d, op) => (d, op, true),
            Form::Contains(d) => {
                let x = self.nodes[i].parts[0];
                let r = get(self.nodes[i].parts[1]);
                if get(x).is_date()
                    && !r.list
                    && r.temporal == Temporal::Time
                    && matches!(r.elem, Elem::Range(_))
                {
                    let at = self.nodes[i].at.clone();
                    self.nodes[i].parts[0] = self.push(&at, Form::AsTime(d), vec![x]);
                }
                return Ok(());
            }
            _ => return Ok(()),
        };
        let args = [self.nodes[i].parts[0], self.nodes[i].parts[1]];
        for (index, range) in args.into_iter().enumerate() {
            let item = get(range);
            let Elem::Range(kind) = &item.elem else {
                continue;
            };
            let at = self.nodes[i].at.clone();
            let other = args[1 - index];
            let scalar = get(other);
            if item.list || scalar.list {
                return Err(error(
                    Code::IncompatibleDataTypes,
                    &at,
                    "Expected a single value on each side of the operator.",
                ));
            }
            if !comparison
                && item.temporal == Temporal::Plain
                && scalar.temporal == Temporal::Plain
                && matches!(kind, RangeOf::Measure(_))
                && matches!(scalar.elem, Elem::Range(RangeOf::Measure(_)))
                && !crate::runtime::ir::syntax::same_elem(&item.elem, &scalar.elem)
            {
                return Err(error(
                    Code::IncompatibleUnits,
                    &at,
                    "Cannot apply arithmetic to ranges of unrelated measures.",
                ));
            }
            if scalar.temporal != Temporal::Plain && !matches!(scalar.elem, Elem::Range(_)) {
                return Err(error(Code::InvalidRange,
                    &at,
                    "A range span requires a duration or calendar period. The supplied value is a date or time.",
                ));
            }
            if matches!(scalar.elem, Elem::Number) && !matches!(kind, RangeOf::Number) {
                return Err(error(Code::IncompatibleUnits, &at,"Cannot apply a bare number to a measured range. Convert the span to a number in an explicit unit."));
            }
            if self.calendar_amount(scalar) {
                if item.temporal == Temporal::Time {
                    return Err(error(
                        Code::InvalidRange,
                        &at,
                        "a time range has a duration, not a calendar span",
                    ));
                }
                let calendar_range = matches!(kind, RangeOf::Measure(Meas::Dimension(v))
                    if matches!(v.as_slice(), [(m, 1)] if Some(*m) == self.measures.month));
                if !comparison && (item.temporal == Temporal::Date || calendar_range) {
                    let [lo, hi] = self.range_bounds(&at, range);
                    let end = self.push(&at, Form::Additive(d, op), vec![hi, other]);
                    if let Some(style) = self.formats.get(&range).cloned() {
                        self.formats.insert(i, style);
                    }
                    self.nodes[i].form = Form::Range;
                    self.nodes[i].parts = vec![lo, end];
                    return Ok(());
                }
                if comparison && item.temporal == Temporal::Date {
                    let span = super::calendar::Calendar::range_span(
                        self,
                        d,
                        i,
                        scopes,
                        calendar_spec,
                        range,
                    )?;
                    self.nodes[i].parts[index] = span;
                    continue;
                }
            }
            self.nodes[i].parts[index] = self.range_span(&at, range);
        }
        if comparison {
            self.nodes[i].form = Form::Primitive(op);
        }
        Ok(())
    }
}

// A projection after a choice or append must rank above the member in
// every possible receiver. Propagate definition sets along the typed edges
// before assigning ranks. Ordinary single-definition reads need no change.
fn widen_projections(
    g: &mut Graph,
    scopes: &[Scope],
    order: &Ordering,
    arguments: &BTreeMap<super::MemberId, Vec<usize>>,
) -> bool {
    let mut receivers = BTreeMap::<usize, Vec<usize>>::new();
    let mut changed = false;
    for &i in &order.nodes {
        let o = &mut g.nodes[i];
        let first = || o.parts[0];
        let defs = match &o.form {
            Form::Items(Elem::Inst(ds)) => ds.clone(),
            Form::Items(Elem::Row(d)) => vec![*d],
            Form::Application(d, ..) => vec![*d],
            Form::Name(m) => {
                let Some(ds) = receivers.get(&g.roots[m]) else {
                    continue;
                };
                ds.clone()
            }
            Form::Projection(_) | Form::Across(..) => {
                let (mut owners, label) = match &o.form {
                    Form::Projection((d, label)) => (vec![*d], *label),
                    Form::Across(ds, label) => (ds.clone(), *label),
                    _ => unreachable!("BUG: matched a projection"),
                };
                if let Some(ds) = receivers.get(&first()).filter(|ds| {
                    ds.len() > owners.len()
                        && owners.iter().all(|d| ds.contains(d))
                        // A label names the same member only within one spec.
                        && ds.iter().all(|&d| std::ptr::eq(scopes[d].spec, scopes[ds[0]].spec))
                        && ds.iter().all(|&d| g.roots.contains_key(&(d, label)))
                }) {
                    owners = ds.clone();
                    o.form = Form::Across(ds.clone(), label);
                    changed = true;
                }
                owners
                    .iter()
                    .filter_map(|&d| receivers.get(&g.roots[&(d, label)]))
                    .fold(Vec::new(), |set, ds| union_sets(&set, ds))
            }
            Form::Rows(m) => o
                .parts
                .iter()
                .chain(g.bindings.get(m))
                .chain(arguments.get(m).into_iter().flatten())
                .filter_map(|p| receivers.get(p))
                .fold(Vec::new(), |set, ds| union_sets(&set, ds)),
            Form::Choose | Form::Append => {
                let stride = if matches!(o.form, Form::Choose) { 2 } else { 1 };
                o.parts
                    .iter()
                    .step_by(stride)
                    .filter_map(|p| receivers.get(p))
                    .fold(Vec::new(), |set, ds| union_sets(&set, ds))
            }
            _ => {
                let source = match &o.form {
                    Form::First
                    | Form::Last
                    | Form::Top
                    | Form::Sort(_)
                    | Form::Find
                    | Form::Lookup
                    | Form::Filter
                    | Form::Index(..) => first(),
                    Form::Map => o.parts[1],
                    Form::AddedItems(_) => {
                        let ds = o
                            .parts
                            .iter()
                            .filter_map(|p| receivers.get(p))
                            .fold(Vec::new(), |set, ds| union_sets(&set, ds));
                        if !ds.is_empty() {
                            receivers.insert(i, ds);
                        }
                        continue;
                    }
                    Form::Binder(id, _) => *id,
                    Form::Argument(m) => g.bindings[m],
                    _ => continue,
                };
                let Some(ds) = receivers.get(&source) else {
                    continue;
                };
                ds.clone()
            }
        };
        if !defs.is_empty() {
            receivers.insert(i, defs);
        }
    }
    changed
}

fn emit_nodes<'s>(
    scopes: &mut Vec<Scope<'s>>,
    calendar_spec: &'s crate::compiler::parsing::LemmaSpec,
    resources: &crate::compiler::ResourceLimits,
    g: &mut Graph,
    exprs: &mut Exprs,
    a: &mut Annotations,
) -> Result<Vec<Option<Emitted>>, Error> {
    let mut ordering = order(g, scopes)?;
    Error::check_sources(std::mem::take(&mut g.unit_errors))?;
    let row_ports = g
        .row_assignments
        .values()
        .map(|&(port, _)| port)
        // Every use of a global reads the rows of its one shared input.
        .chain(
            scopes
                .iter()
                .enumerate()
                .filter(|(_, scope)| scope.global_alias.is_some())
                .flat_map(|(d, scope)| scope.rows.keys().map(move |&l| (d, l))),
        )
        .collect::<std::collections::BTreeSet<_>>();
    let mut arguments = BTreeMap::<_, Vec<usize>>::new();
    for &(member, arg) in &g.arguments {
        arguments.entry(member).or_default().push(arg);
    }
    // A wider receiver reads members that were not ordered before it. Their
    // own rows can widen the next projection.
    while widen_projections(g, scopes, &ordering, &arguments) {
        ordering = order(g, scopes)?;
    }
    let ranked = g.arguments.len();
    g.clock_offsets = g.clock_offsets(scopes, &ordering);
    if !g.clock_offsets.is_empty() {
        ordering = order(g, scopes)?;
    }
    g.selected_rows(scopes, &ordering);
    g.branch_units(scopes, &ordering);
    if !g.selected.is_empty() || g.unit_choices.values().any(|c| c.selects()) {
        ordering = order(g, scopes)?;
    }
    for &(member, arg) in &g.arguments[ranked..] {
        arguments.entry(member).or_default().push(arg);
    }
    let mut results: Vec<Option<Emitted>> = (0..g.nodes.len()).map(|_| None).collect();
    let mut clock_sources = BTreeMap::new();
    let mut binding_errors = Vec::new();
    let member_roots = g
        .roots
        .values()
        .copied()
        .collect::<std::collections::BTreeSet<_>>();
    // Keep unit eligibility fixed while the sizes and their dependencies
    // are emitted. Subsequent independent inputs can share one planner round.
    let mut sizes = g
        .measures
        .tables
        .values()
        .flatten()
        .map(|(_, u)| u.size)
        .collect::<std::collections::BTreeSet<_>>();
    let mut size_rank = 0;
    let mut group_ranks = BTreeMap::new();
    let mut calendar_widths = BTreeMap::new();
    let mut pending = ordering.nodes;
    pending.reverse();
    while let Some(i) = pending.pop() {
        if scopes.len() > resources.max_dag_specs || g.nodes.len() > resources.max_expression_count
        {
            return Err(error(
                Code::PlanningLimit,
                &g.nodes[i].at,
                "expanded program exceeds configured size limits",
            ));
        }
        let get = |j: usize| {
            results[j]
                .as_ref()
                .expect("BUG: dependency precedes its consumer")
        };
        let first = g.nodes.len();
        if let Form::WidthCheck(d, op) = g.nodes[i].form {
            let item = g.nodes[i].parts[0];
            let calendar = g.calendar_amount(get(g.nodes[i].parts[1]));
            if get(item).temporal == Temporal::Date
                && calendar_widths
                    .insert(item, calendar)
                    .is_some_and(|prior| prior != calendar)
            {
                return Err(error(
                    Code::InvalidRange,
                    &g.nodes[i].at,
                    "date range minimum and maximum cannot mix calendar periods and durations",
                ));
            }
            g.nodes[i].form = Form::Compare(d, op);
        }
        g.expand_ranges(i, get, scopes, calendar_spec)?;
        if let Form::Cast(d) = g.nodes[i].form {
            let value = g.nodes[i].parts[0];
            if let Elem::Range(kind) = &get(value).elem {
                let at = g.nodes[i].at.clone();
                if get(value).list || !matches!(kind, RangeOf::Measure(Meas::Dimension(_))) {
                    return Err(error(
                        Code::InvalidConversion,
                        &at,
                        "This range cannot be converted to a measure unit.",
                    ));
                }
                let span = if g.calendar_amount(get(g.nodes[i].parts[1]))
                    && get(value).temporal != Temporal::Plain
                {
                    if get(value).temporal != Temporal::Date {
                        return Err(error(
                            Code::InvalidConversion,
                            &at,
                            "A time range cannot be converted to a calendar unit.",
                        ));
                    }
                    super::calendar::Calendar::range_span(g, d, i, scopes, calendar_spec, value)?
                } else {
                    g.range_span(&at, value)
                };
                g.nodes[i].parts[0] = span;
            }
        }
        if matches!(g.nodes[i].form, Form::Required) {
            let at = g.nodes[i].at.clone();
            let field = g.nodes[i].parts[0];
            if get(field).list {
                let yes = g.push(&at, Form::Boolean(true), vec![]);
                g.nodes[i].form = Form::All;
                g.nodes[i].parts.push(yes);
            } else {
                let value = if matches!(get(field).elem, Elem::Range(_)) {
                    g.range_bounds(&at, field)[0]
                } else {
                    field
                };
                g.nodes[i].form = Form::Primitive(Op::Is);
                g.nodes[i].parts = vec![value, value];
            }
        }
        if let Form::Primitive(op @ (Op::ToNumber | Op::ToRatio)) = g.nodes[i].form {
            let range = g.nodes[i].parts[0];
            if let Elem::Range(kind) = &get(range).elem {
                let at = g.nodes[i].at.clone();
                if get(range).list {
                    return Err(error(Code::InvalidRange, &at, "Expected a single range."));
                }
                match (kind, op) {
                    (RangeOf::Measure(Meas::Ratio), _) | (RangeOf::Number, Op::ToNumber) => {
                        g.nodes[i].parts[0] = g.range_span(&at, range);
                    }
                    (_, Op::ToNumber) => {
                        return Err(error(Code::InvalidConversion,
                            &at,
                            "Cannot use 'as number' on a measure range, date range or time range without an explicit unit",
                        ))
                    }
                    _ => return Err(error(Code::InvalidConversion, &at, "This range cannot be converted to a ratio.")),
                }
            }
        }
        if g.nodes.len() != first {
            results.resize_with(g.nodes.len(), || None);
            pending.push(i);
            pending.extend((first..g.nodes.len()).rev());
            continue;
        }
        if let Form::Calendar(d, kind, unit) = g.nodes[i].form {
            if !g.nodes[i].parts.iter().all(|&p| get(p).is_date()) {
                return Err(error(
                    Code::IncompatibleDataTypes,
                    &g.nodes[i].at,
                    "calendar membership requires dates",
                ));
            }
            let first = g.nodes.len();
            super::calendar::Calendar::new(g, d, i, scopes, calendar_spec)?
                .membership(i, kind, unit);
            results.resize_with(g.nodes.len(), || None);
            pending.push(i);
            pending.extend((first..g.nodes.len()).rev());
            continue;
        }
        if let Form::AsTime(d) = g.nodes[i].form {
            let input = g.nodes[i].parts[0];
            let value = get(input);
            let at = g.nodes[i].at.clone();
            if value.list
                || !super::units::date_type(&value.elem)
                || value.temporal == Temporal::Plain
            {
                return Err(error(
                    Code::InvalidConversion,
                    &at,
                    "as time requires a date or time",
                ));
            }
            clock_sources.insert(i, input);
            if value.temporal == Temporal::Date {
                let first = g.nodes.len();
                let unit = g.duration_unit(d, &at, 1);
                let count = g.push(&at, Form::DateCount, vec![input, unit]);
                let day = g.push(
                    &at,
                    Form::Number(crate::runtime::math::rationals::from_i64(86_400_000_000)),
                    vec![],
                );
                // Time literals are signed distances from UTC midnight of
                // the local day. Take the remainder in the local calendar.
                let offset = g.clock_offsets.get(&input).copied().map(|seconds| {
                    let scale = g.push(
                        &at,
                        Form::Number(crate::runtime::math::rationals::from_i64(1_000_000)),
                        vec![],
                    );
                    g.push(&at, Form::Primitive(Op::Mul), vec![seconds, scale])
                });
                let local = offset.map_or(count, |delta| {
                    g.push(&at, Form::Primitive(Op::Add), vec![count, delta])
                });
                let rest = g.push(&at, Form::Primitive(Op::Mod), vec![local, day]);
                let rest = offset.map_or(rest, |delta| {
                    g.push(&at, Form::Primitive(Op::Sub), vec![rest, delta])
                });
                g.nodes[i].form = Form::Time;
                g.nodes[i].parts = vec![rest, unit];
                results.resize_with(g.nodes.len(), || None);
                pending.push(i);
                pending.extend((first..g.nodes.len()).rev());
                continue;
            }
        }
        if let Form::Additive(d, op) = g.nodes[i].form {
            let args = &g.nodes[i].parts;
            if matches!(op, Op::Add)
                && get(args[0]).temporal == Temporal::Plain
                && get(args[1]).temporal != Temporal::Plain
            {
                g.nodes[i].parts.swap(0, 1);
            }
            let args = &g.nodes[i].parts;
            let right = get(args[1]);
            let calendar = g.calendar_amount(right);
            if get(args[0]).temporal != Temporal::Plain
                && right.temporal == Temporal::Plain
                && !right.list
                && (calendar || super::units::date_type(&right.elem))
            {
                let first = g.nodes.len();
                if calendar {
                    if !get(args[0]).is_date() {
                        return Err(error(
                            Code::IncompatibleDataTypes,
                            &g.nodes[i].at,
                            "calendar shifts require dates",
                        ));
                    }
                    super::calendar::Calendar::new(g, d, i, scopes, calendar_spec)?.shift(i, op)
                } else {
                    g.guard_shift(i, d, op, get(args[0]).temporal == Temporal::Time);
                }
                results.resize_with(g.nodes.len(), || None);
                pending.push(i);
                pending.extend((first..g.nodes.len()).rev());
                continue;
            }
            g.nodes[i].form = Form::Primitive(op);
        }
        let o = &g.nodes[i];
        let mut parts: Vec<_> = o.parts.iter().map(|&p| get(p).ann).collect();
        let children: Vec<_> = o.parts.iter().map(|&p| get(p).expr).collect();
        let mut inferred = None;
        let (node, mut elem) = if let Some(&root) = ordering.recursive.get(&i) {
            let Form::Projection((d, label)) = o.form else {
                unreachable!("BUG: a recursive read is a projection")
            };
            if get(o.parts[0]).list || !matches!(get(o.parts[0]).elem, Elem::Row(row) if row == d) {
                return Err(Error::cycle(vec![o.at.clone(), g.nodes[root].at.clone()]));
            }
            let (elem, temporal) = recursive_type(g, &results, root)?;
            inferred = Some(temporal);
            (
                Node::Project(children[0], label, vec![d], Ty::Elem(clone_elem(&elem))),
                elem,
            )
        } else {
            Emission {
                scopes,
                g,
                exprs,
                a,
                results: &results,
            }
            .node(i, children)?
        };
        if matches!(o.form, Form::Cast(_)) && matches!(node, Node::Choose(..)) {
            parts.truncate(1);
        }
        let temporal = match o.form {
            Form::Across(ref ds, l) => get(g.roots[&(ds[0], l)]).temporal,
            Form::Date | Form::DateViolation => Temporal::Date,
            Form::Time | Form::AsTime(_) => Temporal::Time,
            Form::Shift(_) | Form::Range | Form::Endpoint(_) => get(o.parts[0]).temporal,
            Form::Violation(_, raw) => get(raw).temporal,
            Form::Given(_, None) => get(o.parts[0]).temporal,
            Form::Given(m, Some(_)) => {
                temporal_type(&elem, g.times.contains(&m), g.durations.contains(&m))
            }
            Form::Items(_) => temporal_type(
                &elem,
                g.time_items.contains(&i),
                g.duration_items.contains(&i),
            ),
            Form::Binder(operand, _) | Form::AddedItems(operand) => get(operand).temporal,
            Form::Map => get(o.parts[1]).temporal,
            Form::Find
            | Form::First
            | Form::Last
            | Form::Filter
            | Form::Sort(_)
            | Form::Top
            | Form::Rows(_)
            | Form::Append => get(o.parts[0]).temporal,
            Form::Name(m) | Form::Projection(m) => {
                inferred.unwrap_or_else(|| get(g.roots[&m]).temporal)
            }
            Form::Argument(m) => get(g.bindings[&m]).temporal,
            Form::Choose => get(o.parts[0]).temporal,
            _ => Temporal::Plain,
        };
        let list = match o.form {
            Form::Across(ref ds, l) => get(g.roots[&(ds[0], l)]).list,
            Form::Argument(m) => get(g.bindings[&m]).list,
            Form::Violation(_, raw) => get(raw).list,
            Form::Choose => get(o.parts[0]).list,
            Form::Append
            | Form::Rows(..)
            | Form::AddedItems(_)
            | Form::Items(_)
            | Form::Map
            | Form::Filter
            | Form::Sort(_)
            | Form::Top => true,
            Form::Name(m) | Form::Projection(m) => inferred.is_none() && get(g.roots[&m]).list,
            _ => false,
        };
        let mut argument_rank = 0;
        if let Form::Rows(member) | Form::Given(member, _) | Form::Argument(member) = o.form {
            for &arg in g
                .bindings
                .get(&member)
                .into_iter()
                .chain(arguments.get(&member).into_iter().flatten())
            {
                let value = get(arg);
                argument_rank = argument_rank.max(a.nodes[value.ann].rank);
                // An inherited list can contain instances of the source or
                // of the receiving declaration. Keep the public input precise.
                if let (Form::Rows(_), Elem::Inst(left), Elem::Inst(right)) =
                    (&o.form, &mut elem, &value.elem)
                {
                    let first = &scopes[left[0]];
                    if row_ports.contains(&member)
                        && right.iter().all(|&r| {
                            std::ptr::eq(scopes[r].spec, first.spec)
                                && scopes[r].fields == first.fields
                        })
                    {
                        *left = union_sets(left, right);
                    }
                }
                let compatible = if matches!(o.form, Form::Argument(_)) {
                    crate::runtime::ir::syntax::same_elem(&value.elem, &elem)
                } else {
                    elem_sub(&value.elem, &elem)
                };
                if value.list != list || value.temporal != temporal || !compatible {
                    let message = if matches!(o.form, Form::Argument(_)) {
                        "Arguments must have compatible data types across applications.".to_owned()
                    } else if list {
                        "The supplied list has an incompatible data type.".to_owned()
                    } else {
                        input_mismatch("binding", &elem, temporal)
                    };
                    binding_errors.push(error(Code::InvalidBinding, &g.nodes[arg].at, message));
                }
            }
        }

        let ann = a.nodes.len();
        let rank = 2 * ann + 2;
        let (rank, layer) = if (!ordering.recursive.is_empty() || !g.row_wiring.is_empty())
            && i < ordering.groups.len()
        {
            let first = *group_ranks.entry(ordering.groups[i]).or_insert(ann);
            (2 * first + 2, ann - first)
        } else if ordering.recursive.is_empty() {
            // The planner computes a fixed point per distinct member rank. Plain
            // operands and local names only need a lower layer at the same rank.
            let mut below = parts.iter().copied();
            let at = |id: usize| (a.nodes[id].rank, a.nodes[id].layer);
            match (&node, &o.form) {
                (Node::Name(_), Form::Name(member)) => {
                    let (r, l) = at(get(g.roots[member]).ann);
                    (r, l + 1)
                }
                // Applications require strict descent only into arguments
                // bound to this member. A fallback is another strict edge.
                (Node::Given(..), _) if sizes.is_empty() => {
                    let fallback = below.next().map_or(0, |id| at(id).0);
                    (argument_rank.max(fallback).max(size_rank) + 2, 0)
                }
                (Node::Unit(_), _) if sizes.is_empty() => {
                    let operand = below.map(|id| at(id).0).max().unwrap_or(0);
                    (operand.max(size_rank) + 2, 0)
                }
                (Node::Project(_, label, targets, _), Form::Projection(_) | Form::Across(..)) => {
                    let target = targets
                        .iter()
                        .map(|&d| at(get(g.roots[&(d, *label)]).ann).0)
                        .max()
                        .unwrap_or(0);
                    (target.max(at(parts[0]).0) + 2, 0)
                }
                (Node::Binder(_), Form::Binder(operand, _)) => at(get(*operand).ann),
                (
                    Node::Index(_) | Node::Unique(_),
                    Form::Index(d, fields) | Form::Unique(d, fields),
                ) if !g.row_versions.contains_key(d) => {
                    let key = fields
                        .iter()
                        .map(|&l| at(get(g.roots[&(*d, l)]).ann).0)
                        .max()
                        .unwrap_or(0);
                    (key.max(at(parts[0]).0) + 2, 0)
                }
                (
                    Node::Given(..)
                    | Node::Unit(..)
                    | Node::Unique(_)
                    | Node::Index(_)
                    | Node::Project(..)
                    | Node::Binder(_)
                    | Node::Name(_),
                    _,
                ) => (rank, 0),
                _ => below.map(at).max().map_or((2, 0), |(r, l)| (r, l + 1)),
            }
        } else {
            (rank, 0)
        };
        a.nodes.push(AnnNode { rank, parts, layer });
        // Only a given member can expose a row type. Row-valued rule
        // results are ordinary instances to every reader of that rule.
        let elem = match elem {
            Elem::Row(d) if !matches!(o.form, Form::Rows(_)) && member_roots.contains(&i) => {
                Elem::Inst(vec![d])
            }
            elem => elem,
        };
        let compatible = |j: usize| {
            results[j].as_ref().is_some_and(|other| {
                other.temporal == temporal
                    && crate::runtime::ir::syntax::same_elem(&other.elem, &elem)
            })
        };
        let mut format_input = None;
        if let Some(&source) = clock_sources.get(&i) {
            format_input = get(source).format_input.clone();
            let style = match g.formats.get(&source).map(AsRef::as_ref) {
                Some(super::Format::Date(_, Some(zone))) => {
                    Some(super::Format::Time(Some(zone.clone())))
                }
                Some(style @ super::Format::Time(Some(_))) => Some(style.clone()),
                _ => None,
            };
            if let Some(style) = style {
                g.formats.insert(i, style.into());
            }
        } else if !g.formats.contains_key(&i) {
            if !list && matches!(elem, Elem::Measure(_)) {
                format_input = g.format_input(
                    scopes,
                    i,
                    |j| results[j].as_ref()?.format_input.clone(),
                    compatible,
                );
            }
            if !g.formats.is_empty() {
                if let Some(style) = g.inherited_format(scopes, i, compatible) {
                    g.formats.insert(i, style);
                }
            }
        }
        if sizes.remove(&i) {
            size_rank = size_rank.max(rank);
        }
        results[i] = Some(Emitted {
            format_input,
            expr: exprs.intern(node),
            ann,
            elem,
            list,
            temporal,
        });
    }
    for (&(d, list), bindings) in &g.row_wiring {
        let row = g.request_row(scopes, (d, list));
        for &(target, source) in bindings {
            let member = results[g.roots[&(row, target)]]
                .as_ref()
                .expect("BUG: emitted recursive input");
            let id = g.roots[&(d, source)];
            let value = results[id].as_ref().expect("BUG: emitted owner argument");
            if value.list != member.list
                || value.temporal != member.temporal
                || !crate::runtime::ir::syntax::same_elem(&value.elem, &member.elem)
            {
                let name = scopes[row]
                    .spec
                    .data
                    .get(target)
                    .map(|d| d.reference.name.as_str())
                    .unwrap_or_else(|| g.extra[&row][&target].as_str());
                binding_errors.push(error(
                    Code::InvalidBinding,
                    &g.nodes[id].at,
                    input_mismatch(
                        &format!("binding for {name}"),
                        &member.elem,
                        member.temporal,
                    ),
                ));
            }
        }
    }
    Error::check_sources(binding_errors)?;
    for (i, root) in ordering.recursive {
        let Some(read) = &results[i] else { continue };
        let member = results[root]
            .as_ref()
            .expect("BUG: recursive member emitted");
        if member.list
            || member.temporal != read.temporal
            || !crate::runtime::ir::syntax::same_elem(&member.elem, &read.elem)
        {
            return Err(error(
                Code::IncompatibleDataTypes,
                &g.nodes[i].at,
                "The recursive reference has a different data type from the property.",
            ));
        }
    }
    Ok(results)
}

struct CalendarCaller<'a> {
    definition: usize,
    subject: &'a str,
    sites: &'a mut BTreeMap<String, (usize, String)>,
}

struct Emission<'a> {
    scopes: &'a [Scope<'a>],
    g: &'a Graph,
    exprs: &'a mut Exprs,
    a: &'a Annotations,
    results: &'a [Option<Emitted>],
}

impl Emission<'_> {
    fn get(&self, j: usize) -> &Emitted {
        self.results[j]
            .as_ref()
            .expect("BUG: dependency precedes its consumer")
    }
    /// Whether rows of the same spec have the same key fields. A list with rows
    /// of several specs has no key.
    fn one_key(&self, definitions: &[usize]) -> bool {
        definitions.iter().all(|&d| {
            let first = definitions
                .iter()
                .find(|&&other| std::ptr::eq(self.scopes[other].spec, self.scopes[d].spec))
                .expect("BUG: a set holds its own definition");
            self.scopes[d].fields == self.scopes[*first].fields
        })
    }

    fn date_difference(&self, i: usize) -> bool {
        let o = &self.g.nodes[i];
        matches!(o.form, Form::Primitive(Op::Sub)) && o.parts.iter().all(|&p| self.get(p).is_date())
    }

    fn operand_error(&self, i: usize, op: Op) -> Error {
        use crate::compiler::parsing::{
            ArithmeticComputation as Arithmetic, PrimitiveKind as Kind,
        };
        let o = &self.g.nodes[i];
        let [left, right] = o.parts.as_slice() else {
            if let [operand] = o.parts.as_slice() {
                let actual = self.get(*operand).type_name();
                match op {
                    Op::Not => {
                        return error(
                            Code::IncompatibleDataTypes,
                            &o.at,
                            format!("not requires a boolean operand, got {actual}"),
                        )
                    }
                    Op::Sqrt => {
                        return error(
                            Code::IncompatibleDataTypes,
                            &o.at,
                            format!("sqrt requires a number, got {actual}"),
                        )
                    }
                    _ => (),
                }
            }
            return error(
                Code::IncompatibleDataTypes,
                &o.at,
                match op {
                    Op::Sqrt => "sqrt requires a number",
                    Op::ToRatio | Op::ToNumber => "Expected a number or ratio.",
                    _ => "incompatible operand",
                },
            );
        };
        let describe = |p: usize| {
            let item = self.get(p);
            if self.date_difference(p) {
                use crate::compiler::parsing::RangeBound::{Lower, Upper};
                let args = &self.g.nodes[p].parts;
                let hi = &self.g.nodes[args[0]];
                let lo = &self.g.nodes[args[1]];
                if matches!(hi.form, Form::Endpoint(Upper))
                    && matches!(lo.form, Form::Endpoint(Lower))
                    && hi.parts == lo.parts
                {
                    return String::from("a date range span");
                }
                return String::from("a duration between dates");
            }
            if item.list || matches!(item.elem, Elem::Measure(Meas::Dimension(_))) {
                if let Form::Name((d, label)) | Form::Projection((d, label)) = self.g.nodes[p].form
                {
                    if let Some(data) = self.scopes[d].spec.data.get(label) {
                        return data.reference.name.clone();
                    }
                }
            }
            item.type_name()
        };
        let a = self.get(*left);
        let b = self.get(*right);
        let kinds = (a.primitive_kind(), b.primitive_kind());
        let amounts = matches!(kinds, (Some(Kind::Measure), Some(Kind::Measure)));
        let operator = match op {
            Op::Round | Op::Floor | Op::Ceil => {
                let reason = if amounts {
                    " of a different dimension"
                } else {
                    ""
                };
                return error(
                    Code::InvalidRounding,
                    &o.at,
                    format!(
                        "Cannot round {} to a step of {}{reason}.",
                        describe(*left),
                        describe(*right)
                    ),
                );
            }
            Op::Add => Arithmetic::Add,
            Op::Sub => Arithmetic::Subtract,
            Op::Mul => Arithmetic::Multiply,
            Op::Div => Arithmetic::Divide,
            Op::Mod => Arithmetic::Modulo,
            Op::Pow => Arithmetic::Power,
            Op::Is | Op::Gt | Op::Ge | Op::Lt | Op::Le => {
                let reason = if amounts { "unrelated measures " } else { "" };
                return error(
                    Code::IncompatibleDataTypes,
                    &o.at,
                    format!(
                        "Cannot compare {reason}{} and {}.",
                        describe(*left),
                        describe(*right)
                    ),
                );
            }
            _ => return error(Code::IncompatibleDataTypes, &o.at, "incompatible operands"),
        };
        for item in [a, b] {
            if let Elem::Inst(defs) = &item.elem {
                if !item.list {
                    let names = defs
                        .iter()
                        .map(|&d| self.scopes[d].spec.name.as_str())
                        .collect::<Vec<_>>()
                        .join(", ");
                    return error(
                        Code::IncompatibleDataTypes,
                        &o.at,
                        format!("spec instance is not a value here (got {names})"),
                    );
                }
            }
        }
        let left = describe(*left);
        let right = describe(*right);
        let operands = format!("{left} and {right}");
        if amounts && matches!(op, Op::Add | Op::Sub) {
            let verb = if matches!(op, Op::Add) {
                "add"
            } else {
                "subtract"
            };
            let note = if [a, b].iter().any(|item| self.g.calendar_amount(item))
                && [a, b]
                    .iter()
                    .any(|item| super::units::date_type(&item.elem))
            {
                " Combining duration and calendar amounts requires a reference date."
            } else {
                ""
            };
            return error(
                Code::IncompatibleUnits,
                &o.at,
                format!("Cannot {verb} unrelated measures: {operands}.{note}"),
            );
        }
        let advice = match op {
            Op::Add | Op::Sub
                if matches!(
                    kinds,
                    (Some(Kind::Ratio), Some(Kind::Number | Kind::Measure))
                        | (Some(Kind::Number | Kind::Measure), Some(Kind::Ratio))
                ) =>
            {
                Some("To apply a ratio, scale explicitly with multiplication.")
            }
            Op::Mod => Some("Both modulo operands must be numbers."),
            Op::Pow if matches!(a.elem, Elem::Measure(Meas::Dimension(_))) => {
                Some("A measure requires an integer literal exponent.")
            }
            Op::Pow => Some("A scalar power requires a number or ratio for each operand."),
            _ => None,
        };
        let mut issue = crate::Diagnostic::at_source(
            Code::IncompatibleOperands {
                operator: operator.to_string(),
                left,
                right,
            },
            o.at.clone(),
            format!("Cannot apply '{operator}' to {operands}."),
        );
        issue.help = advice.map(str::to_owned);
        issue.into()
    }

    fn node(&self, i: usize, children: Vec<usize>) -> Result<(Node, Elem), Error> {
        let g = self.g;
        let o = &g.nodes[i];
        let get = |j| self.get(j);
        let (node, elem) = match &o.form {
            Form::Required
            | Form::Calendar(..)
            | Form::Additive(..)
            | Form::WidthCheck(..)
            | Form::Compare(..) => {
                unreachable!("BUG: unresolved arithmetic")
            }
            Form::AsTime(_) => (
                Node::Choose(children[0], vec![], Ty::Elem(duration())),
                duration(),
            ),
            Form::Shift(op) => (Node::Prim(*op, children), duration()),
            Form::DateCount => (Node::Prim(Op::Div, children), Elem::Number),
            Form::Date | Form::Time => (Node::Prim(Op::Mul, children), duration()),
            Form::DateViolation => (
                Node::Violate(crate::runtime::goal::VETO, children, Ty::Elem(duration())),
                duration(),
            ),
            Form::IsVeto => (Node::IsVeto(children[0]), Elem::Boolean),
            Form::BooleanViolation(goal) => (
                Node::Violate(*goal, children, Ty::Elem(Elem::Boolean)),
                Elem::Boolean,
            ),
            Form::Violation(goal, raw) => {
                let arg = get(*raw);
                (
                    Node::Violate(*goal, children, arg.ty()),
                    clone_elem(&arg.elem),
                )
            }
            Form::SelfInstance(d) => (Node::SelfInstance, Elem::Inst(vec![*d])),
            Form::Compound(m, fs) => (
                Node::Unit(
                    fs.iter()
                        .zip(children)
                        .map(|((u, exponent), instance)| Factor {
                            instance,
                            measure: u.measure,
                            unit: u.label,
                            exponent: *exponent,
                        })
                        .collect(),
                ),
                g.measures.element(*m),
            ),
            Form::NamedUnit(u) => (
                Node::Unit(vec![Factor {
                    instance: children[0],
                    measure: u.measure,
                    unit: u.label,
                    exponent: 1,
                }]),
                g.measures.element(u.measure),
            ),
            Form::CastReadsUnit(cast) => (
                Node::Boolean(self.a.nodes[get(*cast).ann].parts.len() >= 2),
                Elem::Boolean,
            ),
            Form::Cast(_) => {
                let x = get(o.parts[0]);
                let unit = get(o.parts[1]);
                if x.temporal != Temporal::Plain || x.list {
                    return Err(error(
                        Code::IncompatibleDataTypes,
                        &o.at,
                        "Expected a number or an amount.",
                    ));
                }
                let node = if matches!(x.elem, Elem::Number) {
                    Node::Prim(Op::Mul, children)
                } else if crate::runtime::ir::syntax::same_elem(&x.elem, &unit.elem) {
                    Node::Choose(children[0], vec![], x.ty())
                } else {
                    let (source, cast) = &g.cast_sources[&i];
                    let written =
                        crate::compiler::parsing::display_expression(&source.table, *cast);
                    return Err(error(Code::IncompatibleUnits,
                        &o.at,
                        format!("Cannot convert '{written}': units belong to different measure families with incompatible unit dimensions"),
                    ));
                };
                (node, clone_elem(&unit.elem))
            }
            Form::Unit(u) => (
                Node::Unit(vec![Factor {
                    instance: children[0],
                    measure: 0,
                    unit: *u,
                    exponent: 1,
                }]),
                duration(),
            ),
            Form::Range => {
                let left = get(o.parts[0]);
                let right = get(o.parts[1]);
                if left.list
                    || right.list
                    || left.temporal != right.temporal
                    || !crate::runtime::ir::syntax::same_elem(&left.elem, &right.elem)
                {
                    let message = if matches!(left.elem, Elem::Measure(Meas::Ratio))
                        || matches!(right.elem, Elem::Measure(Meas::Ratio))
                    {
                        range_requirement(&RangeOf::Measure(Meas::Ratio), Temporal::Plain)
                    } else if left.temporal != right.temporal {
                        "incompatible range endpoints: dates, times and durations are distinct"
                    } else {
                        "incompatible range endpoints: use two numbers or two compatible measure units"
                    };
                    return Err(error(Code::InvalidRange, &o.at, message));
                }
                if left.temporal == Temporal::Time {
                    let offset = |id: &usize| match g.formats.get(id)?.as_ref() {
                        super::display::Format::Time(zone) => Some(zone.as_ref()),
                        _ => None,
                    };
                    if let (Some(a), Some(b)) = (offset(&o.parts[0]), offset(&o.parts[1])) {
                        check_time_offsets(&o.at, a, b)?;
                    }
                }
                let kind = match &left.elem {
                    Elem::Number => RangeOf::Number,
                    Elem::Measure(m) => {
                        RangeOf::Measure(crate::runtime::plan::types::clone_meas(m))
                    }
                    _ => {
                        return Err(error(
                            Code::InvalidRange,
                            &o.at,
                            "range endpoints must be numbers, ratios, measures, dates or times",
                        ))
                    }
                };
                (Node::Range(children[0], children[1]), Elem::Range(kind))
            }
            Form::Endpoint(bound) => {
                let Emitted {
                    elem: Elem::Range(kind),
                    list: false,
                    ..
                } = get(o.parts[0])
                else {
                    return Err(error(
                        Code::InvalidRange,
                        &o.at,
                        format!("{bound} requires a range"),
                    ));
                };
                (
                    match bound {
                        crate::compiler::parsing::RangeBound::Lower => Node::Lower(children[0]),
                        crate::compiler::parsing::RangeBound::Upper => Node::Upper(children[0]),
                    },
                    crate::runtime::plan::types::range_elem(kind),
                )
            }
            Form::Contains(_) => {
                let x = get(o.parts[0]);
                let compatible = match get(o.parts[1]).elem {
                    Elem::Range(RangeOf::Number) => matches!(x.elem, Elem::Number),
                    Elem::Range(RangeOf::Measure(ref m)) => {
                        matches!(&x.elem,Elem::Measure(a) if crate::runtime::ir::syntax::same_meas(a,m))
                            && x.temporal == get(o.parts[1]).temporal
                    }
                    _ => {
                        return Err(error(
                            Code::InvalidRange,
                            &o.at,
                            "Right side of 'in' must be a range",
                        ))
                    }
                };
                if x.list || get(o.parts[1]).list || !compatible {
                    return Err(error(
                        Code::InvalidRange,
                        &o.at,
                        "value does not match the range",
                    ));
                }
                (Node::Member(children[0], children[1]), Elem::Boolean)
            }
            Form::Append => {
                let left = get(o.parts[0]);
                if left.temporal != get(o.parts[1]).temporal {
                    return Err(error(
                        Code::IncompatibleDataTypes,
                        &o.at,
                        "list items must agree on date or duration",
                    ));
                }
                let right = get(o.parts[1]);
                let elem = match (
                    inst_defs(clone_elem(&left.elem)),
                    inst_defs(clone_elem(&right.elem)),
                ) {
                    (Some(a), Some(b)) if a.as_slice() != b.as_slice() => {
                        let definitions = union_sets(a.as_slice(), b.as_slice());
                        Elem::Inst(definitions)
                    }
                    _ => clone_elem(&left.elem),
                };
                (Node::Append(children[0], children[1]), elem)
            }
            Form::Map => {
                let body = get(o.parts[1]);
                if !get(o.parts[0]).list || body.list {
                    return Err(error(
                        Code::InvalidList,
                        &o.at,
                        "map requires a list and a scalar body",
                    ));
                }
                (Node::Map(children[0], children[1]), clone_elem(&body.elem))
            }
            Form::Argument(m) => {
                let arg = get(g.bindings[m]);
                (Node::Given(m.1, None), clone_elem(&arg.elem))
            }
            Form::Items(_) | Form::AddedItems(_) => {
                let added;
                let ty = match &o.form {
                    Form::Items(ty) => ty,
                    Form::AddedItems(id) if get(*id).list => {
                        // Instances that a list receives keep their own specs.
                        added = inst_defs(clone_elem(&get(*id).elem)).and_then(|_| {
                            let mut parts =
                                o.parts.iter().map(|&p| inst_defs(clone_elem(&get(p).elem)));
                            let first = parts.next()??;
                            parts
                                .try_fold(first.as_slice().to_vec(), |all, part| {
                                    Some(union_sets(&all, part?.as_slice()))
                                })
                                .map(Elem::Inst)
                        });
                        added.as_ref().unwrap_or(&get(*id).elem)
                    }
                    Form::AddedItems(_) => {
                        return Err(error(Code::InvalidList, &o.at, "with requires a list"))
                    }
                    _ => unreachable!("BUG: list items"),
                };
                if o.parts.iter().any(|&p| {
                    get(p).list
                        || get(p).temporal
                            != match o.form {
                                Form::AddedItems(id) => get(id).temporal,
                                _ => temporal_type(
                                    ty,
                                    g.time_items.contains(&i),
                                    g.duration_items.contains(&i),
                                ),
                            }
                        || !elem_sub(&get(p).elem, ty)
                }) {
                    return Err(error(
                        Code::IncompatibleDataTypes,
                        &o.at,
                        "list item has the wrong data type",
                    ));
                }
                (Node::List(children, clone_elem(ty)), clone_elem(ty))
            }
            Form::Rows(member) => {
                let fallback = get(o.parts[0]);
                (
                    Node::Given(member.1, Some(children[0])),
                    clone_elem(&fallback.elem),
                )
            }
            Form::Binder(operand, depth) => {
                let list = get(*operand);
                if !list.list {
                    return Err(error(
                        Code::InvalidList,
                        &g.nodes[*operand].at,
                        "Expected a list operand.",
                    ));
                }
                (Node::Binder(*depth), clone_elem(&list.elem))
            }
            Form::Unique(..) => (Node::Unique(children[0]), Elem::Boolean),
            Form::Index(..) => {
                let Ty::List(elem) = callee(&get(o.parts[0]).ty()) else {
                    return Err(error(
                        Code::InvalidList,
                        &o.at,
                        "Only a list can be indexed.",
                    ));
                };
                (Node::Index(children[0]), elem)
            }
            Form::Lookup => {
                let table = match g.nodes[o.parts[0]].form {
                    Form::Name(m) => g.roots[&m],
                    _ => o.parts[0],
                };
                let Form::Index(d, fields) = &g.nodes[table].form else {
                    unreachable!("BUG: lookup requires an index")
                };
                for (&field, &arg) in fields.iter().zip(&o.parts[1..]) {
                    let key = get(g.roots[&(*d, field)]);
                    let part = key_part_of(&key.elem).ok_or_else(|| {
                        error(
                            Code::InvalidListKey,
                            &o.at,
                            "This field cannot serve as a list key.",
                        )
                    })?;
                    let actual = get(arg);
                    if actual.list
                        || actual.temporal != key.temporal
                        || !elem_sub(&actual.elem, &key_part_elem(&part))
                    {
                        return Err(error(
                            Code::InvalidListKey,
                            &g.nodes[arg].at,
                            "The find argument and the key must have the same data type.",
                        ));
                    }
                }
                (
                    Node::Lookup(children[0], children[1..].to_vec()),
                    clone_elem(&get(o.parts[0]).elem),
                )
            }
            Form::Find
            | Form::First
            | Form::Last
            | Form::Sum
            | Form::Product
            | Form::Any
            | Form::All
            | Form::Top
            | Form::Sort(_)
            | Form::Filter => {
                let list = get(o.parts[0]);
                if !list.list {
                    return Err(error(Code::InvalidList, &o.at, "Expected a list."));
                }
                let operand = children[0];
                let item = || clone_elem(&list.elem);
                match o.form {
                    Form::First => (Node::First(operand), item()),
                    Form::Last => (Node::Last(operand), item()),
                    _ => {
                        let body = get(o.parts[1]);
                        if body.list {
                            return Err(error(
                                Code::InvalidList,
                                &o.at,
                                "The expression must give one value per row.",
                            ));
                        }
                        let arg = children[1];
                        match (&o.form, &body.elem) {
                            (Form::Sum, Elem::Number | Elem::Measure(_))
                                if body.temporal == Temporal::Plain =>
                            {
                                (
                                    Node::Sum(operand, arg, clone_elem(&body.elem)),
                                    clone_elem(&body.elem),
                                )
                            }
                            (Form::Product, Elem::Number | Elem::Measure(Meas::Ratio)) => {
                                (Node::Product(operand, arg), clone_elem(&body.elem))
                            }
                            (Form::Top, Elem::Number) => (Node::Top(operand, arg), item()),
                            (Form::Find, Elem::Boolean) => (Node::Find(operand, arg), item()),
                            (Form::Filter, Elem::Boolean) => (Node::Filter(operand, arg), item()),
                            (Form::Any, Elem::Boolean) => (Node::Any(operand, arg), Elem::Boolean),
                            (Form::All, Elem::Boolean) => (Node::All(operand, arg), Elem::Boolean),
                            (Form::Sort(desc), elem) if !matches!(elem, Elem::Inst(_)) => (
                                Node::Sort(
                                    operand,
                                    arg,
                                    if *desc {
                                        Direction::Desc
                                    } else {
                                        Direction::Asc
                                    },
                                ),
                                item(),
                            ),
                            _ => {
                                return Err(error(
                                    Code::InvalidList,
                                    &o.at,
                                    "incompatible row expression",
                                ))
                            }
                        }
                    }
                }
            }
            Form::Boolean(v) => (Node::Boolean(*v), Elem::Boolean),
            Form::Text(s) => (Node::Text(s.clone()), Elem::Text),
            Form::Across(ds, label) => {
                let first = get(g.roots[&(ds[0], *label)]);
                let mut elem = clone_elem(&first.elem);
                // Sources with the same declaration can hold different
                // definitions of their nested rows.
                for &d in &ds[1..] {
                    let other = &get(g.roots[&(d, *label)]).elem;
                    if let (Some(left), Some(right)) =
                        (inst_defs(clone_elem(&elem)), inst_defs(clone_elem(other)))
                    {
                        let defs = union_sets(left.as_slice(), right.as_slice());
                        if self.one_key(&defs) {
                            elem = Elem::Inst(defs);
                        }
                    }
                }
                if let Some(index) = ds.iter().position(|&d| {
                    let t = get(g.roots[&(d, *label)]);
                    t.temporal != first.temporal
                        || t.list != first.list
                        || !elem_sub(&t.elem, &elem)
                }) {
                    if let Some((caller, path, owners)) = g.inherited_reads.get(&i) {
                        let consumer = self.scopes[*caller].identity();
                        let first = self.scopes[owners[0]].identity();
                        let conflict = self.scopes[owners[index]].identity();
                        return Err(error(Code::IncompatibleVersions, &o.at, format!(
                            "{consumer} reads {path} from {first} and {conflict}. The selected versions need a common data type for the result"
                        )));
                    }
                    if let Some((path, owners)) = g.shared_reads.get(&i) {
                        let (a, b) = (ds[0], ds[index]);
                        let kind = |d| get(g.roots[&(d, *label)]).type_name();
                        let first = self.scopes[owners[0]].identity();
                        let other = self.scopes[owners[index]].identity();
                        let types = if kind(a) == kind(b) {
                            format!("a different {} in {first} and {other}", kind(a))
                        } else {
                            format!("a {} in {first} and a {} in {other}", kind(a), kind(b))
                        };
                        return Err(error(Code::IncompatibleVersions,
                            &o.at,
                            format!("{path} is {types}. Reading it from both requires a common data type"),
                        ));
                    }
                    return Err(error(
                        Code::IncompatibleVersions,
                        &o.at,
                        "selected versions need a common data type for the result",
                    ));
                }
                let ty = if first.list {
                    Ty::List(clone_elem(&elem))
                } else {
                    Ty::Elem(clone_elem(&elem))
                };
                (Node::Project(children[0], *label, ds.clone(), ty), elem)
            }
            Form::Uncovered(ds) => (
                Node::Violate(
                    crate::runtime::goal::NO_VERSION_IN_FORCE,
                    vec![],
                    Ty::Elem(Elem::Inst(ds.clone())),
                ),
                Elem::Inst(ds.clone()),
            ),
            Form::Selection(ds, key) => {
                if get(*key).temporal != Temporal::Date {
                    return Err(error(
                        Code::InvalidSelection,
                        &o.at,
                        "Expected a date to select the effective version.",
                    ));
                }
                let branches = children[1..]
                    .chunks_exact(2)
                    .map(|p| Branch {
                        condition: p[0],
                        value: p[1],
                    })
                    .collect();
                (
                    Node::Choose(children[0], branches, Ty::Elem(Elem::Inst(ds.clone()))),
                    Elem::Inst(ds.clone()),
                )
            }
            Form::Choose => {
                let default = get(o.parts[0]);
                let mut elem = clone_elem(&default.elem);
                let mut branches = Vec::new();
                for (pair, args) in o.parts[1..]
                    .chunks_exact(2)
                    .zip(children[1..].chunks_exact(2))
                {
                    let guard = get(pair[0]);
                    let value = get(pair[1]);
                    if guard.list || !matches!(guard.elem, Elem::Boolean) {
                        return Err(error(
                            Code::InvalidCondition,
                            &g.nodes[pair[0]].at,
                            format!(
                                "unless requires a boolean condition, got {}",
                                guard.type_name()
                            ),
                        ));
                    }
                    if let (Some(a), Some(b)) = (
                        inst_defs(clone_elem(&elem)),
                        inst_defs(clone_elem(&value.elem)),
                    ) {
                        if a.as_slice() != b.as_slice() {
                            let defs = union_sets(a.as_slice(), b.as_slice());
                            if !default.list || self.one_key(&defs) {
                                elem = Elem::Inst(defs);
                            }
                        }
                    }
                    if value.temporal != default.temporal
                        || value.list != default.list
                        || !elem_sub(&value.elem, &elem)
                    {
                        return Err(error(
                            Code::IncompatibleBranches,
                            &g.nodes[pair[1]].at,
                            "The branch returns a different data type from the rule.",
                        ));
                    }
                    branches.push(Branch {
                        condition: args[0],
                        value: args[1],
                    });
                }
                let result = if default.list {
                    Ty::List(clone_elem(&elem))
                } else {
                    Ty::Elem(clone_elem(&elem))
                };
                (Node::Choose(children[0], branches, result), elem)
            }
            Form::Junction(op) => {
                for (index, &p) in o.parts.iter().enumerate() {
                    if get(p).list || !matches!(get(p).elem, Elem::Boolean) {
                        return Err(error(
                            Code::IncompatibleDataTypes,
                            &g.nodes[p].at,
                            format!(
                                "{} requires boolean operand {}, got {}",
                                op.keyword(),
                                index + 1,
                                get(p).type_name()
                            ),
                        ));
                    }
                }
                (
                    match op {
                        crate::compiler::parsing::LogicalConnective::And => Node::And(children),
                        crate::compiler::parsing::LogicalConnective::Or => Node::Or(children),
                    },
                    Elem::Boolean,
                )
            }
            Form::Number(q) => (Node::Number(q.clone()), Elem::Number),
            Form::Primitive(op) => {
                if o.parts.iter().any(|&p| get(p).list) {
                    return Err(self.operand_error(i, *op));
                }
                if o.parts
                    .iter()
                    .any(|&p| matches!(get(p).elem, Elem::Range(_)))
                {
                    return Err(error(
                        Code::IncompatibleDataTypes,
                        &o.at,
                        "convert the range to a scalar span before using this operator",
                    ));
                }
                if matches!(op, Op::ToNumber)
                    && matches!(get(o.parts[0]).elem, Elem::Measure(Meas::Dimension(_)))
                {
                    let advice = if self.date_difference(o.parts[0]) {
                        "Cannot use 'as number' on measure values without an explicit unit. Use 'as day as number' for elapsed days or a date range for calendar periods."
                    } else {
                        "Cannot use 'as number' on a measure without a unit. Convert to a unit first, then use 'as number'."
                    };
                    return Err(error(Code::InvalidConversion, &o.at, advice));
                }
                if o.parts.iter().any(|&p| get(p).temporal != Temporal::Plain)
                    && !(matches!(op, Op::Sub | Op::Is | Op::Gt | Op::Ge | Op::Lt | Op::Le)
                        && o.parts
                            .iter()
                            .all(|&p| get(p).temporal == get(o.parts[0]).temporal))
                {
                    let message = if matches!(op, Op::Sub)
                        && o.parts.iter().any(|&p| get(p).is_date())
                        && o.parts.iter().any(|&p| get(p).temporal == Temporal::Time)
                    {
                        "Cannot subtract a date and a time. Convert the date with 'as time' to compare clock times."
                    } else {
                        "Compare or subtract two dates or two times. A shift requires a duration or, for dates, a calendar period."
                    };
                    return Err(error(Code::IncompatibleDataTypes, &o.at, message));
                }
                if matches!(op, Op::Round | Op::Floor | Op::Ceil)
                    && o.parts.len() == 1
                    && !matches!(get(o.parts[0]).elem, Elem::Number)
                {
                    let item = get(o.parts[0]);
                    if !item.list && matches!(item.elem, Elem::Measure(_)) {
                        let rounding = g
                            .bare_rounding
                            .get(&i)
                            .expect("BUG: only authored rounding accepts an amount");
                        return Err(rounding.error(g, self.scopes, i, &item.elem));
                    }
                    return Err(error(
                        Code::InvalidRounding,
                        &o.at,
                        "rounding without a step requires a number",
                    ));
                }
                if (matches!(op, Op::ToRatio)
                    && matches!(get(o.parts[0]).elem, Elem::Measure(Meas::Ratio)))
                    || (matches!(op, Op::ToNumber) && matches!(get(o.parts[0]).elem, Elem::Number))
                {
                    let x = get(o.parts[0]);
                    return Ok((
                        Node::Choose(children[0], vec![], x.ty()),
                        clone_elem(&x.elem),
                    ));
                }
                let args: Vec<_> = o.parts.iter().map(|&p| clone_elem(&get(p).elem)).collect();
                let lits: Vec<_> = children
                    .iter()
                    .map(|&e| match &self.exprs.nodes[e] {
                        Node::Number(q) => literal_of(q),
                        _ => Literal::NotLiteral,
                    })
                    .collect();
                let ty = op_type(*op, &args, &lits).ok_or_else(|| self.operand_error(i, *op))?;
                (Node::Prim(*op, children), ty)
            }
            Form::Name(m) => (Node::Name(m.1), clone_elem(&get(g.roots[m]).elem)),
            Form::Projection(m) => {
                let ty = callee(&get(g.roots[m]).ty());
                let (Ty::List(elem) | Ty::Elem(elem)) = &ty else {
                    unreachable!("BUG: a keyed index is local to its definition")
                };
                let elem = clone_elem(elem);
                (Node::Project(children[0], m.1, vec![m.0], ty), elem)
            }
            Form::Given(member, ty) => {
                let elem = match ty {
                    Some(t) => clone_elem(t),
                    None => clone_elem(&get(o.parts[0]).elem),
                };
                let date = if ty.is_some() {
                    temporal_type(
                        &elem,
                        g.times.contains(member),
                        g.durations.contains(member),
                    )
                } else {
                    get(o.parts[0]).temporal
                };
                if o.parts
                    .iter()
                    .any(|&p| get(p).temporal != date || !elem_sub(&get(p).elem, &elem))
                {
                    return Err(error(
                        Code::InvalidFallback,
                        &o.at,
                        input_mismatch("fallback", &elem, date),
                    ));
                }
                (Node::Given(member.1, children.first().copied()), elem)
            }
            Form::Application(d, l, labels) => {
                let args = labels
                    .iter()
                    .zip(children)
                    .map(|(&label, expr)| Argument { label, expr })
                    .collect();
                (Node::Apply(*d, *l, args), Elem::Inst(vec![*d]))
            }
        };
        Ok((node, elem))
    }

    fn source_occurrences(
        &mut self,
        id: usize,
        resources: &crate::compiler::ResourceLimits,
        remaining: &mut usize,
        calendar_start: usize,
        names: &mut BTreeMap<usize, String>,
        caller: CalendarCaller<'_>,
    ) -> Result<(usize, Vec<Span>), Error> {
        let reserved = 2 * self.scopes[caller.definition].labels.len();
        let mut occurrences = Vec::new();
        let mut stack = vec![id];
        let mut calls = Vec::new();
        while let Some(j) = stack.pop() {
            let o = &self.g.nodes[j];
            if *remaining == 0 || occurrences.len() >= resources.max_normalized_expression_nodes {
                return Err(error(
                    Code::PlanningLimit,
                    &o.at,
                    "expanded source mapping exceeds the expression limit",
                ));
            }
            *remaining -= 1;
            let mut rename = None;
            if let Form::Application(d, original, _) = o.form {
                if d >= calendar_start {
                    let app = if original < reserved || names.contains_key(&original) {
                        let fresh = names
                            .last_key_value()
                            .map_or(reserved, |(&k, _)| reserved.max(k + 1));
                        rename = Some(fresh);
                        fresh
                    } else {
                        original
                    };
                    let name = format!("#calendar{}_{}", caller.definition, app);
                    caller
                        .sites
                        .insert(name.clone(), (caller.definition, caller.subject.to_owned()));
                    names.insert(app, name);
                }
            }
            calls.push((j, rename));
            occurrences.push(o.at.clone());
            let arity = self.a.nodes[self.get(j).ann].parts.len();
            stack.extend(o.parts[..arity].iter().rev());
        }
        // A shared check or history guard may contain the same calendar
        // call several times. Core names applications per occurrence, so
        // rebuild only the paths where a call needs a fresh name.
        if !calls.iter().any(|(_, name)| name.is_some()) {
            return Ok((self.get(id).expr, occurrences));
        }
        for (j, name) in calls.into_iter().rev() {
            let emitted = self.get(j);
            let arity = self.a.nodes[emitted.ann].parts.len();
            let start = stack.len() - arity;
            let changed = self.g.nodes[j]
                .parts
                .iter()
                .zip(stack[start..].iter().rev())
                .any(|(&p, &e)| self.get(p).expr != e);
            let expr = if name.is_some() || changed {
                let children = stack.drain(start..).rev().collect();
                let (mut node, _) = self.node(j, children)?;
                if let Some(app) = name {
                    let Node::Apply(_, label, _) = &mut node else {
                        unreachable!("BUG: calendar application")
                    };
                    *label = app;
                }
                self.exprs.intern(node)
            } else {
                stack.truncate(start);
                emitted.expr
            };
            stack.push(expr);
        }
        Ok((stack[0], occurrences))
    }
}

pub(crate) fn build(
    mut graph: Graph,
    scopes: Vec<Scope>,
    program: Span,
    resources: &crate::compiler::ResourceLimits,
    formats: Option<&mut super::display::Formats>,
) -> Result<crate::runtime::Admitted, Error> {
    if scopes.len() > resources.max_dag_specs || graph.nodes.len() > resources.max_expression_count
    {
        return Err(error(
            Code::PlanningLimit,
            &program,
            "expanded program exceeds configured size limits",
        ));
    }
    let mut remaining = resources.max_expression_count;
    let mut annotations = Annotations {
        nodes: vec![],
        members: vec![],
        sizes: vec![],
        unit_ranks: vec![],
    };
    let mut exprs = Exprs::new();
    let temporal = graph.measures.duration.is_some()
        || !graph.measures.spans.is_empty()
        || graph
            .nodes
            .iter()
            .any(|o| matches!(o.form, Form::Unit(_) | Form::DateViolation));
    let mut units = Vec::new();
    if temporal {
        for (name, scale) in [("second", 1), ("microsecond", 1_000_000)] {
            let size = exprs.intern(Node::Number(super::ratio(
                false,
                super::from_u128(1),
                super::from_u128(scale),
            )));
            let root = annotations.nodes.len();
            annotations.nodes.push(AnnNode {
                rank: 0,
                parts: vec![],
                layer: 0,
            });
            units.push((name, size, root));
        }
    }
    let calendar_spec = crate::compiler::parsing::LemmaSpec::new("#calendar".into());
    let calendar_start = scopes.len();
    let mut scopes = scopes;
    let results = emit_nodes(
        &mut scopes,
        &calendar_spec,
        resources,
        &mut graph,
        &mut exprs,
        &mut annotations,
    )?;
    for (key, binding) in std::mem::take(&mut graph.local_amounts) {
        if let super::units::LocalAmount::Fixed(value) = binding {
            graph.roots.insert(key, value);
        }
    }
    // Expose the selected offset to presentation without replaying
    // branch guards or inferring the timezone from a normalized instant.
    let mut zones = Vec::new();
    for (&(d, l), &id) in &graph.roots {
        let Some(&offset) = graph.clock_offsets.get(&id) else {
            continue;
        };
        let Some(item) = &results[id] else {
            continue;
        };
        if l < scopes[d].labels.len()
            && super::checks::calendar_input(&item.elem)
            && item.temporal != Temporal::Plain
            && (!matches!(graph.nodes[id].form, Form::Given(..))
                || matches!(item.elem, Elem::Range(_)))
        {
            zones.push((d, l, offset));
        }
    }
    for (d, l, offset) in zones {
        let label = graph.change_label(&scopes, &[d]);
        graph.member(d, label, format!("#zone{l}"), offset);
    }
    scopes[0].select_metadata();
    let public = crate::compiler::resolve::public_root(&scopes);
    if public != 0 {
        scopes[public].select_metadata();
    }
    // Every direct child of a family can become the schema root at inspection time.
    let is_public = |site: usize| {
        site == 0 || (scopes[0].spec.name == "#family" && scopes[site].parent == Some(0))
    };
    for (public, scope) in scopes
        .iter()
        .enumerate()
        .filter(|(_, scope)| scope.spec.test_suite)
    {
        for rule in scope.spec.rules.iter().filter(|rule| rule.assertion) {
            let label = scope.labels[rule.name.as_str()];
            let member = (public, label);
            // An unconditional veto has every result type, including Boolean.
            if graph.polymorphic.contains_key(&member) {
                continue;
            }
            let kind = results[graph.roots[&member]]
                .as_ref()
                .and_then(Emitted::primitive_kind);
            if kind != Some(crate::compiler::parsing::PrimitiveKind::Boolean) {
                return Err(error(
                    Code::InvalidTest,
                    &crate::compiler::resolve::span(&rule.source_location),
                    format!("Test '{}' must return a boolean", rule.name),
                ));
            }
        }
    }
    let mut formats = formats;
    let mut shared_inputs = std::collections::BTreeSet::new();
    if let Some(out) = formats.as_mut() {
        for (input, &(definition, field)) in &graph.book_declarations {
            shared_inputs.insert((definition, field));
            if let Some(path) = member_path(&scopes, definition, field) {
                out.book_declarations.insert(input.clone(), path);
            }
            let (public, name) = input;
            out.shared_inputs
                .entry(*public)
                .or_default()
                .insert(name.clone(), (definition, field));
        }
        out.choices = std::mem::take(&mut graph.choices);
        out.references = References::new(&graph, &scopes)?;
        for (public, scope) in scopes
            .iter()
            .enumerate()
            .filter(|(site, _)| is_public(*site))
        {
            for (&name, &label) in &scope.labels {
                if scope.recursive_template == Some(label) {
                    continue;
                }
                let Some(id) = graph.typed_root((public, label)) else {
                    continue;
                };
                if let Some(kind) = results[id].as_ref().and_then(Emitted::primitive_kind) {
                    out.primitives
                        .entry(public)
                        .or_default()
                        .insert(name.to_owned(), kind);
                }
            }
        }
    }
    for (&key, &id) in &graph.roots {
        if let (Some(out), Some(kind)) = (
            formats.as_mut(),
            results[id].as_ref().and_then(Emitted::element_kind),
        ) {
            use crate::compiler::parsing::PrimitiveKind as Kind;
            let scalar = match kind {
                Kind::Ratio | Kind::RatioRange => Some(Kind::Ratio),
                Kind::Number | Kind::NumberRange => Some(Kind::Number),
                Kind::Measure | Kind::MeasureRange => Some(Kind::Measure),
                _ => None,
            };
            if let Some(kind) = scalar {
                out.input_kinds.insert(key, kind);
            }
        }
        if let (Some(out), Some(input)) = (
            formats.as_mut(),
            results[id]
                .as_ref()
                .and_then(|item| item.format_input.as_ref()),
        ) {
            out.inputs.insert(key, input.clone());
        }
        if let (Some(out), Some(item)) = (
            formats.as_mut(),
            graph
                .typed_root(key)
                .and_then(|typed| results[typed].as_ref()),
        ) {
            if is_public(key.0)
                || out.references.writable.contains_key(&key)
                || shared_inputs.contains(&key)
            {
                let dimension = match &item.elem {
                    Elem::Measure(Meas::Dimension(v))
                    | Elem::Range(RangeOf::Measure(Meas::Dimension(v))) => v.clone(),
                    _ => Vec::new(),
                };
                out.member_types.insert(
                    key,
                    super::display::MemberType {
                        list: item.list,
                        kind: item.element_kind(),
                        dimension,
                    },
                );
            }
            if item.temporal != Temporal::Plain
                && (item.list || matches!(item.elem, Elem::Range(_)))
            {
                out.temporal_ranges.insert(key, item.temporal);
            }
        }
        if let Some(format) = graph.formats.get(&id) {
            if let Some(out) = formats.as_mut() {
                out.styles.insert(key, format.clone());
            }
            continue;
        }
        let Some(item) = &results[id] else { continue };
        if item.temporal != Temporal::Plain {
            continue;
        }
        let endpoint;
        let elem = match &item.elem {
            Elem::Measure(Meas::Dimension(_)) => &item.elem,
            Elem::Range(kind @ RangeOf::Measure(Meas::Dimension(_))) => {
                endpoint = crate::runtime::plan::types::range_elem(kind);
                &endpoint
            }
            _ => continue,
        };
        let scope = &scopes[key.0];
        let authored = (scope.spec.data.len()..scope.labels.len()).contains(&key.1);
        let boundary = authored.then_some(&graph.nodes[id].at);
        if boundary.is_none() && (formats.is_none() || item.list) {
            continue;
        }
        if let Some(out) = formats.as_mut() {
            if let Some(path) = graph.sum_input(&scopes, id) {
                out.sum_inputs.insert(key, path);
            }
        }
        // A projected row owns its unit table. Its instance path also
        // selects the scale when the parent has no measure declaration.
        let owner = match graph.nodes[id].form {
            Form::Projection((row, _))
                if item.format_input.as_deref().is_some_and(|path| {
                    path.iter()
                        .any(|segment| matches!(segment, crate::runtime::Segment::Position(_)))
                }) =>
            {
                row
            }
            _ => key.0,
        };
        let style = graph.dimension_format(&scopes, owner, elem, boundary)?;
        if let (Some(out), Some(style)) = (formats.as_mut(), style) {
            let style = if matches!(item.elem, Elem::Range(_)) {
                Arc::new(super::Format::Range(Some(style.clone()), Some(style)))
            } else {
                style
            };
            out.styles.insert(key, style);
        }
    }
    if let Some(out) = formats.as_mut() {
        out.input_metadata(&graph, &scopes);
        out.branches = graph.preferred_branches(&scopes, &results);
        out.passed = graph.passed_units(&scopes, &results, &out.styles);
        for (&d, units) in &graph.measures.tables {
            for (name, unit) in units {
                if !name.starts_with('#') {
                    out.units
                        .entry((d, unit.measure))
                        .or_default()
                        .insert(name.clone(), graph.display_size(*unit));
                }
            }
        }
        out.result_units(&graph, &scopes);
        for (&key, id) in &graph.written_units {
            if let Some(style) = graph.formats.get(id) {
                out.written_units.insert(key, style.clone());
            }
        }
        out.subjects.clone_from(&graph.about);
        out.formulas = super::formulas::Formulas::new(&scopes, &mut graph);
        for (id, result) in results.iter().enumerate() {
            if let Some(item) = result {
                let style = graph.formats.get(&id);
                if style.is_none()
                    && item.format_input.is_none()
                    && item.temporal == Temporal::Plain
                {
                    continue;
                }
                let at = &graph.nodes[id].at;
                out.step_styles.entry(at.file.clone()).or_default().insert(
                    (item.expr, at.start, at.end),
                    super::display::StepStyle {
                        format: style.cloned(),
                        input: item.format_input.clone(),
                        temporal: item.temporal,
                        conversion: matches!(graph.nodes[id].form, Form::Cast(_)),
                    },
                );
            }
        }
        for d in 0..scopes.len() {
            let mut seen = std::collections::BTreeSet::new();
            for (owner, export) in graph.unit_sources(&scopes, d) {
                for (ty, unit, factor) in graph.measures.ratios.get(&owner).into_iter().flatten() {
                    if export.is_none_or(|(_, name)| name == ty) && seen.insert((owner, ty, unit)) {
                        let path =
                            Graph::ratio_unit_path(&scopes, d, owner, ty, unit, &scopes[d].at)?;
                        out.ratio_units
                            .entry(d)
                            .or_default()
                            .push(super::display::RatioName {
                                ty: ty.clone(),
                                unit: unit.clone(),
                                path,
                                factor: factor.clone(),
                            });
                    }
                }
            }
        }
        out.month = graph.measures.month;
        out.families = std::mem::take(&mut graph.measures.families);
        out.measure_names = graph.take_measure_names();
    }
    let mut messages = std::mem::take(&mut graph.messages)
        .into_iter()
        .collect::<Vec<_>>();
    messages.sort_by_key(|(_, id)| *id);
    let mut sources = Sources {
        calendar_subjects: BTreeMap::new(),
        messages: messages.into_iter().map(|(message, _)| message).collect(),
        selection: scopes[0].key,
        selection_window: graph.selection_window,
        inherited: scopes
            .iter()
            .enumerate()
            .flat_map(|(d, s)| {
                s.alternatives
                    .keys()
                    .filter(|&&l| s.inherited(l))
                    .map(move |&l| (d, l))
            })
            .collect(),
        measures: temporal
            .then(|| {
                scopes[crate::compiler::resolve::public_root(&scopes)]
                    .at
                    .clone()
            })
            .into_iter()
            .chain(std::mem::take(&mut graph.measures.spans))
            .collect(),
        program,
        definitions: vec![],
    };
    let mut definitions = Vec::new();
    for (d, s) in scopes.iter().enumerate() {
        let mut members = Vec::new();
        let mut src = DefinitionSource {
            identity: Identity {
                book: s.book.clone(),
                name: s.spec.name.clone(),
                effective_from: s.effective,
            },
            span: s.at.clone(),
            members: Default::default(),
            applications: graph.row_names.remove(&d).unwrap_or_default(),
            sizes: Default::default(),
        };
        let mut tables = Vec::new();
        let mut own = BTreeMap::<usize, Vec<UnitRow>>::new();
        if temporal {
            let mut rows = Vec::new();
            for (unit, &(name, size, root)) in units.iter().enumerate() {
                rows.push(UnitRow { name: unit, size });
                annotations.sizes.push(SizeAnn {
                    definition: d,
                    measure: 0,
                    unit,
                    root,
                });
                annotations.unit_ranks.push(UnitRank {
                    definition: d,
                    measure: 0,
                    unit,
                    rank: 1,
                });
                src.sizes.insert(
                    (0, unit),
                    Declaration {
                        response: None,
                        temporal: Temporal::Plain,
                        name: name.into(),
                        occurrences: vec![src.span.clone()],
                    },
                );
            }
            own.insert(0, rows);
        }

        for (name, u) in graph.measures.tables.remove(&d).into_iter().flatten() {
            if u.measure == 0 && u.label <= 1 {
                continue;
            }
            let size = results[u.size].as_ref().expect("BUG: emitted unit size");
            let at = &graph.nodes[u.size].at;
            if size.list
                || !(matches!(size.elem, Elem::Number)
                    || crate::runtime::ir::syntax::same_elem(
                        &size.elem,
                        &graph.measures.element(u.measure),
                    ))
            {
                return Err(error(
                    Code::InvalidUnitSize,
                    at,
                    format!(
                        "The size of unit '{name}' must be a number or an amount of its measure"
                    ),
                ));
            }
            let (expr, occurrences) = Emission {
                scopes: &scopes,
                g: &graph,
                exprs: &mut exprs,
                a: &annotations,
                results: &results,
            }
            .source_occurrences(
                u.size,
                resources,
                &mut remaining,
                calendar_start,
                &mut src.applications,
                CalendarCaller {
                    definition: d,
                    subject: &name,
                    sites: &mut sources.calendar_subjects,
                },
            )?;
            own.entry(u.measure).or_default().push(UnitRow {
                name: u.label,
                size: expr,
            });
            annotations.sizes.push(SizeAnn {
                definition: d,
                measure: u.measure,
                unit: u.label,
                root: size.ann,
            });
            annotations.unit_ranks.push(UnitRank {
                definition: d,
                measure: u.measure,
                unit: u.label,
                rank: annotations.nodes[size.ann].rank + 1,
            });
            src.sizes.insert(
                (u.measure, u.label),
                Declaration {
                    response: None,
                    temporal: Temporal::Plain,
                    name,
                    occurrences,
                },
            );
        }
        tables.extend(
            own.into_iter()
                .map(|(measure, rows)| Table { measure, rows }),
        );
        let names = s
            .spec
            .data
            .iter()
            .map(|data| &data.reference.name)
            .chain(s.spec.rules.iter().map(|r| &r.name))
            .enumerate()
            .map(|(i, name)| (i, name.clone()));
        let derived = s
            .templates
            .keys()
            .chain(&s.book_rows)
            .chain(s.variant_rows.keys())
            .chain(
                s.mapped_children
                    .keys()
                    .filter(|l| !s.templates.contains_key(l)),
            )
            .map(|&l| {
                (
                    s.labels.len() + l,
                    format!("{}#configured", s.spec.data[l].reference.name),
                )
            });
        for (label, name) in names
            .chain(derived)
            .chain(graph.extra.remove(&d).into_iter().flatten())
        {
            if s.recursive_template == Some(label) {
                continue;
            }
            if !name.starts_with('#')
                && s.open_fields.as_ref().is_some_and(|open| {
                    !open.contains(graph.about.get(&(d, label)).unwrap_or(&label))
                })
            {
                continue;
            }
            let id = graph.roots[&(d, label)];
            let result = results[id].as_ref().expect("BUG: each root was emitted");
            let configured = s.mapped_source(label);
            let about = graph
                .about
                .get(&(d, label))
                .copied()
                .or(configured)
                .unwrap_or(label);
            let subject = if about == label {
                &name
            } else {
                &src.members[&about].name
            };
            let (expr, occurrences) = Emission {
                scopes: &scopes,
                g: &graph,
                exprs: &mut exprs,
                a: &annotations,
                results: &results,
            }
            .source_occurrences(
                id,
                resources,
                &mut remaining,
                calendar_start,
                &mut src.applications,
                CalendarCaller {
                    definition: d,
                    subject,
                    sites: &mut sources.calendar_subjects,
                },
            )?;
            members.push(Member {
                row_arguments: graph
                    .row_wiring
                    .get(&(d, label))
                    .cloned()
                    .unwrap_or_default(),
                label,
                about,
                ty: if let Form::Index(row, fields) = &graph.nodes[id].form {
                    let parts = fields
                        .iter()
                        .map(|&field| {
                            let key = results[graph.roots[&(*row, field)]]
                                .as_ref()
                                .expect("BUG: key member must be emitted");
                            key_part_of(&key.elem).ok_or_else(|| {
                                error(
                                    Code::InvalidListKey,
                                    &graph.nodes[id].at,
                                    "This field cannot serve as a list key.",
                                )
                            })
                        })
                        .collect::<Result<Vec<_>, _>>()?;
                    let Elem::Inst(defs) = &result.elem else {
                        return Err(error(
                            Code::InvalidList,
                            &graph.nodes[id].at,
                            "Expected a list of instances to index.",
                        ));
                    };
                    Ty::Keyed(defs.clone(), parts)
                } else {
                    result.ty()
                },
                expr,
            });
            annotations.members.push(MemberAnn {
                definition: d,
                label,
                root: result.ann,
            });
            if (s.children.contains_key(&label)
                && matches!(graph.nodes[id].form, Form::Application(_, app, _) if app == label))
                || configured.is_some_and(|l| {
                    !s.variant_rows.contains_key(&l)
                        && !graph.row_versions.contains_key(&s.rows[&l])
                })
            {
                src.applications.insert(label, name.clone());
            }
            src.members.insert(
                label,
                Declaration {
                    response: None,
                    temporal: if !result.list && super::units::date_type(&result.elem) {
                        result.temporal
                    } else {
                        Temporal::Plain
                    },
                    name: name.clone(),
                    occurrences,
                },
            );
        }
        for member in &members {
            if member.about != member.label {
                let input = src
                    .members
                    .get_mut(&member.about)
                    .expect("BUG: checked member has a subject");
                assert!(
                    input.response.replace(member.label).is_none(),
                    "BUG: ambiguous input response"
                );
            }
        }
        definitions.push(Definition {
            members,
            key: s
                .fields
                .iter()
                .map(|&l| graph.checked_field(d, l))
                .collect(),
            tables,
        });
        sources.definitions.push(src);
    }
    if let Some(out) = formats.as_mut() {
        out.selected_row_names = std::mem::take(&mut graph.selected_row_names);
    }
    let program = Program {
        root: 0,
        definitions,
        measures: graph.measures.declarations(sources.measures.len()),
        exprs,
    };
    let host = &mut crate::core::allocator();
    let artifact = Artifact {
        program,
        annotations,
        sources,
    }
    .admit_with(host)
    .map_err(Error::Admission)?;
    let mut constants = BTreeMap::new();
    let collect = formats.as_ref().map(|_| &mut constants);
    let artifact = if graph
        .range_checks
        .iter()
        .any(|group| !group.samples.is_empty())
    {
        // Unit reads in the validation expressions need Core's synthetic
        // size nodes. Only the original expression table belongs in the artifact.
        use crate::runtime::eval::context::Ctx;
        let mut source = artifact.into_artifact();
        let count = source.program.exprs.nodes.len();
        let prepared = crate::runtime::prepare_core(source.program, source.annotations, host)
            .map_err(Error::Admission)?;
        check_constants(
            Ctx::new(&prepared, &Default::default()),
            &graph,
            &results,
            collect,
            host,
        )?;
        source.program = prepared.program;
        source.annotations = prepared.annotations;
        source.program.exprs.nodes.truncate(count);
        // Admission rebuilds the expression index from the retained nodes.
        source.program.exprs.slots.clear();
        source.admit_with(host).map_err(Error::Admission)?
    } else {
        let source = artifact.artifact();
        let program = &source.program;
        let annotations = &source.annotations;
        let tables = artifact.validation_tables(host).map_err(Error::Admission)?;
        check_constants(
            crate::runtime::eval::context::Ctx {
                program,
                annotations,
                tables: &tables,
                request: &Default::default(),
            },
            &graph,
            &results,
            collect,
            host,
        )?;
        artifact
    };
    if let Some(out) = formats {
        out.references.prune(&graph, &results, &constants);
    }
    Ok(artifact)
}

fn check_ranges(
    ctx: crate::runtime::eval::context::Ctx,
    graph: &Graph,
    results: &[Option<Emitted>],
    host: &mut impl crate::runtime::eval::storage::Storage,
) -> Result<(), Error> {
    use super::checks::Limit;
    use super::keys::fixed;
    use crate::compiler::parsing::TypeConstraintCommand::{
        Above, Below, Lower, Maximum, Minimum, Upper,
    };
    use crate::runtime::eval::{
        cells::{is_bool_value, try_num_of},
        heap::{Arg, Heap, MeasDraft},
        machine::run_roots,
        orders::try_ordered_range,
        outcome::{Memo, Outcome, Place},
        outcomes::{apply_primitive, Primitive},
        reads,
        stacks::{CheckedStack, PlaceStack},
    };
    use crate::runtime::math::rationals::zero;

    use super::keys::greater;
    let admission = |reason| Error::Admission(crate::runtime::LoadError::Room(reason));
    for group in &graph.range_checks {
        let (d, label) = group.field;
        let root = graph.roots[&group.field];
        let Some(input) = &results[root] else {
            continue;
        };
        let mut calendar_span = false;
        let mut heap = Heap::try_new(host).map_err(admission)?;
        let zero = heap.try_number(&zero(), host).map_err(admission)?;
        let mut endpoints = (None, None);
        let mut widths = (None, None);
        let mut conditions = vec![];
        for &(command, bound, condition, strict) in &group.checks {
            let Some(value) = fixed(graph, &mut heap, bound)? else {
                continue;
            };
            let at = &graph.nodes[bound].at;
            let width = matches!(command, Minimum | Maximum | Above | Below);
            let (lo, hi) = if width { &mut widths } else { &mut endpoints };
            if width && greater(&mut heap, zero, value) {
                return Err(error(
                    Code::InvalidRange,
                    at,
                    "range minimum and maximum cannot be negative",
                ));
            }
            if command == Below && value == zero {
                return Err(error(
                    Code::InvalidRange,
                    at,
                    "range width cannot be below zero",
                ));
            }
            let lower = match command {
                Lower | Minimum | Above => true,
                Upper | Maximum | Below => false,
                _ => unreachable!("BUG: expected a range constraint"),
            };
            let side = if lower { &mut *lo } else { &mut *hi };
            let next = Limit { value, strict };
            if side.is_none_or(|prior: Limit| next.excludes(&mut heap, prior.value, lower)) {
                *side = Some(next);
            }
            if let (Some(a), Some(b)) = (*lo, *hi) {
                if a.value == b.value && (a.strict || b.strict) {
                    return Err(error(
                        Code::InvalidRange,
                        at,
                        "range constraints exclude every value",
                    ));
                }
                if greater(&mut heap, a.value, b.value) {
                    return Err(error(
                        Code::InvalidRange,
                        at,
                        if width {
                            "range minimum exceeds maximum"
                        } else {
                            "range lower bound exceeds upper bound"
                        },
                    ));
                }
            }
            if width && input.temporal == crate::runtime::Temporal::Date {
                calendar_span |= results[bound]
                    .as_ref()
                    .is_some_and(|b| graph.calendar_amount(b));
            }
            crate::runtime::eval::storage::append(host, &mut conditions, (condition, command))
                .map_err(admission)?;
        }
        // A date span in completed months depends on the start of the
        // interval. Only fixed differences share the endpoints' scale.
        if let ((Some(lo), Some(hi)), (Some(minimum), _), false) =
            (endpoints, widths, calendar_span)
        {
            if let Primitive::Value(available) =
                apply_primitive(&mut heap, Op::Sub, &[hi.value, lo.value])
            {
                if minimum.excludes(&mut heap, available, true)
                    || (minimum.value == available && (lo.strict || hi.strict))
                {
                    return Err(error(
                        Code::InvalidRange,
                        &graph.nodes[root].at,
                        "range minimum exceeds the span from lower to upper",
                    ));
                }
            }
        }
        if conditions.is_empty() || group.samples.is_empty() {
            continue;
        }
        let Elem::Range(kind) = &input.elem else {
            unreachable!("BUG: expected a declared range input")
        };
        let mut memo = Memo::try_with_capacity(0, host).map_err(admission)?;
        let mut stack = CheckedStack {
            stack: PlaceStack::new(),
            host: &mut *host,
        };
        for &(sample, source) in &group.samples {
            let node = &graph.nodes[sample];
            let mut endpoint = |id| -> Result<Option<usize>, Error> {
                let Some(value) = fixed(graph, &mut heap, id)? else {
                    return Ok(None);
                };
                Ok(Some(match kind {
                    RangeOf::Number => value,
                    RangeOf::Measure(m) => {
                        let amount = try_num_of(&heap, value, stack.host)
                            .map_err(admission)?
                            .expect("BUG: numeric endpoint");
                        let measure = match m {
                            Meas::Ratio => MeasDraft::Ratio,
                            Meas::Dimension(d) => MeasDraft::Dimension(d),
                        };
                        heap.try_amount(&amount, measure, stack.host)
                            .map_err(admission)?
                    }
                }))
            };
            let (Some(a), Some(b)) = (endpoint(node.parts[0])?, endpoint(node.parts[1])?) else {
                continue;
            };
            let range = try_ordered_range(stack.host, &mut heap, a, b).map_err(admission)?;
            let thunk = heap.try_ready(range, stack.host).map_err(admission)?;
            let instance = heap
                .try_instance(d, 0, &[Arg { label, thunk }], stack.host)
                .map_err(admission)?;
            let frame = heap
                .try_frame(instance, Some(group.checked), stack.host)
                .map_err(admission)?;
            for &(condition, command) in &conditions {
                let Some(check) = &results[condition] else {
                    continue;
                };
                let place = Place {
                    frame,
                    expr: check.expr,
                };
                run_roots(ctx, &mut heap, &mut memo, &[place], &mut stack).map_err(admission)?;
                let outcome =
                    reads::get(&memo, place).expect("BUG: checked range condition has an outcome");
                if !matches!(outcome, Outcome::Val(value) if is_bool_value(&heap, value, false)) {
                    return Err(error(
                        Code::ConstraintViolation,
                        &node.at,
                        format!("range {source} violates the {command} constraint"),
                    ));
                }
            }
        }
    }
    Ok(())
}

/// Only evaluate terms whose operands are independent of request and frame.
/// For a declared constraint the input itself can also be fixed by its literal
/// fallback. The generated check runs with that fallback in an empty request.
fn check_constants<M: crate::runtime::eval::storage::Storage>(
    ctx: crate::runtime::eval::context::Ctx,
    graph: &Graph,
    results: &[Option<Emitted>],
    mut constants: Option<&mut BTreeMap<usize, bool>>,
    host: &mut M,
) -> Result<(), Error> {
    use crate::runtime::eval::storage::append;
    use crate::runtime::eval::{
        heap::{Cell, Heap, Req},
        machine::run_roots,
        outcome::{Memo, Outcome, Place},
        stacks::{CheckedStack, PlaceStack},
    };
    use crate::runtime::plan::{
        occurrences::{part, part_len},
        premises::TableBuffer,
    };
    let admission = |reason| Error::Admission(crate::runtime::LoadError::Room(reason));
    let program = ctx.program;
    let nodes = &program.exprs.nodes;
    let mut closed = host.fresh(nodes.len()).map_err(admission)?;
    for node in nodes {
        let independent = match node {
            Node::Boolean(_) | Node::Text(_) | Node::Number(_) => true,
            Node::Prim(..)
            | Node::Range(..)
            | Node::Lower(_)
            | Node::Upper(_)
            | Node::Member(..)
            | Node::IsVeto(_)
            | Node::And(_)
            | Node::Or(_)
            | Node::Choose(..)
            | Node::List(..)
            | Node::Append(..)
            | Node::First(_)
            | Node::Last(_) => (0..part_len(node)).all(|i| closed[part(node, i)]),
            _ => false,
        };
        closed.push(independent);
    }
    let mut checks = Vec::new();
    for (position, (o, emitted)) in graph.nodes.iter().zip(results).enumerate() {
        let Some(term) = emitted else { continue };
        if closed[term.expr] && matches!(nodes[term.expr], Node::Prim(..) | Node::Range(..)) {
            append(host, &mut checks, (term.expr, position, &o.at)).map_err(admission)?;
        }
    }
    if checks.is_empty() && graph.about.is_empty() {
        return Ok(());
    }
    check_ranges(ctx, graph, results, host)?;
    let mut heap = Heap::try_new(host).map_err(admission)?;
    let mut memo = Memo::try_with_capacity(0, host).map_err(admission)?;
    let mut stack = CheckedStack {
        stack: PlaceStack::new(),
        host: &mut *host,
    };
    let mut violation =
        |d, owner, expr, stack: &mut CheckedStack<&mut M>| -> Result<Option<Req>, Error> {
            let instance = heap.try_root(d, stack.host).map_err(admission)?;
            let frame = heap
                .try_frame(instance, owner, stack.host)
                .map_err(admission)?;
            let place = Place { frame, expr };
            run_roots(ctx, &mut heap, &mut memo, &[place], stack).map_err(admission)?;
            Ok(
                match crate::runtime::eval::reads::get(&memo, place)
                    .expect("BUG: evaluated constant has an outcome")
                {
                    Outcome::Violation(id) => {
                        let first = heap.sources_of(id)[0];
                        let Cell::Source(_, requirement) = heap.cells[first] else {
                            unreachable!("BUG: a violation holds source cells")
                        };
                        Some(requirement)
                    }
                    Outcome::Val(id) => {
                        if owner.is_none() {
                            if let (Some(constants), Cell::Bool(value)) =
                                (constants.as_mut(), &heap.cells[id])
                            {
                                constants.insert(expr, *value);
                            }
                        }
                        None
                    }
                },
            )
        };
    // Visit each expression once at its first source location, in expression order.
    checks.sort_unstable_by_key(|&(expr, position, _)| (expr, position));
    checks.dedup_by_key(|check| check.0);
    for (expr, _, at) in checks {
        if let Some(requirement) = violation(program.root, None, expr, &mut stack)? {
            let (kind, message) = match requirement {
                Req::DivisorNotZero => (
                    Code::ConstantDivisionByZero,
                    "constant expression divides by zero",
                ),
                Req::WithinExactLimit(_) => (
                    Code::ExactLimit,
                    "constant expression exceeds the exact limit of 32768 bits",
                ),
                Req::InsideDomain(..) => (
                    Code::ConstantDomain,
                    "constant operand is outside the operation's domain",
                ),
                Req::PrecisionEnough(..) => (
                    Code::InsufficientPrecision,
                    "constant expression requires more precision",
                ),
                Req::StepPositive(_) => (
                    Code::InvalidRounding,
                    "constant rounding step must be positive",
                ),
                _ => (
                    Code::InvalidConstant,
                    "constant expression violates an operation requirement",
                ),
            };
            return Err(error(kind, at, message));
        }
    }
    // A shared subexpression needs one visit per checked member, even if
    // many paths through its validation expression reach the same node.
    if graph.about.is_empty() {
        return Ok(());
    }
    let mut visited = stack.host.fresh(nodes.len()).map_err(admission)?;
    visited.resize(nodes.len(), None);
    let mut pending = Vec::new();
    for (&(d, checked), &label) in &graph.about {
        let raw = graph.roots[&(d, label)];
        let Some(input) = &results[raw] else { continue };
        let Node::Given(_, Some(fallback)) = nodes[input.expr] else {
            continue;
        };
        if !closed[fallback] {
            continue;
        }
        let result = results[graph.roots[&(d, checked)]]
            .as_ref()
            .expect("BUG: emitted checked member");
        pending.clear();
        append(stack.host, &mut pending, result.expr).map_err(admission)?;
        let mut fixed = true;
        while let Some(i) = pending.pop() {
            if closed[i] || visited[i] == Some((d, checked)) {
                continue;
            }
            visited[i] = Some((d, checked));
            match nodes[i] {
                Node::Name(l) if l == label => (),
                Node::Choose(..)
                | Node::Prim(..)
                | Node::Violate(..)
                | Node::And(_)
                | Node::Or(_)
                | Node::Lower(_)
                | Node::Upper(_)
                | Node::Any(..) => {
                    for j in 0..part_len(&nodes[i]) {
                        append(stack.host, &mut pending, part(&nodes[i], j)).map_err(admission)?;
                    }
                }
                Node::Binder(_) => (),
                _ => {
                    fixed = false;
                    break;
                }
            }
        }
        let at = &graph.nodes[raw].at;
        if fixed && violation(d, Some(checked), result.expr, &mut stack)?.is_some() {
            return Err(error(
                Code::InvalidFallback,
                at,
                "literal fallback violates a declared requirement",
            ));
        }
    }
    Ok(())
}
