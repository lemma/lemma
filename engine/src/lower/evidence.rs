//! Emit children before parents. Recursive row reads share the rank of their member.
//! A request list and every name reading it share the admitted row ceiling.
use super::{dates::duration, error, Artifact, Error, Form, Graph, Limits, Scope, Span};
use lemma_core::{
    ir::{
        annotations::{AnnNode, Annotations, MemberAnn, SizeAnn, UnitRank},
        program::{
            Argument, Branch, Definition, Exprs, Factor, Member, Node, Program, Table, UnitRow,
        },
        syntax::{Direction, Elem, Meas, Op, RangeOf, Ty},
    },
    plan::types::{
        callee, clone_elem, elem_sub, key_part_elem, key_part_of, literal_of, op_type, Literal,
    },
};
use lemma_core::{Declaration, DefinitionSource, Identity, Sources, Temporal};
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

pub(super) fn order(g: &Graph, scopes: &[Scope]) -> Result<Ordering, Error> {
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
            | Form::Binder(operand)
            | Form::OuterBinder(operand, _)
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
    for (m, &arg) in &g.bindings {
        dependencies[g.roots[m]].push(arg)
    }
    for (m, arg) in &g.arguments {
        dependencies[g.roots[m]].push(*arg);
    }
    // Supplied amounts may name only unit rows below the input's rank.
    // Visit literal sizes first, then computed sizes and their dependencies
    // before unrelated inputs, even when no fallback mentions the unit.
    let sizes = g.measures.tables.values().flatten().map(|(_, u)| u.size);
    let roots = sizes
        .clone()
        .filter(|&i| matches!(g.nodes[i].form, Form::Number(_)))
        .chain(sizes)
        .chain(g.roots.values().copied());
    let mut recursive = BTreeMap::new();
    let mut groups = Vec::new();
    if scopes
        .iter()
        .enumerate()
        .any(|(d, s)| s.rows.values().any(|&r| r == d))
    {
        groups = components(&dependencies, roots.clone());
        for (i, o) in g.nodes.iter().enumerate() {
            if let Form::Projection(m) = o.form {
                let root = g.roots[&m];
                if groups[root] == groups[i] && groups[o.parts[0]] != groups[i] {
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
        for (&(definition, label), node) in &g.roots {
            if !participants.contains(node) {
                continue;
            }
            if let Some(path) = rule_path(scopes, definition, label) {
                rules.push(path);
            }
        }
        Error::Cycle(crate::Cycle { sites, rules })
    })?;
    if !recursive.is_empty() {
        nodes.sort_by_key(|&i| groups[i]);
    }
    Ok(Ordering {
        nodes,
        recursive,
        groups,
    })
}

fn rule_path(scopes: &[Scope], mut definition: usize, label: usize) -> Option<String> {
    let scope = &scopes[definition];
    let rule = scope
        .spec
        .rules
        .get(label.checked_sub(scope.spec.data.len())?)?;
    let mut names = vec![rule.name.as_str()];
    while let Some(parent) = scopes[definition].parent {
        let owner = &scopes[parent];
        let (&alias, _) = owner
            .children
            .iter()
            .find(|&(_, &child)| child == definition)?;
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

fn ordered_nodes(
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

struct Emitted {
    format_input: Option<Arc<[lemma_core::Segment]>>,
    expr: usize,
    ann: usize,
    elem: Elem,
    list: bool,
    temporal: Temporal,
}

impl Emitted {
    fn primitive_kind(&self) -> Option<crate::parsing::PrimitiveKind> {
        use crate::parsing::PrimitiveKind as Kind;
        if self.list {
            return None;
        }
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
    left: Option<&crate::literals::TimezoneValue>,
    right: Option<&crate::literals::TimezoneValue>,
) -> Result<(), Error> {
    if left.map_or(0, |z| z.offset_minutes) != right.map_or(0, |z| z.offset_minutes) {
        return Err(error(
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
        Elem::Boolean => "expected a boolean",
        Elem::Text => "expected text",
        Elem::Number => "expected a number",
        Elem::Measure(Meas::Ratio) => "expected a ratio",
        Elem::Measure(_) if temporal == Temporal::Date => "expected a date",
        Elem::Measure(_) if temporal == Temporal::Time => "expected a time",
        Elem::Measure(_) => "expected a compatible measure unit",
        Elem::Range(kind) => range_requirement(kind, temporal),
        Elem::Inst(_) | Elem::Row(_) => "expected a compatible instance",
    };
    format!("{context} type mismatch: {requirement}")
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
            Form::Map | Form::Sum => pending.push(o.parts[1]),
            Form::Product | Form::Primitive(Op::ToNumber | Op::TextLength) => {
                return Ok((Elem::Number, Temporal::Plain))
            }
            Form::All
            | Form::Any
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
        &g.nodes[root].at,
        "cannot infer the type of this recursive member",
    ))
}

impl Graph {
    pub(super) fn range_bounds(&mut self, at: &Span, range: usize) -> [usize; 2] {
        use crate::parsing::RangeBound::{Lower, Upper};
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
        calendar_spec: &'a crate::parsing::LemmaSpec,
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
                return Err(error(&at, "expected scalar operands"));
            }
            if !comparison
                && item.temporal == Temporal::Plain
                && scalar.temporal == Temporal::Plain
                && matches!(kind, RangeOf::Measure(_))
                && matches!(scalar.elem, Elem::Range(RangeOf::Measure(_)))
                && !lemma_core::ir::syntax::same_elem(&item.elem, &scalar.elem)
            {
                return Err(error(
                    &at,
                    "Cannot apply arithmetic to ranges of unrelated measures.",
                ));
            }
            if scalar.temporal != Temporal::Plain && !matches!(scalar.elem, Elem::Range(_)) {
                return Err(error(
                    &at,
                    "invalid range span operand: expected a duration or calendar period, found a date or time instant",
                ));
            }
            if matches!(scalar.elem, Elem::Number) && !matches!(kind, RangeOf::Number) {
                return Err(error(&at,"Cannot apply a bare number to a measured range. Convert the span to a number in an explicit unit."));
            }
            if self.calendar_amount(scalar) {
                if item.temporal == Temporal::Time {
                    return Err(error(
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
                    let span = super::calendar::Calendar::with_inputs(
                        self,
                        d,
                        i,
                        scopes,
                        calendar_spec,
                        vec![range],
                    )?
                    .span();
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

fn emit_nodes<'s>(
    scopes: &mut Vec<Scope<'s>>,
    calendar_spec: &'s crate::parsing::LemmaSpec,
    resources: &crate::ResourceLimits,
    rows: usize,
    g: &mut Graph,
    exprs: &mut Exprs,
    a: &mut Annotations,
) -> Result<Vec<Option<Emitted>>, Error> {
    let mut results: Vec<Option<Emitted>> = (0..g.nodes.len()).map(|_| None).collect();
    let ordering = order(g, scopes)?;
    let member_roots = g
        .roots
        .values()
        .copied()
        .collect::<std::collections::BTreeSet<_>>();
    let mut group_ranks = BTreeMap::new();
    let mut calendar_widths = BTreeMap::new();
    let mut pending = ordering.nodes;
    pending.reverse();
    while let Some(i) = pending.pop() {
        if scopes.len() > resources.max_dag_specs || g.nodes.len() > resources.max_expression_count
        {
            return Err(error(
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
                    return Err(error(&at, "cannot convert this range to a measure unit"));
                }
                let span = if g.calendar_amount(get(g.nodes[i].parts[1]))
                    && get(value).temporal != Temporal::Plain
                {
                    if get(value).temporal != Temporal::Date {
                        return Err(error(&at, "cannot convert a time range to a calendar unit"));
                    }
                    super::calendar::Calendar::with_inputs(
                        g,
                        d,
                        i,
                        scopes,
                        calendar_spec,
                        vec![value],
                    )?
                    .span()
                } else {
                    g.range_span(&at, value)
                };
                g.nodes[i].parts[0] = span;
            }
        }
        if let Form::Primitive(op @ (Op::ToNumber | Op::ToRatio)) = g.nodes[i].form {
            let range = g.nodes[i].parts[0];
            if let Elem::Range(kind) = &get(range).elem {
                let at = g.nodes[i].at.clone();
                if get(range).list {
                    return Err(error(&at, "expected a scalar range"));
                }
                match (kind, op) {
                    (RangeOf::Measure(Meas::Ratio), _) | (RangeOf::Number, Op::ToNumber) => {
                        g.nodes[i].parts[0] = g.range_span(&at, range);
                    }
                    (_, Op::ToNumber) => {
                        return Err(error(
                            &at,
                            "Cannot use 'as number' on a measure range, date range or time range without an explicit unit",
                        ))
                    }
                    _ => return Err(error(&at, "cannot convert this range to a ratio")),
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
                return Err(error(&g.nodes[i].at, "calendar membership requires dates"));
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
                return Err(error(&at, "as time requires a date or time"));
            }
            if value.temporal == Temporal::Date {
                let first = g.nodes.len();
                let unit = g.duration_unit(d, &at, 1);
                let count = g.push(&at, Form::DateCount, vec![input, unit]);
                let day = g.push(
                    &at,
                    Form::Number(lemma_core::math::rationals::from_i64(86_400_000_000)),
                    vec![],
                );
                let rest = g.push(&at, Form::Primitive(Op::Mod), vec![count, day]);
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
                        return Err(error(&g.nodes[i].at, "calendar shifts require dates"));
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
        let (node, elem) = if let Some(&root) = ordering.recursive.get(&i) {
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
            Form::Date | Form::LocalNow => Temporal::Date,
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
            Form::Binder(operand) | Form::OuterBinder(operand, _) | Form::AddedItems(operand) => {
                get(operand).temporal
            }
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
        let length = match o.form {
            Form::Across(ref ds, l) if list => ds
                .iter()
                .map(|&d| a.nodes[get(g.roots[&(d, l)]).ann].length)
                .max()
                .expect("BUG: nonempty selection"),
            Form::Argument(m) if list => rows.max(a.nodes[get(g.bindings[&m]).ann].length),
            Form::Append => a.nodes[parts[0]]
                .length
                .checked_add(a.nodes[parts[1]].length)
                .ok_or_else(|| error(&o.at, "list length exceeds platform limit"))?,
            Form::Choose => parts
                .iter()
                .step_by(2)
                .map(|&p| a.nodes[p].length)
                .max()
                .expect("BUG: choose has a default"),
            Form::Items(_) | Form::AddedItems(_) => parts.len(),
            Form::Rows(..) => rows.max(a.nodes[parts[0]].length),
            Form::Index(..) | Form::Map | Form::Filter | Form::Sort(_) | Form::Top => {
                a.nodes[parts[0]].length
            }
            Form::Projection(_) if inferred.is_some() => 0,
            Form::Name(m) | Form::Projection(m) => a.nodes[get(g.roots[&m]).ann].length,
            _ => 0,
        };
        // The per-request length takes the larger alternative. The total
        // covers the written rows and the entire request allowance together.
        let total = match o.form {
            Form::Across(ref ds, l) if list => ds
                .iter()
                .try_fold(0usize, |sum, &d| {
                    sum.checked_add(a.nodes[get(g.roots[&(d, l)]).ann].total)
                })
                .ok_or_else(|| error(&o.at, "selected list total exceeds platform limit"))?,
            Form::Argument(m) if list => {
                rows.checked_add(a.nodes[get(g.bindings[&m]).ann].total)
                    .ok_or_else(|| error(&o.at, "bound list exceeds the platform limit"))?
            }
            Form::Append => a.nodes[parts[0]]
                .total
                .checked_add(a.nodes[parts[1]].total)
                .ok_or_else(|| error(&o.at, "list total exceeds platform limit"))?,
            Form::Choose => parts
                .iter()
                .step_by(2)
                .try_fold(0usize, |n, &p| n.checked_add(a.nodes[p].total))
                .ok_or_else(|| error(&o.at, "branch total exceeds the platform limit"))?,
            Form::Rows(..) => rows
                .checked_add(a.nodes[parts[0]].total)
                .ok_or_else(|| error(&o.at, "row total exceeds the platform limit"))?,
            Form::Index(..) | Form::Map | Form::Filter | Form::Sort(_) | Form::Top => {
                a.nodes[parts[0]].total
            }
            Form::Projection(_) if inferred.is_some() => 0,
            Form::Name(m) | Form::Projection(m) => a.nodes[get(g.roots[&m]).ann].total,
            _ => length,
        };
        let ann = a.nodes.len();
        let rank = 2 * ann + 2;
        let (rank, layer) = if !ordering.recursive.is_empty() && i < ordering.groups.len() {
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
                (Node::Given(..), _)
                    if g.arguments.is_empty()
                        && g.bindings.is_empty()
                        && g.measures.tables.is_empty() =>
                {
                    (below.next().map_or(2, |id| at(id).0 + 2), 0)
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
        a.nodes.push(AnnNode {
            rank,
            parts,
            length,
            total,
            layer,
        });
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
                other.temporal == temporal && lemma_core::ir::syntax::same_elem(&other.elem, &elem)
            })
        };
        let mut format_input = None;
        if !g.formats.contains_key(&i) {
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
        results[i] = Some(Emitted {
            format_input,
            expr: exprs.intern(node),
            ann,
            elem,
            list,
            temporal,
        });
    }
    for (i, root) in ordering.recursive {
        let Some(read) = &results[i] else { continue };
        let member = results[root]
            .as_ref()
            .expect("BUG: recursive member emitted");
        if member.list
            || member.temporal != read.temporal
            || !lemma_core::ir::syntax::same_elem(&member.elem, &read.elem)
        {
            return Err(error(
                &g.nodes[i].at,
                "recursive read differs from its member type",
            ));
        }
    }
    Ok(results)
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
    fn date_difference(&self, i: usize) -> bool {
        let o = &self.g.nodes[i];
        matches!(o.form, Form::Primitive(Op::Sub)) && o.parts.iter().all(|&p| self.get(p).is_date())
    }

    fn operand_error(&self, i: usize, op: Op) -> Error {
        use crate::parsing::{ArithmeticComputation as Arithmetic, PrimitiveKind as Kind};
        let o = &self.g.nodes[i];
        let [left, right] = o.parts.as_slice() else {
            return error(
                &o.at,
                match op {
                    Op::Sqrt => "sqrt requires a number",
                    Op::ToRatio | Op::ToNumber => "expected a number or ratio",
                    _ => "incompatible operand",
                },
            );
        };
        let describe = |p: usize| {
            let item = self.get(p);
            if self.date_difference(p) {
                use crate::parsing::RangeBound::{Lower, Upper};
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
            if item.list {
                return String::from("list");
            }
            item.primitive_kind()
                .map_or_else(|| String::from("spec instance"), |kind| kind.to_string())
        };
        let a = self.get(*left);
        let b = self.get(*right);
        let kinds = (a.primitive_kind(), b.primitive_kind());
        let amounts = matches!(kinds, (Some(Kind::Measure), Some(Kind::Measure)));
        let operator = match op {
            Op::Add => Arithmetic::Add,
            Op::Sub => Arithmetic::Subtract,
            Op::Mul => Arithmetic::Multiply,
            Op::Div => Arithmetic::Divide,
            Op::Mod => Arithmetic::Modulo,
            Op::Pow => Arithmetic::Power,
            Op::Is | Op::Gt | Op::Ge | Op::Lt | Op::Le => {
                let reason = if amounts {
                    "unrelated measure types "
                } else {
                    ""
                };
                return error(
                    &o.at,
                    format!(
                        "Cannot compare {reason}{} and {}.",
                        describe(*left),
                        describe(*right)
                    ),
                );
            }
            _ => return error(&o.at, "incompatible operands"),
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
                        &o.at,
                        format!("spec instance is not a value here (got {names})"),
                    );
                }
            }
        }
        let operands = format!("{} and {}", describe(*left), describe(*right));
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
                &o.at,
                format!("Cannot {verb} unrelated measure types: {operands}.{note}"),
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
                " To apply a ratio, scale explicitly with multiplication."
            }
            Op::Mod => " Both modulo operands must be numbers.",
            Op::Pow if matches!(a.elem, Elem::Measure(Meas::Dimension(_))) => {
                " A measure requires an integer literal exponent."
            }
            Op::Pow => " A scalar power requires a number or ratio for each operand.",
            _ => "",
        };
        error(
            &o.at,
            format!("Cannot apply '{operator}' to {operands}.{advice}"),
        )
    }

    fn node(&self, i: usize, children: Vec<usize>) -> Result<(Node, Elem), Error> {
        let g = self.g;
        let o = &g.nodes[i];
        let get = |j| self.get(j);
        let (node, elem) = match &o.form {
            Form::Calendar(..) | Form::Additive(..) | Form::WidthCheck(..) | Form::Compare(..) => {
                unreachable!("BUG: unresolved arithmetic")
            }
            Form::AsTime(_) => (
                Node::Choose(children[0], vec![], Ty::Elem(duration())),
                duration(),
            ),
            Form::LocalNow => {
                let x = get(o.parts[0]);
                if !x.is_date() {
                    return Err(error(&o.at, "now must be a local date"));
                }
                (Node::Choose(children[0], vec![], x.ty()), duration())
            }
            Form::Shift(op) => (Node::Prim(*op, children), duration()),
            Form::DateCount => (Node::Prim(Op::Div, children), Elem::Number),
            Form::Date | Form::Time => (Node::Prim(Op::Mul, children), duration()),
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
                Node::Boolean(self.a.nodes[get(*cast).ann].parts.len() == 2),
                Elem::Boolean,
            ),
            Form::Cast(_) => {
                let x = get(o.parts[0]);
                let unit = get(o.parts[1]);
                if x.temporal != Temporal::Plain || x.list {
                    return Err(error(&o.at, "expected a number or an amount"));
                }
                let node = if matches!(x.elem, Elem::Number) {
                    Node::Prim(Op::Mul, children)
                } else if lemma_core::ir::syntax::same_elem(&x.elem, &unit.elem) {
                    Node::Choose(children[0], vec![], x.ty())
                } else {
                    let (source, cast) = &g.cast_sources[&i];
                    let written = crate::parsing::display_expression(&source.table, *cast);
                    return Err(error(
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
                    || !lemma_core::ir::syntax::same_elem(&left.elem, &right.elem)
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
                    return Err(error(&o.at, message));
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
                    Elem::Measure(m) => RangeOf::Measure(lemma_core::plan::types::clone_meas(m)),
                    _ => {
                        return Err(error(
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
                    return Err(error(&o.at, format!("{bound} requires a range")));
                };
                (
                    match bound {
                        crate::parsing::RangeBound::Lower => Node::Lower(children[0]),
                        crate::parsing::RangeBound::Upper => Node::Upper(children[0]),
                    },
                    lemma_core::plan::types::range_elem(kind),
                )
            }
            Form::Contains(_) => {
                let x = get(o.parts[0]);
                let compatible = match get(o.parts[1]).elem {
                    Elem::Range(RangeOf::Number) => matches!(x.elem, Elem::Number),
                    Elem::Range(RangeOf::Measure(ref m)) => {
                        matches!(&x.elem,Elem::Measure(a) if lemma_core::ir::syntax::same_meas(a,m))
                            && x.temporal == get(o.parts[1]).temporal
                    }
                    _ => return Err(error(&o.at, "Right side of 'in' must be a range")),
                };
                if x.list || get(o.parts[1]).list || !compatible {
                    return Err(error(&o.at, "value does not match the range"));
                }
                (Node::Member(children[0], children[1]), Elem::Boolean)
            }
            Form::Append => {
                let left = get(o.parts[0]);
                if left.temporal != get(o.parts[1]).temporal {
                    return Err(error(&o.at, "list items must agree on date or duration"));
                }
                (
                    Node::Append(children[0], children[1]),
                    clone_elem(&left.elem),
                )
            }
            Form::Map => {
                let body = get(o.parts[1]);
                if !get(o.parts[0]).list || body.list {
                    return Err(error(&o.at, "map requires a list and a scalar body"));
                }
                (Node::Map(children[0], children[1]), clone_elem(&body.elem))
            }
            Form::Argument(m) => {
                let arg = get(g.bindings[m]);
                for (_, other) in g.arguments.iter().filter(|(key, _)| key == m) {
                    let candidate = get(*other);
                    if arg.temporal != candidate.temporal
                        || arg.list != candidate.list
                        || !lemma_core::ir::syntax::same_elem(&arg.elem, &candidate.elem)
                    {
                        return Err(error(
                            &g.nodes[*other].at,
                            "incompatible argument types across applications",
                        ));
                    }
                }
                (Node::Given(m.1, None), clone_elem(&arg.elem))
            }
            Form::Items(_) | Form::AddedItems(_) => {
                let ty = match &o.form {
                    Form::Items(ty) => ty,
                    Form::AddedItems(id) if get(*id).list => &get(*id).elem,
                    Form::AddedItems(_) => return Err(error(&o.at, "with requires a list")),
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
                    return Err(error(&o.at, "list item has the wrong type"));
                }
                (Node::List(children, clone_elem(ty)), clone_elem(ty))
            }
            Form::Rows(member) => {
                let fallback = get(o.parts[0]);
                for &arg in g.bindings.get(member).into_iter().chain(
                    g.arguments
                        .iter()
                        .filter_map(|(m, id)| (m == member).then_some(id)),
                ) {
                    let given = get(arg);
                    if !given.list
                        || given.temporal != fallback.temporal
                        || !elem_sub(&given.elem, &fallback.elem)
                    {
                        return Err(error(
                            &g.nodes[arg].at,
                            "binding does not match the list type",
                        ));
                    }
                }
                (
                    Node::Given(member.1, Some(children[0])),
                    clone_elem(&fallback.elem),
                )
            }
            Form::Binder(operand) | Form::OuterBinder(operand, _) => {
                let list = get(*operand);
                if !list.list {
                    return Err(error(&o.at, "expected a list operand"));
                }
                let depth = match o.form {
                    Form::OuterBinder(_, depth) => depth,
                    _ => 0,
                };
                (Node::Binder(depth), clone_elem(&list.elem))
            }
            Form::Unique(..) => (Node::Unique(children[0]), Elem::Boolean),
            Form::Index(..) => {
                let Ty::List(elem) = callee(&get(o.parts[0]).ty()) else {
                    return Err(error(&o.at, "expected a list to index"));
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
                    let part = key_part_of(&key.elem)
                        .ok_or_else(|| error(&o.at, "invalid key field type"))?;
                    let actual = get(arg);
                    if actual.list
                        || actual.temporal != key.temporal
                        || !elem_sub(&actual.elem, &key_part_elem(&part))
                    {
                        return Err(error(
                            &g.nodes[arg].at,
                            "find argument differs from key type",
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
                    return Err(error(&o.at, "expected a list"));
                }
                let operand = children[0];
                let item = || clone_elem(&list.elem);
                match o.form {
                    Form::First => (Node::First(operand), item()),
                    Form::Last => (Node::Last(operand), item()),
                    _ => {
                        let body = get(o.parts[1]);
                        if body.list {
                            return Err(error(&o.at, "expected a scalar row expression"));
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
                            (Form::Product, Elem::Number) => {
                                (Node::Product(operand, arg), Elem::Number)
                            }
                            (Form::Top, Elem::Number) => (Node::Top(operand, arg), item()),
                            (Form::Find, Elem::Boolean) => (Node::Find(operand, arg), item()),
                            (Form::Filter, Elem::Boolean) => (Node::Filter(operand, arg), item()),
                            (Form::Any, Elem::Boolean) => (Node::Any(operand, arg), Elem::Boolean),
                            (Form::All, Elem::Boolean) => (Node::All(operand, arg), Elem::Boolean),
                            (Form::Sort(desc), _) => (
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
                            _ => return Err(error(&o.at, "incompatible row expression")),
                        }
                    }
                }
            }
            Form::Boolean(v) => (Node::Boolean(*v), Elem::Boolean),
            Form::Text(s) => (Node::Text(s.clone()), Elem::Text),
            Form::Across(ds, label) => {
                let first = get(g.roots[&(ds[0], *label)]);
                if ds.iter().any(|&d| {
                    let t = get(g.roots[&(d, *label)]);
                    t.temporal != first.temporal
                        || t.list != first.list
                        || !lemma_core::ir::syntax::same_elem(&first.elem, &t.elem)
                }) {
                    return Err(error(
                        &o.at,
                        "selected versions need one common result type",
                    ));
                }
                (
                    Node::Project(children[0], *label, ds.clone(), first.ty()),
                    clone_elem(&first.elem),
                )
            }
            Form::Uncovered(ds) => (
                Node::Violate(
                    lemma_core::goal::NO_VERSION_IN_FORCE,
                    vec![],
                    Ty::Elem(Elem::Inst(ds.clone())),
                ),
                Elem::Inst(ds.clone()),
            ),
            Form::Selection(ds, key) => {
                if get(*key).temporal != Temporal::Date {
                    return Err(error(&o.at, "expected a date for the effective selection"));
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
                let mut branches = Vec::new();
                for (pair, args) in o.parts[1..]
                    .chunks_exact(2)
                    .zip(children[1..].chunks_exact(2))
                {
                    let guard = get(pair[0]);
                    let value = get(pair[1]);
                    if guard.list || !matches!(guard.elem, Elem::Boolean) {
                        return Err(error(
                            &g.nodes[pair[0]].at,
                            "unless requires a boolean condition",
                        ));
                    }
                    if value.temporal != default.temporal
                        || value.list != default.list
                        || !elem_sub(&value.elem, &default.elem)
                    {
                        return Err(error(
                            &g.nodes[pair[1]].at,
                            "branch result differs from the rule type",
                        ));
                    }
                    branches.push(Branch {
                        condition: args[0],
                        value: args[1],
                    });
                }
                (
                    Node::Choose(children[0], branches, default.ty()),
                    clone_elem(&default.elem),
                )
            }
            Form::Junction(op) => {
                for &p in &o.parts {
                    if get(p).list || !matches!(get(p).elem, Elem::Boolean) {
                        return Err(error(&g.nodes[p].at, "logical operands must be boolean"));
                    }
                }
                (
                    match op {
                        crate::parsing::LogicalConnective::And => Node::And(children),
                        crate::parsing::LogicalConnective::Or => Node::Or(children),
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
                        "Cannot use 'as number' on measure values without an explicit unit"
                    };
                    return Err(error(&o.at, advice));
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
                    return Err(error(&o.at, message));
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
                    return Err(error(&o.at, "rounding without a step requires a number"));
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
                for &arg in g.bindings.get(member).into_iter().chain(
                    g.arguments
                        .iter()
                        .filter_map(|(m, id)| (m == member).then_some(id)),
                ) {
                    if get(arg).temporal != date
                        || get(arg).list
                        || !elem_sub(&get(arg).elem, &elem)
                    {
                        return Err(error(
                            &g.nodes[arg].at,
                            input_mismatch("binding", &elem, date),
                        ));
                    }
                }
                if o.parts
                    .iter()
                    .any(|&p| get(p).temporal != date || !elem_sub(&get(p).elem, &elem))
                {
                    return Err(error(&o.at, input_mismatch("fallback", &elem, date)));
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
        resources: &crate::ResourceLimits,
        remaining: &mut usize,
        calendar_start: usize,
        names: &mut BTreeMap<usize, String>,
        reserved: usize,
    ) -> Result<(usize, Vec<Span>), Error> {
        let mut occurrences = Vec::new();
        let mut stack = vec![id];
        let mut calls = Vec::new();
        while let Some(j) = stack.pop() {
            let o = &self.g.nodes[j];
            if *remaining == 0 || occurrences.len() >= resources.max_normalized_expression_nodes {
                return Err(error(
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
                    names.insert(app, format!("#calendar{app}"));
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
    limits: Limits,
    resources: &crate::ResourceLimits,
    formats: Option<&mut super::display::Formats>,
) -> Result<lemma_core::Admitted, Error> {
    if scopes.len() > resources.max_dag_specs || graph.nodes.len() > resources.max_expression_count
    {
        return Err(error(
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
        || graph.nodes.iter().any(|o| matches!(o.form, Form::Unit(_)));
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
                length: 0,
                total: 0,
                layer: 0,
            });
            units.push((name, size, root));
        }
    }
    let calendar_spec = crate::parsing::LemmaSpec::new("#calendar".into());
    let calendar_start = scopes.len();
    let mut scopes = scopes;
    let results = emit_nodes(
        &mut scopes,
        &calendar_spec,
        resources,
        limits.rows,
        &mut graph,
        &mut exprs,
        &mut annotations,
    )?;
    let mut formats = formats;
    if let Some(out) = formats.as_mut() {
        for (&name, &label) in &scopes[0].labels {
            if let Some(kind) = results[graph.roots[&(0, label)]]
                .as_ref()
                .and_then(Emitted::primitive_kind)
            {
                out.primitives.insert(name.to_owned(), kind);
            }
        }
    }
    for (&key, &id) in &graph.roots {
        if let (Some(out), Some(input)) = (
            formats.as_mut(),
            results[id]
                .as_ref()
                .and_then(|item| item.format_input.as_ref()),
        ) {
            out.inputs.insert(key, input.clone());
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
                endpoint = lemma_core::plan::types::range_elem(kind);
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
        let style = graph.dimension_format(&scopes, key.0, elem, boundary)?;
        if let (Some(out), Some(style)) = (formats.as_mut(), style) {
            let style = if matches!(item.elem, Elem::Range(_)) {
                Arc::new(super::Format::Range(Some(style.clone()), Some(style)))
            } else {
                style
            };
            out.styles.insert(key, style);
        }
    }
    if let Some(out) = formats {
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
        out.subjects.clone_from(&graph.about);
        out.formulas = super::formulas::Formulas::new(&scopes, &mut graph);
        for (id, result) in results.iter().enumerate() {
            if let Some(item) = result {
                let style = graph.formats.get(&id);
                if style.is_none() && item.format_input.is_none() {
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
        out.month = graph.measures.month;
        out.measure_names = graph.take_measure_names();
    }
    let mut messages = std::mem::take(&mut graph.messages)
        .into_iter()
        .collect::<Vec<_>>();
    messages.sort_by_key(|(_, id)| *id);
    let mut sources = Sources {
        messages: messages.into_iter().map(|(message, _)| message).collect(),
        selection: scopes[0].key,
        measures: temporal
            .then(|| program.clone())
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
                repository: s.repo.clone(),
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
                    || lemma_core::ir::syntax::same_elem(
                        &size.elem,
                        &graph.measures.element(u.measure),
                    ))
            {
                return Err(error(at, "expected a numeric unit size"));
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
                2 * s.labels.len(),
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
            .chain(&s.repository_rows)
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
        let ports = (0..graph.ports.get(&d).copied().unwrap_or_default())
            .map(|i| (2 * s.labels.len() + i, format!("#argument{i}")));
        for (label, name) in names
            .chain(derived)
            .chain(ports)
            .chain(graph.extra.remove(&d).into_iter().flatten())
        {
            if !name.starts_with("#supplied")
                && !name.starts_with("#bound")
                && !name.starts_with("#override")
                && s.open_fields.as_ref().is_some_and(|open| {
                    !open.contains(graph.about.get(&(d, label)).unwrap_or(&label))
                })
            {
                continue;
            }
            let id = graph.roots[&(d, label)];
            let result = results[id].as_ref().expect("BUG: each root was emitted");
            let configured = label.checked_sub(s.labels.len()).filter(|l| {
                s.templates.contains_key(l)
                    || s.repository_rows.contains(l)
                    || s.mapped_children.contains_key(l)
            });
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
                2 * s.labels.len(),
            )?;
            members.push(Member {
                label,
                about: graph
                    .about
                    .get(&(d, label))
                    .copied()
                    .or(configured)
                    .unwrap_or(label),
                ty: if let Form::Index(row, fields) = &graph.nodes[id].form {
                    let parts = fields
                        .iter()
                        .map(|&field| {
                            let key = results[graph.roots[&(*row, field)]]
                                .as_ref()
                                .expect("BUG: key member must be emitted");
                            key_part_of(&key.elem)
                                .ok_or_else(|| error(&graph.nodes[id].at, "invalid key field type"))
                        })
                        .collect::<Result<Vec<_>, _>>()?;
                    let Elem::Inst(defs) = &result.elem else {
                        return Err(error(
                            &graph.nodes[id].at,
                            "expected a list of instances for an index",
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
                || configured.is_some_and(|l| !graph.row_versions.contains_key(&s.rows[&l]))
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
    let program = Program {
        root: 0,
        definitions,
        measures: graph.measures.declarations(sources.measures.len()),
        exprs,
    };
    if results.iter().flatten().any(|r| r.list) {
        complete_list_totals(&program, &mut annotations, limits.rows, &sources.program)?;
    }
    let artifact = Artifact {
        program,
        annotations,
        limits,
        sources,
    }
    .admit(limits)
    .map_err(Error::Admission)?;
    if graph
        .range_checks
        .iter()
        .any(|group| !group.samples.is_empty())
    {
        // Unit reads in the validation expressions need Core's synthetic
        // size nodes. Only the original expression table belongs in the artifact.
        use lemma_core::eval::context::{Ctx, Prepared};
        let mut source = artifact.into_artifact();
        let count = source.program.exprs.nodes.len();
        let slots = source.program.exprs.slots.clone();
        let prepared = Prepared::new(source.program, source.annotations);
        check_constants(Ctx::new(&prepared, &Default::default()), &graph, &results)?;
        source.program = prepared.program;
        source.annotations = prepared.annotations;
        source.program.exprs.nodes.truncate(count);
        source.program.exprs.slots = slots;
        source.admit(limits).map_err(Error::Admission)
    } else {
        let source = artifact.artifact();
        let program = &source.program;
        let annotations = &source.annotations;
        let tables = lemma_core::eval::context::tables_of(program, annotations);
        check_constants(
            lemma_core::eval::context::Ctx {
                program,
                annotations,
                tables: &tables,
                request: &Default::default(),
            },
            &graph,
            &results,
        )?;
        Ok(artifact)
    }
}

// A list literal or projection can run in every enclosing frame. Updating
// its total can enlarge the frame count of a later application. Keep the
// tighter totals where Core already accepts a definition's evidence.
fn complete_list_totals(
    program: &Program,
    annotations: &mut Annotations,
    rows: usize,
    at: &Span,
) -> Result<(), Error> {
    use lemma_core::plan::{
        lengths::{frames_of_all, Lengths},
        occurrences::{definition_occurrences, roots_of},
        premises::Facts,
        AnnRef,
    };
    let facts = Facts::new(program, annotations);
    let defs = 0..program.definitions.len();
    let requests = defs
        .clone()
        .map(|d| facts.request_rows(program, d))
        .collect::<Vec<_>>();
    let limit = || error(at, "nested list expansion exceeds the platform limit");
    for _ in 0..=annotations.nodes.len() {
        let occs = defs
            .clone()
            .map(|d| definition_occurrences(program, annotations, d, 0))
            .collect::<Vec<_>>();
        let frames = frames_of_all(program, &occs, &requests, rows);
        let lengths = Lengths {
            program,
            annotations,
            apps: &facts.applications,
            rows,
        };
        let mut updates = BTreeMap::new();
        for (d, sites) in occs.iter().enumerate() {
            if roots_of(program, annotations, d)
                .iter()
                .all(|root| lengths.long(d, frames[d], root.expr, root.ann))
                && (0..program.definitions[d].members.len()).all(|i| lengths.total_ok(d, i))
            {
                continue;
            }
            for site in sites {
                let AnnRef::Node(id) = site.ann else {
                    unreachable!("BUG: each occurrence has an annotation")
                };
                let a = &annotations.nodes[id];
                let node = &program.exprs.nodes[site.expr];
                let count = frames[d].checked_add(site.frames).ok_or_else(limit)?;
                // Outside a list body a name may share its member's
                // total. A larger list elsewhere in the definition does
                // not multiply this request by the number of row frames.
                if !site.in_body
                    && matches!(node, Node::Name(_))
                    && lengths.long(d, count, site.expr, site.ann)
                {
                    continue;
                }
                let mut total = a.total as u128;
                if !matches!(node, Node::Given(..)) {
                    total = count.checked_mul(a.length as u128).ok_or_else(limit)?;
                }
                if let Node::Given(label, fb) = node {
                    if a.length > 0 {
                        let fallback = if fb.is_some() {
                            annotations.nodes[a.parts[0]].total
                        } else {
                            0
                        };
                        total = total.max(
                            lengths
                                .arg_total(d, *label)
                                .checked_add(rows as u128 + fallback as u128)
                                .ok_or_else(limit)?,
                        );
                    }
                }
                if total > a.total as u128 {
                    let n = usize::try_from(total).map_err(|_| limit())?;
                    let target = updates.entry(id).or_insert(n);
                    *target = (*target).max(n);
                }
            }
        }
        if updates.is_empty() {
            return Ok(());
        }
        for (id, total) in updates {
            annotations.nodes[id].total = total;
        }
    }
    Err(error(at, "cyclic list size dependencies"))
}

fn check_ranges(
    ctx: lemma_core::eval::context::Ctx,
    graph: &Graph,
    results: &[Option<Emitted>],
) -> Result<(), Error> {
    use super::keys::fixed;
    use crate::parsing::TypeConstraintCommand::{Lower, Maximum, Minimum, Upper};
    use lemma_core::eval::{
        cells::{is_bool_value, make_frame, make_instance, num_of, thunk_ready, value_num},
        heap::{meas_draft, number_draft, Arg, Draft, Heap},
        machine::run_place,
        orders::ordered_range,
        outcome::{Memo, Outcome, Place},
        outcomes::{apply_primitive, Primitive},
        reads,
    };
    use lemma_core::math::rationals::zero;

    fn greater(heap: &mut Heap, a: usize, b: usize) -> bool {
        let Primitive::Value(v) = apply_primitive(heap, Op::Gt, &[a, b]) else {
            unreachable!("BUG: comparing two fixed magnitudes")
        };
        is_bool_value(heap, v, true)
    }

    for group in &graph.range_checks {
        let (d, label) = group.field;
        let root = graph.roots[&group.field];
        let Some(input) = &results[root] else {
            continue;
        };
        let mut calendar_span = false;
        let mut heap = Heap::new();
        let zero = value_num(&mut heap, zero());
        let mut endpoints = (None, None);
        let mut widths = (None, None);
        let mut conditions = vec![];
        for &(command, bound, condition) in &group.checks {
            let Some(value) = fixed(graph, &mut heap, bound)? else {
                continue;
            };
            let at = &graph.nodes[bound].at;
            let width = matches!(command, Minimum | Maximum);
            let (lo, hi) = if width { &mut widths } else { &mut endpoints };
            if width && greater(&mut heap, zero, value) {
                return Err(error(at, "range minimum and maximum cannot be negative"));
            }
            match command {
                Lower | Minimum => {
                    if lo.is_none_or(|prior| greater(&mut heap, value, prior)) {
                        *lo = Some(value);
                    }
                }
                Upper | Maximum => {
                    if hi.is_none_or(|prior| greater(&mut heap, prior, value)) {
                        *hi = Some(value);
                    }
                }
                _ => unreachable!("BUG: expected a range constraint"),
            }
            if let (Some(a), Some(b)) = (*lo, *hi) {
                if greater(&mut heap, a, b) {
                    return Err(error(
                        at,
                        if width {
                            "range minimum exceeds maximum"
                        } else {
                            "range lower bound exceeds upper bound"
                        },
                    ));
                }
            }
            if width && input.temporal == lemma_core::Temporal::Date {
                calendar_span |= results[bound]
                    .as_ref()
                    .is_some_and(|b| graph.calendar_amount(b));
            }
            conditions.push((condition, command));
        }
        // A date span in completed months depends on the start of the
        // interval. Only fixed differences share the endpoints' scale.
        if let ((Some(lo), Some(hi)), (Some(minimum), _), false) =
            (endpoints, widths, calendar_span)
        {
            if let Primitive::Value(available) = apply_primitive(&mut heap, Op::Sub, &[hi, lo]) {
                if greater(&mut heap, minimum, available) {
                    return Err(error(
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
        let mut memo = Memo::new();
        for &(sample, source) in &group.samples {
            let node = &graph.nodes[sample];
            let mut endpoint = |id| -> Result<Option<usize>, Error> {
                let Some(value) = fixed(graph, &mut heap, id)? else {
                    return Ok(None);
                };
                Ok(Some(match kind {
                    RangeOf::Number => value,
                    RangeOf::Measure(m) => {
                        let amount = num_of(&heap, value).expect("BUG: numeric endpoint");
                        heap.intern(Draft::Amount(number_draft(&amount), meas_draft(m)))
                    }
                }))
            };
            let (Some(a), Some(b)) = (endpoint(node.parts[0])?, endpoint(node.parts[1])?) else {
                continue;
            };
            let range = ordered_range(&mut heap, a, b);
            let thunk = thunk_ready(&mut heap, range);
            let instance = make_instance(&mut heap, d, 0, vec![Arg { label, thunk }]);
            let frame = make_frame(&mut heap, instance, Some(group.checked));
            for &(condition, command) in &conditions {
                let Some(check) = &results[condition] else {
                    continue;
                };
                let place = Place {
                    frame,
                    expr: check.expr,
                };
                run_place(ctx, &mut heap, &mut memo, place);
                let outcome =
                    reads::get(&memo, place).expect("BUG: checked range condition has an outcome");
                if !matches!(outcome, Outcome::Val(value) if is_bool_value(&heap, value, false)) {
                    return Err(error(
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
fn check_constants(
    ctx: lemma_core::eval::context::Ctx,
    graph: &Graph,
    results: &[Option<Emitted>],
) -> Result<(), Error> {
    use lemma_core::eval::{
        cells::{make_frame, make_instance},
        heap::Heap,
        machine::run_place,
        outcome::{Memo, Outcome, Place},
    };
    use lemma_core::plan::occurrences::node_parts;
    let program = ctx.program;
    let nodes = &program.exprs.nodes;
    let mut closed = Vec::with_capacity(nodes.len());
    for node in nodes {
        let independent = match node {
            Node::Boolean(_) | Node::Text(_) | Node::Number(_) => true,
            Node::Prim(..)
            | Node::Range(..)
            | Node::Lower(_)
            | Node::Upper(_)
            | Node::Member(..)
            | Node::And(_)
            | Node::Or(_)
            | Node::Choose(..)
            | Node::List(..)
            | Node::Append(..)
            | Node::First(_)
            | Node::Last(_) => node_parts(node).into_iter().all(|i| closed[i]),
            _ => false,
        };
        closed.push(independent);
    }
    let mut checks = BTreeMap::new();
    for (o, emitted) in graph.nodes.iter().zip(results) {
        let Some(term) = emitted else { continue };
        if closed[term.expr] && matches!(nodes[term.expr], Node::Prim(..) | Node::Range(..)) {
            checks.entry(term.expr).or_insert(&o.at);
        }
    }
    if checks.is_empty() && graph.about.is_empty() {
        return Ok(());
    }
    check_ranges(ctx, graph, results)?;
    let mut heap = Heap::new();
    let mut memo = Memo::new();
    let mut violates = |d, owner, expr| {
        let instance = make_instance(&mut heap, d, 0, vec![]);
        let frame = make_frame(&mut heap, instance, owner);
        let place = Place { frame, expr };
        run_place(ctx, &mut heap, &mut memo, place);
        matches!(
            lemma_core::eval::reads::get(&memo, place)
                .expect("BUG: evaluated constant has an outcome"),
            Outcome::Violation(_)
        )
    };
    for (expr, at) in checks {
        if violates(program.root, None, expr) {
            return Err(error(
                at,
                "constant expression violates an operation requirement",
            ));
        }
    }
    // A shared subexpression needs one visit per checked member, even if
    // many paths through its validation expression reach the same node.
    let mut visited = vec![None; nodes.len()];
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
        let mut pending = vec![result.expr];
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
                | Node::Any(..) => pending.extend(node_parts(&nodes[i])),
                Node::Binder(_) => (),
                _ => {
                    fixed = false;
                    break;
                }
            }
        }
        if fixed && violates(d, Some(checked), result.expr) {
            return Err(error(
                &graph.nodes[raw].at,
                "literal fallback violates a declared requirement",
            ));
        }
    }
    Ok(())
}
