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
use std::collections::BTreeMap;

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
    let mut nodes = dependency_order(dependencies, roots, |i| g.nodes[i].at.clone())?;
    if !recursive.is_empty() {
        nodes.sort_by_key(|&i| groups[i]);
    }
    Ok(Ordering {
        nodes,
        recursive,
        groups,
    })
}

pub(crate) fn dependency_order(
    mut dependencies: Vec<Vec<usize>>,
    roots: impl IntoIterator<Item = usize>,
    span: impl Fn(usize) -> Span,
) -> Result<Vec<usize>, Error> {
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
                    return Err(Error::Cycle(
                        stack
                            .iter()
                            .skip_while(|&&i| i != dep)
                            .map(|&i| span(i))
                            .collect(),
                    ));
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
    expr: usize,
    ann: usize,
    elem: Elem,
    list: bool,
    temporal: Temporal,
}

impl Emitted {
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

fn temporal_type(elem: &Elem, time: bool) -> Temporal {
    if time {
        Temporal::Time
    } else if super::checks::calendar_input(elem) {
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
                return Ok((clone_elem(ty), temporal_type(ty, g.time_items.contains(&i))))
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
            | Form::Contains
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
        if let Form::Cast(d) = g.nodes[i].form {
            let value = g.nodes[i].parts[0];
            if let Elem::Range(_) = &get(value).elem {
                let target = get(g.nodes[i].parts[1]);
                let month = g.measures.month.is_some_and(|m| {
                    lemma_core::ir::syntax::same_elem(&target.elem, &super::units::dimension(m))
                });
                let at = g.nodes[i].at.clone();
                if month && (get(value).list || get(value).temporal != Temporal::Date) {
                    return Err(error(&at, "calendar spans require a date range"));
                }
                let first = g.nodes.len();
                let span = if month {
                    super::calendar::Calendar::new(g, d, i, scopes, calendar_spec)?.span()
                } else {
                    let lower = g.push(
                        &at,
                        Form::Endpoint(crate::parsing::RangeBound::Lower),
                        vec![value],
                    );
                    let upper = g.push(
                        &at,
                        Form::Endpoint(crate::parsing::RangeBound::Upper),
                        vec![value],
                    );
                    g.push(&at, Form::Primitive(Op::Sub), vec![upper, lower])
                };
                g.nodes[i].parts[0] = span;
                results.resize_with(g.nodes.len(), || None);
                pending.push(i);
                pending.extend((first..g.nodes.len()).rev());
                continue;
            }
        }
        if matches!(g.nodes[i].form, Form::Primitive(Op::ToNumber | Op::ToRatio)) {
            let range = g.nodes[i].parts[0];
            let to_number = matches!(g.nodes[i].form, Form::Primitive(Op::ToNumber));
            let ratio_range = matches!(get(range).elem, Elem::Range(RangeOf::Measure(Meas::Ratio)));
            if ratio_range || (to_number && matches!(get(range).elem, Elem::Range(RangeOf::Number)))
            {
                let at = g.nodes[i].at.clone();
                let first = g.nodes.len();
                let lo = g.push(
                    &at,
                    Form::Endpoint(crate::parsing::RangeBound::Lower),
                    vec![range],
                );
                let hi = g.push(
                    &at,
                    Form::Endpoint(crate::parsing::RangeBound::Upper),
                    vec![range],
                );
                if ratio_range && to_number {
                    let span = g.push(&at, Form::Primitive(Op::Sub), vec![hi, lo]);
                    g.nodes[i].parts = vec![span];
                } else {
                    g.nodes[i].parts = vec![hi, lo];
                    g.nodes[i].form = Form::Primitive(Op::Sub);
                }
                results.resize_with(g.nodes.len(), || None);
                pending.push(i);
                pending.extend((first..g.nodes.len()).rev());
                continue;
            }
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
            let right = get(args[1]);
            let calendar = g.measures.month.is_some_and(|m| {
                lemma_core::ir::syntax::same_elem(&right.elem, &super::units::dimension(m))
            });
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
                return Err(Error::Cycle(vec![o.at.clone(), g.nodes[root].at.clone()]));
            }
            let (elem, temporal) = recursive_type(g, &results, root)?;
            inferred = Some(temporal);
            (
                Node::Project(children[0], label, vec![d], Ty::Elem(clone_elem(&elem))),
                elem,
            )
        } else {
            Emission {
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
            Form::Given(m, _) => temporal_type(&elem, g.times.contains(&m)),
            Form::Items(_) => temporal_type(&elem, g.time_items.contains(&i)),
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
        results[i] = Some(Emitted {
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
    fn node(&self, i: usize, children: Vec<usize>) -> Result<(Node, Elem), Error> {
        let g = self.g;
        let o = &g.nodes[i];
        let get = |j| self.get(j);
        let (node, elem) = match &o.form {
            Form::Calendar(..) | Form::Additive(..) => unreachable!("BUG: unresolved arithmetic"),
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
                    return Err(error(&o.at, "incompatible unit dimension"));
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
                    return Err(error(&o.at, "incompatible range endpoints"));
                }
                let kind = match &left.elem {
                    Elem::Number => RangeOf::Number,
                    Elem::Measure(m) => RangeOf::Measure(lemma_core::plan::types::clone_meas(m)),
                    _ => return Err(error(&o.at, "expected numeric, amount or date endpoints")),
                };
                (Node::Range(children[0], children[1]), Elem::Range(kind))
            }
            Form::Endpoint(bound) => {
                let Elem::Range(kind) = &get(o.parts[0]).elem else {
                    return Err(error(&o.at, "expected a range"));
                };
                (
                    match bound {
                        crate::parsing::RangeBound::Lower => Node::Lower(children[0]),
                        crate::parsing::RangeBound::Upper => Node::Upper(children[0]),
                    },
                    lemma_core::plan::types::range_elem(kind),
                )
            }
            Form::Contains => {
                let x = get(o.parts[0]);
                let compatible = match get(o.parts[1]).elem {
                    Elem::Range(RangeOf::Number) => matches!(x.elem, Elem::Number),
                    Elem::Range(RangeOf::Measure(ref m)) => {
                        matches!(&x.elem,Elem::Measure(a) if lemma_core::ir::syntax::same_meas(a,m))
                            && x.temporal == get(o.parts[1]).temporal
                    }
                    _ => false,
                };
                if x.list || !compatible {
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
                                _ => temporal_type(ty, g.time_items.contains(&i)),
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
                    return Err(error(&o.at, "expected scalar operands"));
                }
                if o.parts.iter().any(|&p| get(p).temporal != Temporal::Plain)
                    && !(matches!(op, Op::Sub | Op::Is | Op::Gt | Op::Ge | Op::Lt | Op::Le)
                        && o.parts
                            .iter()
                            .all(|&p| get(p).temporal == get(o.parts[0]).temporal))
                {
                    return Err(error(
                        &o.at,
                        "dates can be compared or subtracted from one another",
                    ));
                }
                if matches!(op, Op::Round | Op::Floor | Op::Ceil)
                    && o.parts.len() == 1
                    && !matches!(get(o.parts[0]).elem, Elem::Number)
                {
                    return Err(error(&o.at, "rounding an amount requires an explicit step"));
                }
                if matches!(op, Op::ToRatio)
                    && matches!(get(o.parts[0]).elem, Elem::Measure(Meas::Ratio))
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
                let ty = op_type(*op, &args, &lits)
                    .ok_or_else(|| error(&o.at, "incompatible operands"))?;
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
                let date = temporal_type(&elem, g.times.contains(member));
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
                            "binding does not match the input type",
                        ));
                    }
                }
                if o.parts
                    .iter()
                    .any(|&p| get(p).temporal != date || !elem_sub(&get(p).elem, &elem))
                {
                    return Err(error(&o.at, "fallback does not match the input type"));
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
    let temporal = !graph.measures.spans.is_empty()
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
    for (d, s) in scopes.into_iter().enumerate() {
        let mut members = Vec::new();
        let mut src = DefinitionSource {
            identity: Identity {
                repository: s.repo,
                name: s.spec.name.clone(),
                effective_from: s.effective,
            },
            span: s.at,
            members: Default::default(),
            applications: graph.row_names.remove(&d).unwrap_or_default(),
            sizes: Default::default(),
        };
        let mut tables = Vec::new();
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
            tables.push(Table { measure: 0, rows });
        }
        let mut own = BTreeMap::<usize, Vec<UnitRow>>::new();
        for (name, u) in graph.measures.tables.remove(&d).into_iter().flatten() {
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
                && s.open_fields.as_ref().is_some_and(|open| {
                    !open.contains(graph.about.get(&(d, label)).unwrap_or(&label))
                })
            {
                continue;
            }
            let id = graph.roots[&(d, label)];
            let result = results[id].as_ref().expect("BUG: each root was emitted");
            let configured = label
                .checked_sub(s.labels.len())
                .filter(|l| s.templates.contains_key(l) || s.mapped_children.contains_key(l));
            let (expr, occurrences) = Emission {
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
            if (s.storage.is_none() && s.children.contains_key(&label))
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
    check_constants(artifact.artifact(), &graph, &results)?;
    Ok(artifact)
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

/// Only evaluate terms whose operands are independent of request and frame.
/// For a declared constraint the input itself can also be fixed by its literal
/// fallback. The generated check runs with that fallback in an empty request.
fn check_constants(
    artifact: &Artifact,
    graph: &Graph,
    results: &[Option<Emitted>],
) -> Result<(), Error> {
    use lemma_core::eval::{
        cells::{make_frame, make_instance},
        context::{tables_of, Ctx},
        heap::Heap,
        machine::run_place,
        outcome::{Memo, Outcome, Place},
        request::Request,
    };
    use lemma_core::plan::occurrences::node_parts;
    let program = &artifact.program;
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
    let annotations = &artifact.annotations;
    let tables = tables_of(program, annotations);
    let request = Request::new();
    let ctx = Ctx {
        program,
        annotations,
        tables: &tables,
        request: &request,
    };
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
