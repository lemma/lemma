//! Compile finite selection alternatives to a list. A conditional chooses
//! its continuation using the same guards and priority as the amount.
use super::{declarations, error, evidence, Artifact, Elem, Error, Form, Graph, Op, Scope, Span};
use crate::compiler::parsing::{LemmaSpec, ParseResult};
use crate::compiler::ResourceLimits;
use crate::compiler::{resolve, History};
use crate::runtime::math::rationals::from_i64;
use crate::DiagnosticKind as Code;
use std::collections::{BTreeMap, BTreeSet};

impl Graph {
    pub(super) fn application_arguments(&self) -> BTreeMap<super::MemberId, Vec<(usize, usize)>> {
        let mut bindings = BTreeMap::<_, Vec<_>>::new();
        for (app, o) in self.nodes.iter().enumerate() {
            if let Form::Application(d, _, labels) = &o.form {
                for (&label, &arg) in labels.iter().zip(&o.parts) {
                    bindings.entry((*d, label)).or_default().push((app, arg));
                }
            }
        }
        bindings
    }

    pub(super) fn member(&mut self, d: usize, label: usize, name: String, id: usize) {
        assert!(
            self.roots.insert((d, label), id).is_none(),
            "BUG: generated member label collision"
        );
        self.extra.entry(d).or_default().insert(label, name);
    }

    fn instant(&mut self, at: &Span, date: u64) -> usize {
        self.push(
            at,
            Form::Number(from_i64(date.try_into().expect("BUG: supported instant"))),
            vec![],
        )
    }

    pub(super) fn next_label(&self, scope: &Scope, d: usize) -> usize {
        let first = 2 * scope.labels.len();
        self.extra
            .get(&d)
            .and_then(|e| e.last_key_value())
            .map_or(first, |(&label, _)| first.max(label + 1))
    }

    pub(super) fn change_label(&self, scopes: &[Scope], defs: &[usize]) -> usize {
        defs.iter()
            .map(|&d| self.next_label(&scopes[d], d))
            .max()
            .expect("BUG: change has an owner")
    }

    // A change has the same lexical scope as the value whose demand it
    // describes. Project through the very same receiver, including row
    // binders, direct selections and dynamically chosen applications.
    pub(super) fn project_change(
        &mut self,
        scopes: &[Scope],
        at: &Span,
        receiver: usize,
        defs: &[usize],
        changes: &[usize],
        end: usize,
    ) -> usize {
        if changes.iter().all(|&id| id == end) {
            return end;
        }
        let label = self.change_label(scopes, defs);
        for (&d, &change) in defs.iter().zip(changes) {
            self.member(d, label, format!("#change{label}"), change);
        }
        self.push(at, Form::Across(defs.to_vec(), label), vec![receiver])
    }

    // A caller can replace a written default with the same value. Only
    // the request marker tells us whether its expression was consulted.
    pub(super) fn supplied_label(
        &mut self,
        scopes: &[Scope],
        at: &Span,
        (d, label): super::MemberId,
    ) -> usize {
        let name = format!("#supplied{label}");
        let existing = self
            .extra
            .get(&d)
            .and_then(|fields| fields.iter().find_map(|(&k, n)| (n == &name).then_some(k)));
        existing.unwrap_or_else(|| {
            let k = self.change_label(scopes, &[d]);
            let no = self.push(at, Form::Boolean(false), vec![]);
            let id = self.push(at, Form::Given((d, k), Some(Elem::Boolean)), vec![no]);
            self.member(d, k, name, id);
            k
        })
    }

    fn supplied(&mut self, scopes: &[Scope], at: &Span, (d, label): super::MemberId) -> usize {
        let k = self.supplied_label(scopes, at, (d, label));
        self.push(at, Form::Name((d, k)), vec![])
    }

    pub(super) fn change_port(
        &mut self,
        scopes: &[Scope],
        at: &Span,
        d: usize,
        arguments: &[(usize, usize)],
        fallback: Option<usize>,
    ) -> usize {
        self.auxiliary_port(scopes, at, d, arguments, fallback, false)
    }

    pub(super) fn auxiliary_port(
        &mut self,
        scopes: &[Scope],
        at: &Span,
        d: usize,
        arguments: &[(usize, usize)],
        fallback: Option<usize>,
        list: bool,
    ) -> usize {
        let label = self.change_label(scopes, &[d]);
        let key = (d, label);
        for &(app, change) in arguments {
            let node = &mut self.nodes[app];
            let Form::Application(_, _, labels) = &mut node.form else {
                unreachable!("BUG: a binding has an application")
            };
            labels.push(label);
            node.parts.push(change);
            self.arguments.push((key, change));
        }
        let port = if let Some(value) = fallback {
            self.push(
                at,
                if list {
                    Form::Rows(key)
                } else {
                    Form::Given(key, Some(Elem::Number))
                },
                vec![value],
            )
        } else {
            self.bindings.insert(key, arguments[0].1);
            self.push(at, Form::Argument(key), vec![])
        };
        self.member(d, label, format!("#change{label}"), port);
        self.push(at, Form::Name(key), vec![])
    }

    pub(super) fn list_count(&mut self, at: &Span, list: usize) -> usize {
        let one = self.instant(at, 1);
        self.push(at, Form::Sum, vec![list, one])
    }

    // Value-list predicates test the current element. A quantifier reads
    // an element iff its prefix did not decide the result. Counting never
    // forces a value, while sorting and filtering visit every element.
    fn read_changes(&mut self, i: usize, items: &[ElementChange], end: usize) -> usize {
        let at = &self.nodes[i].at.clone();
        let list = self.nodes[i].parts[0];
        let mut next = end;
        for &ElementChange { position, date } in items {
            let zero = self.instant(at, 0);
            let active = self.push(at, Form::Primitive(Op::Gt), vec![position, zero]);
            let read = match self.nodes[i].form {
                Form::First | Form::Last => {
                    let wanted = if matches!(self.nodes[i].form, Form::First) {
                        self.instant(at, 1)
                    } else {
                        self.list_count(at, list)
                    };
                    let selected = self.push(at, Form::Primitive(Op::Is), vec![position, wanted]);
                    self.push(at, Form::Choose, vec![end, selected, date])
                }
                Form::Any | Form::All => {
                    let any = matches!(self.nodes[i].form, Form::Any);
                    let one = self.instant(at, 1);
                    let before = self.push(at, Form::Primitive(Op::Sub), vec![position, one]);
                    let predicates = self.push(at, Form::Map, vec![list, self.nodes[i].parts[1]]);
                    let prefix = self.push(at, Form::Top, vec![predicates, before]);
                    let cond = self.push(at, Form::Binder(prefix, 0), vec![]);
                    let test = self.push(
                        at,
                        if any { Form::Any } else { Form::All },
                        vec![prefix, cond],
                    );
                    let branches = if any {
                        vec![date, test, end]
                    } else {
                        vec![end, test, date]
                    };
                    self.push(at, Form::Choose, branches)
                }
                _ => date,
            };
            let change = self.push(at, Form::Choose, vec![end, active, read]);
            next = self.earliest(at, next, change, end);
        }
        next
    }

    fn row_change(
        &mut self,
        at: &Span,
        list: usize,
        body: usize,
        dates: &ChangeDates,
        end: usize,
    ) -> usize {
        if body == end {
            return end;
        }
        if matches!(self.nodes[body].form, Form::Number(_)) {
            let yes = self.push(at, Form::Boolean(true), vec![]);
            let nonempty = self.push(at, Form::Any, vec![list, yes]);
            return self.push(at, Form::Choose, vec![end, nonempty, body]);
        }
        // A recursive aggregate can test each reachable date in order.
        // This avoids building and sorting a whole list at every level.
        if matches!(self.nodes[body].form, Form::Projection(_)) {
            let mut next = end;
            for date in self.change_dates(body, dates, end).into_values().rev() {
                let changes = self.push(at, Form::Primitive(Op::Is), vec![body, date]);
                let active = self.push(at, Form::Any, vec![list, changes]);
                next = self.push(at, Form::Choose, vec![next, active, date]);
            }
            return next;
        }
        let changes = self.push(at, Form::Map, vec![list, body]);
        let sentinel = self.push(at, Form::Items(Elem::Number), vec![end]);
        let stream = self.push(at, Form::Append, vec![changes, sentinel]);
        self.first_change(at, stream)
    }

    fn first_change(&mut self, at: &Span, stream: usize) -> usize {
        let item = self.push(at, Form::Binder(stream, 0), vec![]);
        let sorted = self.push(at, Form::Sort(false), vec![stream, item]);
        self.push(at, Form::First, vec![sorted])
    }

    // Only the result operands can produce a boundary. Probing dates
    // from unrelated selections would force a row's missing Boolean
    // even after that row had already established the earliest change.
    fn change_dates(&self, body: usize, dates: &ChangeDates, end: usize) -> BTreeMap<u64, usize> {
        let mut result = BTreeMap::new();
        let mut stack = vec![body];
        let mut seen = BTreeSet::new();
        while let Some(i) = stack.pop() {
            if i == end || !seen.insert(i) {
                continue;
            }
            let o = &self.nodes[i];
            match &o.form {
                Form::Number(_) => {
                    result.insert(dates.instants[&i], i);
                }
                Form::Name(m) => stack.push(self.roots[m]),
                Form::Projection(m) => stack.extend(&dates.recursive[m]),
                Form::Across(ds, label) => {
                    stack.extend(ds.iter().map(|&d| self.roots[&(d, *label)]))
                }
                Form::Given(m, _) | Form::Argument(m) => {
                    stack.extend(&o.parts);
                    stack.extend(
                        self.arguments
                            .iter()
                            .filter_map(|(key, arg)| (m == key).then_some(*arg)),
                    );
                }
                Form::Choose => stack.extend(o.parts.iter().step_by(2)),
                Form::First | Form::Sort(_) => stack.push(o.parts[0]),
                Form::Map => stack.push(o.parts[1]),
                Form::Append | Form::Items(_) => stack.extend(&o.parts),
                _ => unreachable!("BUG: a boundary has only dates as leaves"),
            }
        }
        result
    }

    // For each possible date, find the first row that either consults
    // that date or stops the quantifier. Map is lazy, so the suffix is
    // never forced. Appending end also handles a list with no match.
    fn quantified_change(
        &mut self,
        i: usize,
        body: usize,
        dates: &ChangeDates,
        end: usize,
    ) -> usize {
        let at = &self.nodes[i].at.clone();
        let list = self.nodes[i].parts[0];
        let condition = self.nodes[i].parts[1];
        let skip = self.instant(at, 0);
        let stop = if matches!(self.nodes[i].form, Form::Any) {
            vec![skip, condition, end]
        } else {
            vec![end, condition, skip]
        };
        let otherwise = self.push(at, Form::Choose, stop);
        let sentinel = self.push(at, Form::Items(Elem::Number), vec![end]);
        let mut next = end;
        for date in self.change_dates(body, dates, end).into_values().rev() {
            let changed = self.push(at, Form::Primitive(Op::Is), vec![body, date]);
            let event = self.push(at, Form::Choose, vec![otherwise, changed, date]);
            let events = self.push(at, Form::Map, vec![list, event]);
            let stream = self.push(at, Form::Append, vec![events, sentinel]);
            let item = self.push(at, Form::Binder(stream, 0), vec![]);
            let found = self.push(at, Form::Primitive(Op::Gt), vec![item, skip]);
            let first = self.push(at, Form::Find, vec![stream, found]);
            let active = self.push(at, Form::Primitive(Op::Is), vec![first, date]);
            next = self.push(at, Form::Choose, vec![next, active, date]);
        }
        next
    }

    fn earliest(&mut self, at: &Span, a: usize, b: usize, end: usize) -> usize {
        if a == b || b == end {
            return a;
        }
        if a == end {
            return b;
        }
        // Keep one occurrence per operand as a nested minimum grows.
        let pair = self.push(at, Form::Items(Elem::Number), vec![a, b]);
        self.first_change(at, pair)
    }
}

// A list thunk can change independently of its list's shape. Positions
// are one-based expressions, with zero denoting an absent element.
#[derive(Clone, Copy)]
struct ElementChange {
    position: usize,
    date: usize,
}

struct Snapshot {
    start: u64,
    root: usize,
    amount: usize,
    application: usize,
}

#[derive(Default)]
struct ChangeDates {
    instants: BTreeMap<usize, u64>,
    recursive: BTreeMap<super::MemberId, BTreeSet<usize>>,
}

pub(super) fn dependencies(
    g: &Graph,
    bindings: &BTreeMap<super::MemberId, Vec<(usize, usize)>>,
    mut stack: Vec<usize>,
) -> BTreeSet<usize> {
    let mut needed = BTreeSet::new();
    while let Some(i) = stack.pop() {
        if !needed.insert(i) {
            continue;
        }
        let o = &g.nodes[i];
        match &o.form {
            Form::Name(m) | Form::Projection(m) => stack.push(g.roots[m]),
            Form::Compound(_, fs) => {
                for (&receiver, (unit, _)) in o.parts.iter().zip(fs) {
                    stack.extend(g.measures.size_ids(receiver, unit));
                }
            }
            Form::NamedUnit(u) => stack.extend(g.measures.size_ids(o.parts[0], u)),
            Form::Across(ds, l) => stack.extend(ds.iter().map(|&d| g.roots[&(d, *l)])),
            Form::Given(m, _) | Form::Argument(m) => {
                stack.extend(bindings.get(m).into_iter().flatten().map(|&(_, arg)| arg));
            }
            Form::Index(d, fields) | Form::Unique(d, fields) => {
                stack.extend(fields.iter().map(|&l| g.roots[&(*d, l)]))
            }
            Form::Application(..) => continue,
            Form::Rows(..) if matches!(g.nodes[o.parts[0]].form, Form::Items(Elem::Inst(_))) => {
                continue
            }
            _ => {}
        }
        stack.extend(&o.parts);
    }
    needed
}

fn boundaries(
    g: &mut Graph,
    scopes: &[Scope],
    snapshots: &[Snapshot],
    end: usize,
    resources: &ResourceLimits,
) -> Result<Vec<usize>, Error> {
    let bindings = g.application_arguments();
    let order = evidence::order(g, scopes)?;
    let needed = dependencies(
        g,
        &bindings,
        snapshots
            .iter()
            .map(|s| g.roots[&(s.root, s.amount)])
            .collect(),
    );
    let unit_owners = g
        .measures
        .tables
        .iter()
        .flat_map(|(&d, units)| units.iter().map(move |(_, u)| (u.size, d)))
        .collect::<BTreeMap<_, _>>();
    let mut dates = vec![end; scopes.len()];
    let mut change_dates = ChangeDates::default();
    for (i, s) in scopes.iter().enumerate() {
        if let Some(next) = s.next {
            dates[i] = g.instant(&s.at, next);
            change_dates.instants.insert(dates[i], next);
        }
    }
    // A recursive projection reads the same change member on the child
    // row. Declare the label before lowering the body. If the cycle has
    // no reachable schedule, even a missing branch guard is irrelevant.
    let mut recursive_members = BTreeMap::new();
    for (&projection, &root) in &order.recursive {
        if !needed.contains(&projection) || recursive_members.contains_key(&root) {
            continue;
        }
        let Form::Projection((d, _)) = g.nodes[projection].form else {
            unreachable!("BUG: a recursive edge is a projection")
        };
        let possible = dependencies(g, &bindings, vec![root])
            .into_iter()
            .filter_map(|j| match g.nodes[j].form {
                Form::Application(target, ..) | Form::Projection((target, _))
                    if target != d && dates[target] != end =>
                {
                    Some(dates[target])
                }
                _ => None,
            })
            .collect::<BTreeSet<_>>();
        if !possible.is_empty() {
            let label = g.change_label(scopes, &[d]);
            g.extra
                .entry(d)
                .or_default()
                .insert(label, format!("#change{label}"));
            recursive_members.insert(root, (d, label));
            change_dates.recursive.insert((d, label), possible);
        }
    }
    let row_members = g
        .roots
        .iter()
        .filter_map(|(&m, &id)| matches!(g.nodes[id].form, Form::Rows(_)).then_some((id, m)))
        .collect::<BTreeMap<_, _>>();
    let mut elements = vec![Vec::<ElementChange>::new(); g.nodes.len()];
    let mut row_selection = BTreeMap::new();
    let mut until = vec![end; g.nodes.len()];
    for i in order.nodes.into_iter().filter(|i| needed.contains(i)) {
        let at = g.nodes[i].at.clone();
        if g.nodes.len() > resources.max_expression_count {
            return Err(error(
                Code::PlanningLimit,
                &at,
                "history discovery exceeds the expression limit",
            ));
        }
        let parts = g.nodes[i].parts.clone();
        until[i] = match &g.nodes[i].form {
            Form::Application(d, ..) => dates[*d],
            Form::Cast(_) => {
                let value = until[parts[0]];
                let unit = until[parts[1]];
                if unit == end || unit == value {
                    value
                } else {
                    // A cast on an amount keeps only the value. The typed
                    // lowering decides whether a unit size is actually read.
                    let reads = g.push(&at, Form::CastReadsUnit(i), vec![]);
                    let both = g.earliest(&at, value, unit, end);
                    g.push(&at, Form::Choose, vec![value, reads, both])
                }
            }
            Form::Compound(..) | Form::NamedUnit(_) => {
                let units = match &g.nodes[i].form {
                    Form::Compound(_, fs) => fs.iter().map(|(f, _)| *f).collect::<Vec<_>>(),
                    Form::NamedUnit(u) => vec![*u],
                    _ => unreachable!("BUG: a unit has size expressions"),
                };
                let mut next = end;
                for (receiver, unit) in parts.into_iter().zip(units) {
                    let change = if matches!(g.nodes[receiver].form, Form::SelfInstance(_)) {
                        until[unit.size]
                    } else {
                        let sizes = g.measures.size_ids(receiver, &unit);
                        let defs = sizes.iter().map(|id| unit_owners[id]).collect::<Vec<_>>();
                        let changes = sizes.iter().map(|&id| until[id]).collect::<Vec<_>>();
                        g.project_change(scopes, &at, receiver, &defs, &changes, end)
                    };
                    let unit = g.earliest(&at, until[receiver], change, end);
                    next = g.earliest(&at, next, unit, end);
                }
                next
            }
            Form::Given(m, _) | Form::Argument(m) => {
                let m = *m;
                let bound = g.bindings.contains_key(&m);
                let mut fallback = end;
                if !bound {
                    if let Some(&value) = parts.first().filter(|&&id| until[id] != end) {
                        let supplied = g.supplied(scopes, &at, m);
                        fallback = g.push(&at, Form::Choose, vec![until[value], supplied, end]);
                    }
                }
                if let Some(args) = bindings.get(&m) {
                    let changes = args
                        .iter()
                        .map(|&(app, arg)| (app, until[arg]))
                        .collect::<Vec<_>>();
                    let count = args
                        .iter()
                        .map(|&(_, arg)| elements[arg].len())
                        .max()
                        .expect("BUG: bound argument has an application");
                    for index in 0..count {
                        let zero = g.instant(&at, 0);
                        let mut positions = Vec::new();
                        let mut dates = Vec::new();
                        for &(app, arg) in args {
                            let item = elements[arg].get(index);
                            positions.push((app, item.map_or(zero, |e| e.position)));
                            dates.push((app, item.map_or(end, |e| e.date)));
                        }
                        let position =
                            g.change_port(scopes, &at, m.0, &positions, (!bound).then_some(zero));
                        let date = g.change_port(scopes, &at, m.0, &dates, (!bound).then_some(end));
                        elements[i].push(ElementChange { position, date });
                    }
                    let first = changes[0].1;
                    if changes.iter().all(|&(_, change)| change == first)
                        && (first == fallback
                            || (bound && matches!(g.nodes[first].form, Form::Number(_))))
                    {
                        first
                    } else {
                        g.change_port(scopes, &at, m.0, &changes, (!bound).then_some(fallback))
                    }
                } else {
                    fallback
                }
            }
            Form::Name(m) => {
                let root = g.roots[m];
                elements[i] = elements[root].clone();
                until[root]
            }
            Form::Across(ds, l) => {
                let defs = ds.clone();
                let changes = defs
                    .iter()
                    .map(|&d| until[g.roots[&(d, *l)]])
                    .collect::<Vec<_>>();
                let next = g.project_change(scopes, &at, parts[0], &defs, &changes, end);
                let mut source = until[parts[0]];
                if matches!(
                    g.nodes[parts[0]].form,
                    Form::Binder(..) | Form::First | Form::Last | Form::Lookup
                ) {
                    let pin = row_selection[&defs];
                    source = g.earliest(&at, source, pin, end);
                }
                g.earliest(&at, source, next, end)
            }
            Form::Items(_) | Form::AddedItems(_) => {
                for (offset, &item) in parts.iter().enumerate() {
                    if until[item] != end {
                        let position = g.instant(&at, (offset + 1) as u64);
                        elements[i].push(ElementChange {
                            position,
                            date: until[item],
                        });
                    }
                }
                end
            }
            Form::Rows(_) => {
                let fallback = parts[0];
                if !elements[fallback].is_empty() {
                    let supplied = g.supplied(scopes, &at, row_members[&i]);
                    let zero = g.instant(&at, 0);
                    for item in elements[fallback].clone() {
                        let position =
                            g.push(&at, Form::Choose, vec![item.position, supplied, zero]);
                        elements[i].push(ElementChange {
                            position,
                            date: item.date,
                        });
                    }
                }
                end
            }
            Form::Append => {
                elements[i] = elements[parts[0]].clone();
                if !elements[parts[1]].is_empty() {
                    let count = g.list_count(&at, parts[0]);
                    for item in elements[parts[1]].clone() {
                        let position =
                            g.push(&at, Form::Primitive(Op::Add), vec![count, item.position]);
                        elements[i].push(ElementChange {
                            position,
                            date: item.date,
                        });
                    }
                }
                g.earliest(&at, until[parts[0]], until[parts[1]], end)
            }
            Form::Top => {
                if !elements[parts[0]].is_empty() {
                    let n = g.list_count(&at, i);
                    let zero = g.instant(&at, 0);
                    for item in elements[parts[0]].clone() {
                        let beyond = g.push(&at, Form::Primitive(Op::Gt), vec![item.position, n]);
                        let position = g.push(&at, Form::Choose, vec![item.position, beyond, zero]);
                        elements[i].push(ElementChange {
                            position,
                            date: item.date,
                        });
                    }
                }
                g.earliest(&at, until[parts[0]], until[parts[1]], end)
            }
            Form::First | Form::Last => {
                let change = g.read_changes(i, &elements[parts[0]], end);
                g.earliest(&at, until[parts[0]], change, end)
            }
            Form::Projection(_) if order.recursive.contains_key(&i) => {
                let receiver = parts[0];
                if let Some(&member) = recursive_members.get(&order.recursive[&i]) {
                    let child = g.push(&at, Form::Projection(member), vec![receiver]);
                    g.earliest(&at, until[receiver], child, end)
                } else {
                    until[receiver]
                }
            }
            Form::Projection(m) => {
                let m = *m;
                let d = m.0;
                for item in elements[g.roots[&m]].clone() {
                    let position =
                        g.project_change(scopes, &at, parts[0], &[d], &[item.position], end);
                    let date = g.project_change(scopes, &at, parts[0], &[d], &[item.date], end);
                    elements[i].push(ElementChange { position, date });
                }
                let mut next = until[g.roots[&m]];
                if matches!(
                    g.nodes[parts[0]].form,
                    Form::Binder(..) | Form::First | Form::Last | Form::Lookup
                ) {
                    next = g.earliest(&at, dates[d], next, end);
                }
                let next = g.project_change(scopes, &at, parts[0], &[d], &[next], end);
                g.earliest(&at, until[parts[0]], next, end)
            }
            Form::Index(d, fields) | Form::Unique(d, fields) => {
                let d = *d;
                let changes = fields
                    .iter()
                    .map(|&l| until[g.roots[&(d, l)]])
                    .collect::<Vec<_>>();
                let item = g.push(&at, Form::Binder(parts[0], 0), vec![]);
                let mut body = if let Some(defs) = g.row_versions.get(&d) {
                    row_selection[defs]
                } else {
                    dates[d]
                };
                for change in changes {
                    let field = g.project_change(scopes, &at, item, &[d], &[change], end);
                    body = g.earliest(&at, body, field, end);
                }
                let next = g.row_change(&at, parts[0], body, &change_dates, end);
                g.earliest(&at, until[parts[0]], next, end)
            }
            // Mapping a configured row only creates a thunk. Its
            // application is consulted by the projection that forces it.
            Form::Map
                if matches!(
                    g.nodes[parts[1]].form,
                    Form::Application(..) | Form::Selection(..)
                ) =>
            {
                if let Form::Selection(defs, _) = &g.nodes[parts[1]].form {
                    row_selection.insert(defs.clone(), until[parts[1]]);
                }
                until[parts[0]]
            }
            Form::Sum
            | Form::Product
            | Form::Any
            | Form::All
            | Form::Sort(_)
            | Form::Filter
            | Form::Map => {
                let list = parts[0];
                let body = until[parts[1]];
                let mut source = until[list];
                let count = matches!(g.nodes[i].form, Form::Sum)
                    && matches!(g.nodes[parts[1]].form, Form::Number(_));
                if !count && !elements[list].is_empty() {
                    let change = g.read_changes(i, &elements[list], end);
                    source = g.earliest(&at, source, change, end);
                }
                if body == end || body == source {
                    source
                } else {
                    let change = if matches!(g.nodes[i].form, Form::Any | Form::All)
                        && !matches!(g.nodes[body].form, Form::Number(_))
                    {
                        g.quantified_change(i, body, &change_dates, end)
                    } else {
                        g.row_change(&at, list, body, &change_dates, end)
                    };
                    g.earliest(&at, source, change, end)
                }
            }
            Form::Choose => {
                // Keep one pair per possible element, even when many
                // branches select the same underlying list.
                let count = parts
                    .iter()
                    .step_by(2)
                    .map(|&p| elements[p].len())
                    .max()
                    .expect("BUG: a choice has a default");
                for index in 0..count {
                    let zero = g.instant(&at, 0);
                    let mut positions = parts.clone();
                    let mut dates = parts.clone();
                    for k in (0..parts.len()).step_by(2) {
                        let item = elements[parts[k]].get(index);
                        positions[k] = item.map_or(zero, |e| e.position);
                        dates[k] = item.map_or(end, |e| e.date);
                    }
                    let position = g.push(&at, Form::Choose, positions);
                    let date = g.push(&at, Form::Choose, dates);
                    elements[i].push(ElementChange { position, date });
                }
                let mut next = until[parts[0]];
                for pair in parts[1..].chunks_exact(2) {
                    let cond = pair[0];
                    let yes = until[pair[1]];
                    if next != yes {
                        next = g.push(&at, Form::Choose, vec![next, cond, yes]);
                    }
                    next = g.earliest(&at, next, until[cond], end);
                }
                next
            }
            Form::Junction(op) => {
                // A decisive operand still contributes its own next change.
                // Only the suffix after it becomes irrelevant.
                let and = matches!(op, crate::compiler::parsing::LogicalConnective::And);
                let mut next = end;
                for part in parts.into_iter().rev() {
                    let change = until[part];
                    if next == end || next == change {
                        next = change;
                        continue;
                    }
                    let branches = if and {
                        vec![end, part, next]
                    } else {
                        vec![next, part, end]
                    };
                    let suffix = g.push(&at, Form::Choose, branches);
                    next = g.earliest(&at, change, suffix, end);
                }
                next
            }
            _ => parts
                .iter()
                .fold(end, |n, &p| g.earliest(&at, n, until[p], end)),
        };
        if let Some(&member) = recursive_members.get(&i) {
            assert!(
                g.roots.insert(member, until[i]).is_none(),
                "BUG: recursive history label collision"
            );
            until[i] = g.push(&at, Form::Name(member), vec![]);
        }
    }
    Ok(snapshots
        .iter()
        .map(|s| {
            let at = &scopes[s.root].at;
            let change = until[g.roots[&(s.root, s.amount)]];
            let next = g.project_change(scopes, at, s.application, &[s.root], &[change], end);
            let next = g.earliest(at, dates[s.root], next, end);
            if matches!(g.nodes[next].form, Form::Number(_)) {
                return next;
            }
            let label = g.extra.entry(0).or_default().len();
            g.member(0, label, format!("#boundary{label}"), next);
            g.push(at, Form::Name((0, label)), vec![])
        })
        .collect())
}

pub(crate) fn compile(
    parsed: ParseResult,
    text: &str,
    program: Span,
    h: History,
    additional: &[crate::compiler::HistoryOutput],
    resources: &ResourceLimits,
) -> Result<Artifact, Error> {
    if h.selection.instant >= h.end || h.end > resolve::END {
        return Err(error(
            Code::InvalidHistory,
            &program,
            "history needs a nonempty interval within the supported dates",
        ));
    }
    let wrapper = LemmaSpec::new(format!("{}#history", h.selection.name));
    let period = LemmaSpec::new(format!("{}#period", h.selection.name));
    let mut scopes = Vec::new();
    for spec in [&wrapper, &period] {
        scopes.push(Scope::new(
            spec,
            h.selection.book.map(str::to_owned),
            None,
            &program,
            None,
            h.selection.instant,
        )?);
    }
    let mut roots = Vec::new();
    let mut selection = h.selection;
    let catalog = resolve::user_catalog(parsed, text, &program, None)?;
    let first = resolve::first_covered(&catalog, &program, selection)?;
    let mut resolution = resolve::Resolution::new(&catalog);
    let uncovered = first > selection.instant;
    selection.instant = first;
    let mut count = 0;
    // Even a wholly uncovered interval needs a definition to type the
    // requested contribution. No application of it is consulted.
    while selection.instant < h.end || roots.is_empty() {
        let mut batch = resolve::resolve_catalog(
            &mut resolution,
            &program,
            selection,
            resources,
            resolve::RootSelection::HistoryPeriod,
        )?;
        let offset = scopes.len();
        if batch.len() + offset > resources.max_dag_specs {
            return Err(error(
                Code::PlanningLimit,
                &program,
                "expanded history exceeds the spec limit",
            ));
        }
        let mut next = h.end;
        // A root change is unconditional. No descendant change at or
        // after it can shorten the current period, even if a guard
        // deciding whether to read that descendant is still missing.
        let root_end = batch[0].next.map_or(h.end, |t| t.min(h.end));
        for (index, scope) in batch.iter_mut().enumerate() {
            count += scope.labels.len();
            if count > resources.max_expression_count {
                return Err(error(
                    Code::PlanningLimit,
                    &scope.at,
                    "history exceeds the expression limit",
                ));
            }
            scope.shift(offset);
            let limit = if index == 0 { h.end } else { root_end };
            scope.next = scope.next.filter(|&t| t < limit);
            next = next.min(scope.next.unwrap_or(h.end));
        }
        roots.push((selection.instant, offset));
        scopes.extend(batch);
        selection.instant = next;
    }
    let mut g = declarations(&scopes)?;
    let mut shared = BTreeMap::new();
    for &name in h.shared {
        let d = roots[0].1;
        let l = *scopes[d].labels.get(name).ok_or_else(|| {
            error(
                Code::InvalidHistory,
                &program,
                format!("Unknown shared input '{name}'."),
            )
        })?;
        let Form::Given(_, Some(ref elem)) = g.nodes[g.roots[&(d, l)]].form else {
            return Err(error(
                Code::InvalidHistory,
                &program,
                "Shared inputs require declared scalar data types.",
            ));
        };
        let m = shared.len();
        if g.durations.contains(&(d, l)) {
            g.durations.insert((0, m));
        }
        if g.times.contains(&(d, l)) {
            g.times.insert((0, m));
        }
        let given = g.push(
            &program,
            Form::Given((0, m), Some(crate::runtime::plan::types::clone_elem(elem))),
            vec![],
        );
        if shared.insert(name, m).is_some() || matches!(name, "periods" | "total") {
            return Err(error(
                Code::InvalidHistory,
                &program,
                format!("duplicate history field {name}"),
            ));
        }
        g.member(0, m, name.to_owned(), given);
    }
    let mut snapshots = Vec::new();
    for (start, d) in roots {
        let s = &scopes[d];
        let mut labels = Vec::new();
        let mut args = Vec::new();
        for (&name, &m) in &shared {
            let &l = s.labels.get(name).ok_or_else(|| {
                error(
                    Code::InvalidHistory,
                    &s.at,
                    format!("missing shared input {name}"),
                )
            })?;
            let o = &g.nodes[g.roots[&(d, l)]];
            if !matches!(o.form, Form::Given(..)) || !o.parts.is_empty() {
                return Err(error(
                    Code::InvalidHistory,
                    &o.at,
                    "shared inputs must be open without a fallback",
                ));
            }
            let arg = g.push(&s.at, Form::Name((0, m)), vec![]);
            g.bindings.insert((d, l), arg);
            labels.push(l);
            args.push(arg);
        }
        let label = g.extra.entry(0).or_default().len();
        let app = g.push(&s.at, Form::Application(d, label, labels), args);
        let application = if uncovered {
            // Type the contribution without publishing an input path
            // for a row that cannot be discovered.
            app
        } else {
            let name = format!("{}@{start}", s.spec.name);
            g.row_names
                .entry(0)
                .or_default()
                .insert(label, name.clone());
            g.member(0, label, name, app);
            g.push(&s.at, Form::Name((0, label)), vec![])
        };
        snapshots.push((start, d, application));
    }
    g.share_inputs(&scopes)?;
    let end = g.instant(&program, h.end);

    let primary = crate::compiler::HistoryOutput {
        rule: h.rule,
        periods: "periods",
        total: "total",
    };
    scopes[0]
        .labels
        .extend(shared.iter().map(|(&name, &l)| (name, l)));
    // Lower each shared dependency's change expression once. Each output
    // still follows only its own guards and has its own continuation.
    let outputs = std::iter::once(primary).chain(additional.iter().copied());
    let mut contributions = Vec::new();
    if snapshots.len() > resources.max_expression_count / (additional.len() + 1) {
        return Err(error(
            Code::PlanningLimit,
            &program,
            "history exceeds the expression limit",
        ));
    }
    for output in outputs.clone() {
        for &(start, root, application) in &snapshots {
            let scope = &scopes[root];
            let amount = *scope.labels.get(output.rule).ok_or_else(|| {
                error(
                    Code::InvalidHistory,
                    &scope.at,
                    format!("missing contribution {}", output.rule),
                )
            })?;
            contributions.push(Snapshot {
                start,
                root,
                application,
                amount,
            });
        }
    }
    let dates = if uncovered {
        None
    } else {
        Some(boundaries(&mut g, &scopes, &contributions, end, resources)?)
    };
    let width = snapshots.len();
    for (index, output) in outputs.enumerate() {
        let range = index * width..(index + 1) * width;
        let snapshots = &contributions[range.clone()];
        for name in [output.periods, output.total] {
            if name.trim().is_empty()
                || name.contains(['#', '@', '.'])
                || scopes[0].labels.contains_key(name)
                || output.periods == output.total
            {
                return Err(error(
                    Code::InvalidHistory,
                    &program,
                    format!("History output '{name}' is invalid or declared more than once."),
                ));
            }
        }
        let row = if scopes[1].labels.is_empty() {
            1
        } else {
            if scopes.len() >= resources.max_dag_specs {
                return Err(error(
                    Code::PlanningLimit,
                    &program,
                    "expanded history exceeds the spec limit",
                ));
            }
            let i = scopes.len();
            scopes.push(Scope::new(
                &period,
                h.selection.book.map(str::to_owned),
                None,
                &program,
                None,
                h.selection.instant,
            )?);
            i
        };
        let versions = Elem::Inst(snapshots.iter().map(|s| s.root).collect());
        for (label, name, ty) in [
            (0, "start", Elem::Number),
            (1, "end", Elem::Number),
            (3, "version", versions),
        ] {
            scopes[row].labels.insert(name, label);
            let id = g.push(&program, Form::Given((row, label), Some(ty)), vec![]);
            g.member(row, label, name.into(), id);
        }
        let start = g.push(&program, Form::Name((row, 0)), vec![]);
        let stop = g.push(&program, Form::Name((row, 1)), vec![]);
        let micros = g.duration_unit(row, &program, 1);
        let from = g.push(&program, Form::Date, vec![start, micros]);
        let to = g.push(&program, Form::Date, vec![stop, micros]);
        let span = g.push(&program, Form::Range, vec![from, to]);
        scopes[row].labels.insert("period", 4);
        g.member(row, 4, "period".into(), span);

        scopes[row].labels.insert("amount", 2);
        let contribution = g.push(&program, Form::Argument((row, 2)), vec![]);
        g.member(row, 2, "amount".into(), contribution);
        scopes[row].alternatives.insert(
            3,
            snapshots.iter().map(|s| (Some(s.start), s.root)).collect(),
        );
        g.history_rules.insert(row, output.rule.to_owned());
        let list = if let Some(dates) = &dates {
            let dates = dates[range].iter().copied();
            // A continuation can only refer to strictly later starts. Each alternative
            // is a lazy named list, so skipped periods contribute no rows or reads.
            let mut tails = Vec::new();
            for (s, next) in snapshots.iter().zip(dates).rev() {
                let at = &scopes[s.root].at.clone();
                let start = g.instant(at, s.start);
                let amount = g.push(
                    at,
                    Form::Projection((s.root, s.amount)),
                    vec![s.application],
                );
                let args = vec![start, next, amount, s.application];
                for (l, &arg) in args.iter().enumerate() {
                    if l == 2 {
                        g.bindings.entry((row, l)).or_insert(arg);
                    }
                    g.arguments.push(((row, l), arg));
                }
                let app = g.row_names[&0].len() + shared.len();
                g.row_names
                    .entry(0)
                    .or_default()
                    .insert(app, format!("{}@{}", output.periods, s.start));
                let item = g.push(at, Form::Application(row, app, vec![0, 1, 2, 3]), args);
                let mut list = g.push(at, Form::Items(Elem::Inst(vec![row])), vec![item]);
                if next != end {
                    let mut branches = vec![g.push(at, Form::Items(Elem::Inst(vec![row])), vec![])];
                    if g.nodes.len() + tails.len() > resources.max_expression_count {
                        return Err(error(
                            Code::PlanningLimit,
                            at,
                            "history continuations exceed the expression limit",
                        ));
                    }
                    for &(date, tail) in &tails {
                        let test = g.push(at, Form::Primitive(Op::Is), vec![next, date]);
                        branches.extend([test, tail]);
                    }
                    let rest = g.push(at, Form::Choose, branches);
                    list = g.push(at, Form::Append, vec![list, rest]);
                }
                let label = g.extra.entry(0).or_default().len();
                let name = if s.start == first {
                    scopes[0].labels.insert(output.periods, label);
                    scopes[0].rows.insert(label, row);
                    output.periods.into()
                } else {
                    format!("#tail{}@{}", output.periods, s.start)
                };
                g.member(0, label, name, list);
                let tail = g.push(at, Form::Name((0, label)), vec![]);
                tails.push((start, tail));
            }
            tails.last().expect("BUG: nonempty interval").1
        } else {
            for s in snapshots {
                let amount = g.push(
                    &scopes[s.root].at,
                    Form::Projection((s.root, s.amount)),
                    vec![s.application],
                );
                g.bindings.entry((row, 2)).or_insert(amount);
                g.arguments.push(((row, 2), amount));
            }
            let lower = g.date(0, &program, h.selection.instant);
            let ty = g.push(&program, Form::Items(Elem::Inst(vec![row])), vec![]);
            let failure = g.push(
                &program,
                Form::Violation(crate::runtime::goal::VERSIONS_DO_NOT_COVER, ty),
                vec![lower],
            );
            let label = g.extra.entry(0).or_default().len();
            g.member(0, label, output.periods.into(), failure);
            scopes[0].labels.insert(output.periods, label);
            scopes[0].rows.insert(label, row);
            g.push(&program, Form::Name((0, label)), vec![])
        };
        let binder = g.push(&program, Form::Binder(list, 0), vec![]);
        let value = g.push(&program, Form::Projection((row, 2)), vec![binder]);
        let sum = g.push(&program, Form::Sum, vec![list, value]);
        let total = g.extra[&0].len();
        g.member(0, total, output.total.into(), sum);
        scopes[0].labels.insert(output.total, total);
    }
    if let Some(selection) = h.consumer {
        let consumer = resolve::resolve_catalog(
            &mut resolution,
            &program,
            selection,
            resources,
            resolve::RootSelection::HistoryPeriod,
        )?;
        let spec = consumer[0].spec;
        if !spec.data.is_empty() || spec.rules.is_empty() {
            return Err(error(
                Code::InvalidHistory,
                &consumer[0].at,
                "a history consumer contains only rules",
            ));
        }
        let first = g.extra[&0].len();
        for (i, r) in spec.rules.iter().enumerate() {
            let l = first + i;
            if scopes[0].labels.insert(&r.name, l).is_some() {
                return Err(error(
                    Code::InvalidHistory,
                    &resolve::span(&r.source_location),
                    format!("duplicate history field {}", r.name),
                ));
            }
            g.extra.entry(0).or_default().insert(l, r.name.clone());
        }
        super::rules(&mut g, &scopes, 0, spec)?;
    }
    // Configured rows store only their open fields. Include the generated
    // change expressions for those fields in the same storage definition.
    for (&d, extra) in &g.extra {
        if let Some(fields) = &mut scopes[d].open_fields {
            fields.extend(extra.iter().filter_map(|(&label, name)| {
                (name.starts_with("#change") || name.starts_with("#supplied")).then_some(label)
            }));
        }
    }
    evidence::build(g, scopes, program, resources, None)
        .map(crate::runtime::Admitted::into_artifact)
}
