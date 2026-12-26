//! A rule has the unit that the applicable branch asks for: `10 eur unless late then 10 usd`
//! prefers `usd` when `late` holds. A hidden member follows the guards of such a rule and
//! tells which branch gives the value.
use super::{
    checks::calendar_input,
    display::Format,
    evidence::{Emitted, Ordering},
    BTreeMap, Elem, Form, Graph, MemberId, Op, Scope,
};
use crate::runtime::{
    ir::syntax::{same_elem, Meas, RangeOf},
    math::rationals::from_i64,
    Segment,
};
use std::sync::Arc;

/// The branches of a rule that do not all prefer one unit.
pub(crate) struct Branches {
    /// The member with the index of the branch that applies, when there are several.
    pub selector: Option<String>,
    pub branches: Vec<UnitSource>,
}

/// Where a value takes its unit from, below the instance that reads it.
pub(crate) struct UnitSource {
    pub format: Option<Arc<Format>>,
    pub input: Option<Arc<[Segment]>>,
    /// The instance and the rule with the value.
    pub rule: Option<(Vec<Segment>, String)>,
}

/// The units of the values that instances receive from the spec that uses them.
#[derive(Default)]
pub(crate) struct Passed {
    /// By the definition of the instance, its application and the field.
    pub values: BTreeMap<(usize, usize, usize), UnitSource>,
    /// The fields that a list dictates to its supplied rows.
    pub dictated: BTreeMap<MemberId, UnitSource>,
    /// The units of a definition that receives an amount, by measure and name.
    pub units: BTreeMap<(usize, usize), BTreeMap<String, Arc<Format>>>,
}

/// What a value takes its unit from.
#[derive(Clone, Copy, PartialEq)]
enum Origin {
    /// It has no unit.
    None,
    /// Always the same source.
    Source(usize),
    /// The branch of a rule.
    Branch,
}

#[derive(PartialEq, Eq, PartialOrd, Ord)]
enum Source {
    Node(usize),
    Unit(String, usize),
    Input(MemberId),
    /// The same source in another instance.
    Within(usize, usize),
    Range(usize, usize),
    Member(MemberId),
    Projected(MemberId, usize),
}

#[derive(Default)]
struct Sources(BTreeMap<Source, usize>);

impl Sources {
    fn id(&mut self, source: Source) -> usize {
        let next = self.0.len();
        *self.0.entry(source).or_insert(next)
    }
}

/// The members with the branch of every rule, before their values are emitted.
pub(super) struct Choice {
    selector: Option<String>,
    leaves: Vec<usize>,
}

impl Choice {
    pub(super) fn selects(&self) -> bool {
        self.selector.is_some()
    }
}

fn has_unit(elem: &Elem) -> bool {
    matches!(
        elem,
        Elem::Measure(_) | Elem::Range(RangeOf::Measure(Meas::Ratio | Meas::Dimension(_)))
    )
}

impl Graph {
    /// The operand that a value takes its unit from.
    fn unit_operand(&self, id: usize, origins: &BTreeMap<usize, Origin>) -> Option<usize> {
        let node = &self.nodes[id];
        let has = |part: &&usize| origins.get(part).is_some_and(|&o| o != Origin::None);
        match node.form {
            Form::Primitive(Op::Round | Op::Floor | Op::Ceil) => {
                node.parts.iter().rev().find(has).copied()
            }
            Form::Primitive(Op::Abs) => node.parts.first().filter(has).copied(),
            Form::Primitive(Op::Mul | Op::Div | Op::Add | Op::Sub) | Form::Additive(..) => {
                node.parts.iter().find(has).copied()
            }
            _ => None,
        }
    }

    fn unit_origins(&self, scopes: &[Scope], order: &Ordering) -> BTreeMap<usize, Origin> {
        let mut origins = BTreeMap::new();
        let mut instances = BTreeMap::<usize, usize>::new();
        let mut sources = Sources::default();
        for &id in &order.nodes {
            let node = &self.nodes[id];
            let instance = match node.form {
                Form::Name(m) => Source::Member(m),
                Form::Projection(m) if instances.contains_key(&node.parts[0]) => {
                    Source::Projected(m, instances[&node.parts[0]])
                }
                _ => Source::Node(id),
            };
            instances.insert(id, sources.id(instance));
            let of = |part: usize| origins.get(&part).copied().unwrap_or(Origin::None);
            // A value has the unit that it was supplied or written in.
            let mut member = |m: MemberId| match of(self.roots[&m]) {
                Origin::None => Origin::None,
                _ if m.1 < scopes[m.0].spec.data.len() => {
                    Origin::Source(sources.id(Source::Input(m)))
                }
                origin => origin,
            };
            let origin = if let Some(format) = self.formats.get(&id) {
                match format.as_ref() {
                    Format::Amount { name, .. } => {
                        // The receiver of the unit is the instance that sizes it.
                        let unit = match node.form {
                            Form::Cast(_) => node.parts[1],
                            _ => *node.parts.last().unwrap_or(&id),
                        };
                        let receiver = self.nodes[unit].parts.first().copied();
                        let receiver = receiver
                            .and_then(|r| instances.get(&r).copied())
                            .unwrap_or(usize::MAX);
                        Origin::Source(sources.id(Source::Unit(name.clone(), receiver)))
                    }
                    Format::Ratio(name, _) => {
                        Origin::Source(sources.id(Source::Unit(name.clone(), usize::MAX)))
                    }
                    _ => Origin::None,
                }
            } else {
                match &node.form {
                    Form::Given(m, Some(elem))
                        if has_unit(elem)
                            && (!calendar_input(elem) || self.durations.contains(m)) =>
                    {
                        Origin::Source(sources.id(Source::Input(*m)))
                    }
                    Form::Given(_, None) => node.parts.first().map_or(Origin::None, |&p| of(p)),
                    Form::Name(m) => member(*m),
                    Form::Projection(m) => match member(*m) {
                        Origin::Source(source) => Origin::Source(
                            sources.id(Source::Within(instances[&node.parts[0]], source)),
                        ),
                        other => other,
                    },
                    Form::Choose => {
                        let mut found = Origin::None;
                        for &part in node.parts.iter().step_by(2) {
                            found = match (found, of(part)) {
                                (Origin::None, other) | (other, Origin::None) => other,
                                (a, b) if a == b => a,
                                _ => Origin::Branch,
                            };
                        }
                        found
                    }
                    Form::Range => match (of(node.parts[0]), of(node.parts[1])) {
                        (Origin::None, Origin::None) => Origin::None,
                        (Origin::Source(a), Origin::Source(b)) => {
                            Origin::Source(sources.id(Source::Range(a, b)))
                        }
                        _ => Origin::Source(sources.id(Source::Node(id))),
                    },
                    Form::Primitive(..) | Form::Additive(..) => {
                        self.unit_operand(id, &origins).map_or(Origin::None, of)
                    }
                    Form::Sum | Form::First | Form::Last | Form::Endpoint(_) => {
                        Origin::Source(sources.id(Source::Node(id)))
                    }
                    _ => Origin::None,
                }
            };
            origins.insert(id, origin);
        }
        origins
    }

    /// Adds a member with the applicable branch to every rule whose branches prefer
    /// different units.
    pub(super) fn branch_units(&mut self, scopes: &[Scope], order: &Ordering) {
        let origins = self.unit_origins(scopes, order);
        let rules = self
            .roots
            .iter()
            .filter(|(&(d, l), id)| {
                (scopes[d].spec.data.len()..scopes[d].labels.len()).contains(&l)
                    && origins.get(id) == Some(&Origin::Branch)
            })
            .map(|(&key, &id)| (key, id))
            .collect::<Vec<_>>();
        for ((d, l), root) in rules {
            if !matches!(self.nodes[root].form, Form::Choose) {
                self.unit_choices.insert(
                    (d, l),
                    Choice {
                        selector: None,
                        leaves: vec![root],
                    },
                );
                continue;
            }
            // Every choice after the choices in its branches.
            let mut choices = vec![root];
            let mut next = 0;
            while next < choices.len() {
                let node = &self.nodes[choices[next]];
                choices.extend(
                    node.parts
                        .iter()
                        .step_by(2)
                        .filter(|&&part| matches!(self.nodes[part].form, Form::Choose)),
                );
                next += 1;
            }
            let mut leaves = Vec::new();
            let mut selected = BTreeMap::new();
            for &choice in choices.iter().rev() {
                let at = self.nodes[choice].at.clone();
                let mut parts = self.nodes[choice].parts.clone();
                for part in parts.iter_mut().step_by(2) {
                    *part = if let Some(&inner) = selected.get(part) {
                        inner
                    } else {
                        let index = i64::try_from(leaves.len()).expect("BUG: branch count");
                        leaves.push(*part);
                        self.push(&at, Form::Number(from_i64(index)), vec![])
                    };
                }
                let id = self.push(&at, Form::Choose, parts);
                selected.insert(choice, id);
            }
            let label = self.change_label(scopes, &[d]);
            let name = format!("#unit{l}");
            self.member(d, label, name.clone(), selected[&root]);
            self.unit_choices.insert(
                (d, l),
                Choice {
                    selector: Some(name),
                    leaves,
                },
            );
        }
    }

    /// Whether an expression writes a row. Such a row belongs to one member only.
    fn appends_row(&self, id: usize) -> bool {
        let mut seen = std::collections::BTreeSet::new();
        let mut pending = vec![id];
        while let Some(id) = pending.pop() {
            if seen.insert(id) {
                let node = &self.nodes[id];
                if matches!(node.form, Form::Application(..)) {
                    return true;
                }
                pending.extend(&node.parts);
            }
        }
        false
    }

    /// Adds a member for every row that a rule selects in place, such as the `last` row in
    /// `(staff -> last).salary`. The result takes its unit from that row.
    pub(super) fn selected_rows(&mut self, scopes: &[Scope], order: &Ordering) {
        let origins = self.unit_origins(scopes, order);
        let rules = self
            .roots
            .iter()
            .filter(|(&(d, l), _)| (scopes[d].spec.data.len()..scopes[d].labels.len()).contains(&l))
            .map(|(&(d, _), &id)| (d, id))
            .collect::<Vec<_>>();
        for (d, root) in rules {
            let mut values = vec![root];
            while let Some(id) = values.pop() {
                if origins
                    .get(&id)
                    .is_none_or(|&origin| origin == Origin::None)
                {
                    continue;
                }
                let node = &self.nodes[id];
                match node.form {
                    Form::Choose => values.extend(node.parts.iter().step_by(2)),
                    Form::Projection(_) => {
                        let mut row = node.parts[0];
                        while let Form::Projection(_) = self.nodes[row].form {
                            row = self.nodes[row].parts[0];
                        }
                        if matches!(
                            self.nodes[row].form,
                            Form::First | Form::Last | Form::Lookup | Form::Choose
                        ) && self.receiver(scopes, row).is_none()
                            && !self.appends_row(row)
                        {
                            let label = self.change_label(scopes, &[d]);
                            let name = format!("#row{row}");
                            self.member(d, label, name.clone(), row);
                            self.selected.insert(row, name);
                        }
                    }
                    _ => values.extend(self.unit_operand(id, &origins)),
                }
            }
        }
    }

    /// The rule that an expression takes its unit from.
    fn unit_rule(
        &self,
        scopes: &[Scope],
        mut id: usize,
        results: &[Option<Emitted>],
    ) -> Option<(Vec<Segment>, String)> {
        let of = |id: usize| results[id].as_ref().map(Emitted::element);
        let elem = of(id)?;
        loop {
            let node = &self.nodes[id];
            let (path, (d, l)) = match node.form {
                Form::Name(m) => (Vec::new(), m),
                Form::Projection(m) => (self.receiver(scopes, node.parts[0])?, m),
                Form::Additive(..)
                | Form::Primitive(
                    Op::Mul
                    | Op::Div
                    | Op::Add
                    | Op::Sub
                    | Op::Abs
                    | Op::Round
                    | Op::Floor
                    | Op::Ceil,
                ) => {
                    id = node
                        .parts
                        .iter()
                        .copied()
                        .find(|&part| of(part).is_some_and(|e| same_elem(e, elem)))?;
                    continue;
                }
                _ => return None,
            };
            if !of(self.roots[&(d, l)]).is_some_and(|e| same_elem(e, elem)) {
                return None;
            }
            let name = scopes[d]
                .labels
                .iter()
                .find_map(|(&name, &label)| (label == l).then_some(name))?;
            return Some((path, name.to_owned()));
        }
    }

    fn unit_source(&self, scopes: &[Scope], id: usize, results: &[Option<Emitted>]) -> UnitSource {
        UnitSource {
            format: self.formats.get(&id).cloned(),
            input: results[id].as_ref().and_then(Emitted::input).cloned(),
            rule: self.unit_rule(scopes, id, results),
        }
    }

    /// The units of all values that `uses` instances and written rows receive.
    pub(super) fn passed_units(
        &self,
        scopes: &[Scope],
        results: &[Option<Emitted>],
        styles: &BTreeMap<MemberId, Arc<Format>>,
    ) -> Passed {
        let mut passed = Passed::default();
        let written: BTreeMap<_, _> = self
            .default_ports
            .iter()
            .map(|(&(d, field), &port)| ((d, port), field))
            .collect();
        let field = |(d, label): MemberId| label < scopes[d].spec.data.len();
        let known = |source: &UnitSource| source.format.is_some() || source.input.is_some();
        for node in &self.nodes {
            let Form::Application(d, application, labels) = &node.form else {
                continue;
            };
            for (&label, &arg) in labels.iter().zip(&node.parts) {
                let label = written.get(&(*d, label)).copied().unwrap_or(label);
                let key = (*d, *application, label);
                if !field((*d, label))
                    || self.written_units.contains_key(&key)
                    || !results[arg].as_ref().is_some_and(Emitted::plain_unit)
                {
                    continue;
                }
                let source = self.unit_source(scopes, arg, results);
                let own = source.input.is_none()
                    && source.rule.is_none()
                    && match (
                        source.format.as_deref(),
                        styles.get(&(*d, label)).map(AsRef::as_ref),
                    ) {
                        (
                            Some(Format::Amount { name: a, .. }),
                            Some(Format::Amount { name: b, .. }),
                        ) => a.rsplit('.').next() == b.rsplit('.').next(),
                        _ => false,
                    };
                if known(&source) && !own {
                    passed.values.insert(key, source);
                }
            }
        }
        for (&(d, list), values) in &self.row_wiring {
            let row = self.request_row(scopes, (d, list));
            for &(target, source) in values {
                let id = self.roots[&(d, source)];
                if !field((row, target)) || !results[id].as_ref().is_some_and(Emitted::plain_unit) {
                    continue;
                }
                let Some(name) = scopes[d]
                    .labels
                    .iter()
                    .find_map(|(&name, &label)| (label == source).then_some(name))
                else {
                    continue;
                };
                let source = UnitSource {
                    format: self.formats.get(&id).cloned(),
                    input: results[id].as_ref().and_then(Emitted::input).cloned(),
                    rule: Some((Vec::new(), name.to_owned())),
                };
                if known(&source) {
                    passed.dictated.insert((row, target), source);
                }
            }
        }
        let receivers = passed
            .values
            .keys()
            .map(|&(d, ..)| d)
            .chain(passed.dictated.keys().map(|&(d, _)| d))
            .collect::<std::collections::BTreeSet<_>>();
        for d in receivers {
            for (name, unit) in self.measures.tables.get(&d).into_iter().flatten() {
                if name.starts_with('#') {
                    continue;
                }
                passed.units.entry((d, unit.measure)).or_default().insert(
                    name.clone(),
                    Arc::new(Format::Amount {
                        declaration: None,
                        measure: unit.measure,
                        name: name.clone(),
                        receiver: Vec::new(),
                        size: self.display_size(*unit),
                        multiple: from_i64(1),
                    }),
                );
            }
        }
        passed
    }

    pub(super) fn preferred_branches(
        &mut self,
        scopes: &[Scope],
        results: &[Option<Emitted>],
    ) -> BTreeMap<MemberId, Branches> {
        std::mem::take(&mut self.unit_choices)
            .into_iter()
            .filter_map(|(key, choice)| {
                let branches = choice
                    .leaves
                    .iter()
                    .map(|&leaf| self.unit_source(scopes, leaf, results))
                    .collect::<Vec<_>>();
                let selector = choice.selector;
                // One value that no other rule gives has the unit of the rule itself.
                (selector.is_some() || branches.iter().any(|branch| branch.rule.is_some()))
                    .then_some((key, Branches { selector, branches }))
            })
            .collect()
    }
}
