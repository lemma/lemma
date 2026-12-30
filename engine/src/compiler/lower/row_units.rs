//! Units that a list names (`lines.money.usd`) have a size in one row. A value outside
//! the list takes that size from the row it was read from.
use super::{
    display::Size, error, units::UnitPath, BTreeMap, Error, Form, Graph, MemberId, Op, ParsedValue,
    Scope, Span,
};
use crate::runtime::math::rationals::same;
use crate::DiagnosticKind as Code;

/// A conversion to a unit of the rows of a list. The rules that lead to the row may not
/// have been lowered yet, so it waits for the whole graph.
pub(super) struct RowCast {
    pub d: usize,
    pub cast: usize,
    pub path: String,
}

/// Data that takes its type through the name of a list.
pub(super) struct RowType {
    pub owner: usize,
    pub measure: usize,
    pub list: String,
    pub at: Span,
}

/// What a value says about the row it was read from.
#[derive(Clone, Copy, PartialEq)]
enum Origin {
    /// A number or a ratio.
    Scalar,
    Unit,
    /// An amount of the instance at this node, and the definition of that instance.
    Row(usize, usize),
    /// There is no value.
    Violation,
    None,
}

impl Graph {
    /// The part of a unit path below a name of the rows of `row`: the name of the list
    /// itself, or of another list in `d` with the same row spec.
    pub(super) fn row_unit<'p>(
        scopes: &[Scope],
        d: usize,
        row: usize,
        path: &'p str,
    ) -> Option<&'p str> {
        let (list, tail) = path.split_once('.')?;
        let scope = &scopes[d];
        let named = scope.rows.get(scope.labels.get(list)?)?;
        std::ptr::eq(scopes[*named].spec, scopes[row].spec).then_some(tail)
    }

    /// A literal in a unit of the rows of `row`, with its unit as that spec names it.
    pub(super) fn row_literal(
        &self,
        scopes: &[Scope],
        d: usize,
        row: usize,
        value: &ParsedValue,
        at: &Span,
    ) -> Option<ParsedValue> {
        let ParsedValue::NumberWithUnit(n, path) = value else {
            return None;
        };
        let tail = Self::row_unit(scopes, d, row, path)?;
        self.names_unit(scopes, row, tail, at)
            .then(|| ParsedValue::NumberWithUnit(n.clone(), tail.to_owned()))
    }

    /// Whether the first name of a unit path is a list of instances in `d`.
    pub(super) fn names_rows(scopes: &[Scope], d: usize, path: &str) -> bool {
        path.split_once('.').is_some_and(|(list, _)| {
            let scope = &scopes[d];
            scope
                .labels
                .get(list)
                .is_some_and(|label| scope.rows.contains_key(label))
        })
    }

    /// A unit that a list names outside its rows (`5 lines.money.eur`). It has one size in
    /// every row, which is the size in the instance of the rows' `uses`.
    pub(super) fn fixed_row_unit<'p>(
        &self,
        scopes: &[Scope],
        d: usize,
        path: &'p str,
        at: &Span,
    ) -> Result<Option<(UnitPath, &'p str)>, Error> {
        if !Self::names_rows(scopes, d, path) {
            return Ok(None);
        }
        let scope = &scopes[d];
        let (list, tail) = path.split_once('.').expect("BUG: a list names the unit");
        let row = scope.rows[&scope.labels[list]];
        let Some((target, name)) = self.named_unit(scopes, row, tail, at)? else {
            return Ok(None);
        };
        let member = target.members.last().copied();
        let unit = self.lookup_unit(scopes, target.owner, member, target.measure, name, at)?;
        if matches!(self.display_size(unit), Size::Instance(..)) {
            return Err(error(Code::InvalidUnit,
                at,
                format!("each row of `{list}` sizes unit `{name}`, and this value has no row: read it from one row, or name the unit through the `uses` of the rows"),
            ));
        }
        let uses = scope
            .children
            .iter()
            .find(|(_, &child)| std::ptr::eq(scopes[child].spec, scopes[row].spec));
        let Some((&alias, _)) = uses else {
            let rows = &scopes[row].spec.name;
            return Err(error(Code::InvalidUnit,
                at,
                format!("unit `{name}` of `{list}` needs an instance here: add `uses {rows}` and name the unit through it"),
            ));
        };
        let spec = &scope.spec.data[alias].reference.name;
        let Some((target, _)) = self.named_unit(scopes, d, &format!("{spec}.{tail}"), at)? else {
            return Ok(None);
        };
        Ok(Some((target, name)))
    }

    pub(super) fn row_casts(&mut self, scopes: &[Scope]) -> Result<(), Error> {
        for RowCast { d, cast, path } in std::mem::take(&mut self.row_casts) {
            let at = self.nodes[cast].at.clone();
            let [value, unit] = self.nodes[cast].parts[..] else {
                unreachable!("BUG: a conversion has a value and a unit")
            };
            let (list, tail) = path.split_once('.').expect("BUG: a list names the unit");
            let row = scopes[d].rows[&scopes[d].labels[list]];
            // The order of the graph reports a cycle among rules.
            let Some(origin) = self.origin(scopes, d, row, value, &at)? else {
                continue;
            };
            let resolved = match origin {
                Origin::Row(instance, definition) => {
                    let instance = self.shared_instance(scopes, d, instance);
                    self.literal_unit(scopes, definition, Some(instance), tail, &at)?
                }
                _ => match self.shared_size(scopes, d, row, tail, &at)? {
                    Some(alias) => {
                        self.literal_unit(scopes, d, None, &format!("{alias}.{tail}"), &at)?
                    }
                    // Reports that the list is no qualifier here.
                    None => self.literal_unit(scopes, d, None, &path, &at)?,
                },
            };
            self.replace(unit, resolved);
            self.amount_format(scopes, d, cast, &path, unit);
        }
        Ok(())
    }

    fn replace(&mut self, target: usize, source: usize) {
        let parts = self.nodes[source].parts.clone();
        let form = match &self.nodes[source].form {
            Form::NamedUnit(unit) => Form::NamedUnit(*unit),
            Form::Unit(unit) => Form::Unit(*unit),
            _ => unreachable!("BUG: a unit path names one unit"),
        };
        self.nodes[target].form = form;
        self.nodes[target].parts = parts;
        if self.measures.qualified_uses.remove(&source) {
            self.measures.qualified_uses.insert(target);
        }
    }

    /// An import of the row spec in `d`, when a global sizes the unit alike in every row.
    fn shared_size(
        &mut self,
        scopes: &[Scope],
        d: usize,
        row: usize,
        tail: &str,
        at: &Span,
    ) -> Result<Option<String>, Error> {
        let scope = &scopes[d];
        let Some((&alias, _)) = scope
            .children
            .iter()
            .find(|(_, &child)| std::ptr::eq(scopes[child].spec, scopes[row].spec))
        else {
            return Ok(None);
        };
        let node = self.literal_unit(scopes, row, None, tail, at)?;
        let Form::NamedUnit(unit) = self.nodes[node].form else {
            return Ok(None);
        };
        if !matches!(self.display_size(unit), Size::Instance(..)) {
            return Ok(None);
        }
        Ok(self
            .global_size(scopes, unit.size)
            .then(|| scope.spec.data[alias].reference.name.clone()))
    }

    /// Whether data or a rule of a global gives a unit its size.
    fn global_size(&self, scopes: &[Scope], mut size: usize) -> bool {
        loop {
            match (&self.nodes[size].form, self.nodes[size].parts.as_slice()) {
                (Form::Projection((owner, _)), _) if scopes[*owner].global_alias.is_some() => {
                    return true
                }
                (Form::Primitive(Op::Mul | Op::Div), [a, b]) => {
                    size = if matches!(self.nodes[*a].form, Form::Number(_)) {
                        *b
                    } else if matches!(self.nodes[*b].form, Form::Number(_) | Form::NamedUnit(_)) {
                        *a
                    } else {
                        *b
                    };
                }
                (Form::Name(member), _) if self.roots[member] != size => size = self.roots[member],
                _ => return false,
            }
        }
    }

    /// Data has no row, so it cannot take a type with a unit that each row sizes.
    pub(super) fn row_types(&mut self, scopes: &[Scope]) -> Result<(), Error> {
        for RowType {
            owner,
            measure,
            list,
            at,
        } in std::mem::take(&mut self.row_types)
        {
            for (name, unit) in self.dynamic_units(owner, measure) {
                if !self.global_size(scopes, unit.size) {
                    return Err(error(Code::InvalidUnit,
                        &at,
                        format!("each row of `{list}` sizes unit `{name}`, and data has no row: reference the data through the `uses` alias for the rows"),
                    ));
                }
            }
        }
        Ok(())
    }

    /// A written row has one application, and an answer can only show an amount in a unit
    /// of a row that it can find. Other rows become a member.
    fn shared_instance(&mut self, scopes: &[Scope], d: usize, instance: usize) -> usize {
        let mut pending = vec![instance];
        let mut written = false;
        while let Some(id) = pending.pop() {
            written |= matches!(self.nodes[id].form, Form::Application(..));
            pending.extend(&self.nodes[id].parts);
        }
        if !written && self.receiver(scopes, instance).is_some() {
            return instance;
        }
        let at = self.nodes[instance].at.clone();
        let port = self.change_label(scopes, &[d]);
        let form = std::mem::replace(&mut self.nodes[instance].form, Form::Name((d, port)));
        let parts = std::mem::take(&mut self.nodes[instance].parts);
        let root = self.push(&at, form, parts);
        self.member(d, port, format!("#row{port}"), root);
        instance
    }

    /// The row that an amount was read from: directly, multiplied or divided by a number,
    /// as a sum or difference of values of that row, or through rules.
    fn origin(
        &mut self,
        scopes: &[Scope],
        d: usize,
        row: usize,
        value: usize,
        at: &Span,
    ) -> Result<Option<Origin>, Error> {
        let mut known = BTreeMap::<usize, Origin>::new();
        let mut pending = vec![value];
        let limit = 2 * self.nodes.len();
        while let Some(&id) = pending.last() {
            if known.contains_key(&id) {
                pending.pop();
                continue;
            }
            let before = pending.len();
            let reads = self.origin_reads(scopes, id);
            pending.extend(reads.iter().filter(|read| !known.contains_key(read)));
            if pending.len() > before {
                if pending.len() > limit {
                    return Ok(None);
                }
                continue;
            }
            pending.pop();
            let origins = reads.iter().map(|read| known[read]).collect::<Vec<_>>();
            let origin = self.combine(scopes, (d, row), id, &origins, at)?;
            known.insert(id, origin);
        }
        Ok(Some(known[&value]))
    }

    /// The parts of a value that decide its origin.
    fn origin_reads(&self, scopes: &[Scope], id: usize) -> Vec<usize> {
        let node = &self.nodes[id];
        let rule = |&(d, l): &MemberId| {
            (l >= scopes[d].spec.data.len())
                .then(|| self.roots.get(&(d, l)).copied())
                .flatten()
                .into_iter()
                .collect()
        };
        match &node.form {
            Form::Name(member) | Form::Projection(member) => rule(member),
            Form::Choose => node.parts.iter().copied().step_by(2).collect(),
            Form::Additive(..) | Form::Primitive(Op::Add | Op::Sub | Op::Mul | Op::Div) => {
                node.parts.clone()
            }
            Form::Sum | Form::Product => vec![node.parts[1]],
            _ => Vec::new(),
        }
    }

    fn combine(
        &mut self,
        scopes: &[Scope],
        (d, row): (usize, usize),
        id: usize,
        origins: &[Origin],
        at: &Span,
    ) -> Result<Origin, Error> {
        let node = &self.nodes[id];
        Ok(match (&node.form, origins) {
            (Form::Number(_) | Form::Primitive(Op::ToRatio | Op::ToNumber), _) => Origin::Scalar,
            (Form::NamedUnit(_) | Form::Unit(_), _) => Origin::Unit,
            (Form::Violation(..), _) => Origin::Violation,
            (Form::Projection(_), [Origin::Scalar]) => Origin::Scalar,
            (&Form::Projection((owner, label)), _) => {
                if label < scopes[owner].spec.data.len()
                    && self.amount_table(scopes, (owner, label), at)?.is_none()
                {
                    return Ok(Origin::Scalar);
                }
                let (mut definition, mut instance) = (owner, node.parts[0]);
                while !std::ptr::eq(scopes[definition].spec, scopes[row].spec) {
                    let Form::Projection((outer, _)) = self.nodes[instance].form else {
                        return Ok(Origin::None);
                    };
                    definition = outer;
                    instance = self.nodes[instance].parts[0];
                }
                Origin::Row(instance, definition)
            }
            (&Form::Name((owner, label)), []) => {
                if label < scopes[owner].spec.data.len()
                    && self.amount_table(scopes, (owner, label), at)?.is_none()
                {
                    Origin::Scalar
                } else {
                    Origin::None
                }
            }
            (&Form::Name((owner, _)), &[origin]) => match origin {
                Origin::Row(..) if owner != d => Origin::None,
                origin => origin,
            },
            (Form::Sum | Form::Product, [Origin::Scalar]) => Origin::Scalar,
            (Form::Primitive(Op::Mul), &[Origin::Scalar, origin] | &[origin, Origin::Scalar])
                if origin != Origin::Unit =>
            {
                origin
            }
            (Form::Primitive(Op::Div), &[origin, Origin::Scalar]) => origin,
            (Form::Primitive(Op::Div), [_, Origin::Unit] | [Origin::Row(..), Origin::Row(..)]) => {
                Origin::Scalar
            }
            (Form::Additive(..) | Form::Primitive(Op::Add | Op::Sub), &[a, b]) => match (a, b) {
                (Origin::Row(x, p), Origin::Row(y, q)) if p == q && self.same_instance(x, y) => a,
                (Origin::Scalar, Origin::Scalar) => a,
                _ => Origin::None,
            },
            (Form::Choose, origins) => self.choose_row(id, origins),
            _ => Origin::None,
        })
    }

    /// The branches of a rule read rows of one definition. The rule reads the row of the
    /// branch that applies.
    fn choose_row(&mut self, id: usize, origins: &[Origin]) -> Origin {
        let mut rows = origins.iter().filter(|&&o| o != Origin::Violation);
        let Some(&first) = rows.next() else {
            return Origin::Violation;
        };
        let Origin::Row(instance, definition) = first else {
            return if first == Origin::Scalar && rows.all(|&o| o == Origin::Scalar) {
                Origin::Scalar
            } else {
                Origin::None
            };
        };
        if !rows.all(|o| matches!(o, Origin::Row(_, d) if *d == definition)) {
            return Origin::None;
        }
        let at = self.nodes[id].at.clone();
        let mut parts = self.nodes[id].parts.clone();
        for (part, origin) in parts.iter_mut().step_by(2).zip(origins) {
            *part = match *origin {
                Origin::Row(row, _) => row,
                _ => {
                    let Form::Violation(reason, _) = self.nodes[*part].form else {
                        // A rule that only gives violations.
                        return Origin::None;
                    };
                    let causes = self.nodes[*part].parts.clone();
                    self.push(&at, Form::Violation(reason, instance), causes)
                }
            };
        }
        Origin::Row(self.push(&at, Form::Choose, parts), definition)
    }

    /// Whether two expressions read the same instance.
    fn same_instance(&self, a: usize, b: usize) -> bool {
        let mut pending = vec![(a, b)];
        while let Some((a, b)) = pending.pop() {
            if a == b {
                continue;
            }
            let (x, y) = (&self.nodes[a], &self.nodes[b]);
            let equal = match (&x.form, &y.form) {
                (Form::Name(m), Form::Name(n)) | (Form::Projection(m), Form::Projection(n)) => {
                    m == n
                }
                (Form::Number(m), Form::Number(n)) => same(m, n),
                (Form::Text(m), Form::Text(n)) => m == n,
                (Form::Boolean(m), Form::Boolean(n)) => m == n,
                (Form::Sort(m), Form::Sort(n)) => m == n,
                (Form::Primitive(m), Form::Primitive(n)) => {
                    std::mem::discriminant(m) == std::mem::discriminant(n)
                }
                (Form::Binder(m, i), Form::Binder(n, j)) => {
                    pending.push((*m, *n));
                    i == j
                }
                (Form::Violation(m, x), Form::Violation(n, y)) => {
                    pending.push((*x, *y));
                    m == n
                }
                (Form::First, Form::First)
                | (Form::Last, Form::Last)
                | (Form::Top, Form::Top)
                | (Form::Filter, Form::Filter)
                | (Form::Find, Form::Find)
                | (Form::Lookup, Form::Lookup)
                | (Form::Sum, Form::Sum)
                | (Form::Choose, Form::Choose) => true,
                _ => false,
            };
            if !equal || x.parts.len() != y.parts.len() {
                return false;
            }
            pending.extend(x.parts.iter().copied().zip(y.parts.iter().copied()));
        }
        true
    }
}
