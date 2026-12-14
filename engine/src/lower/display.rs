//! Source presentation belongs to the occurrence, since distinct casts can
//! share one interned Core expression.
use super::{Form, Graph, MemberId, Op, Rational, Scope};
use crate::literals::{DateGranularity, TimezoneValue};
use lemma_core::math::rationals::from_i64;
use std::{collections::BTreeMap, sync::Arc};

type StepStyles = BTreeMap<(usize, usize, usize), StepStyle>;
pub(crate) struct StepStyle {
    pub format: Option<Arc<Format>>,
    pub input: Option<Arc<[lemma_core::Segment]>>,
    pub temporal: lemma_core::Temporal,
    pub conversion: bool,
}

#[derive(Default)]
pub(crate) struct Formats {
    pub formulas: super::formulas::Formulas,
    pub step_styles: BTreeMap<String, StepStyles>,
    pub subjects: BTreeMap<MemberId, usize>,
    pub month: Option<usize>,
    pub units: BTreeMap<(usize, usize), BTreeMap<String, Size>>,
    pub measure_names: BTreeMap<(usize, String), usize>,
    pub styles: BTreeMap<MemberId, Arc<Format>>,
    pub inputs: BTreeMap<MemberId, Arc<[lemma_core::Segment]>>,
    pub primitives: BTreeMap<String, crate::parsing::PrimitiveKind>,
}

#[derive(Clone)]
pub(crate) enum Format {
    Range(Option<Arc<Format>>, Option<Arc<Format>>),
    Date(DateGranularity, Option<TimezoneValue>),
    Time(Option<TimezoneValue>),
    Ratio(String, Rational),
    Amount {
        measure: usize,
        name: String,
        receiver: Vec<String>,
        size: Size,
        multiple: Rational,
    },
}

#[derive(Clone)]
pub(crate) enum Size {
    Fixed(Rational),
    Compound(Rational, Vec<Rational>, Vec<i64>),
    Instance(usize, usize, Option<String>),
}

impl Formats {
    pub(crate) fn unit_size(
        &self,
        definition: usize,
        measure: usize,
        name: &str,
    ) -> Option<std::borrow::Cow<'_, Size>> {
        let name = crate::parsing::canonical_logical_name(name);
        if let Some(size) = self
            .units
            .get(&(definition, measure))
            .and_then(|units| units.get(name.as_ref()))
        {
            return Some(std::borrow::Cow::Borrowed(size));
        }
        let (months, scale) = Graph::calendar_scale(&name)?;
        if (if months { self.month? } else { 0 }) != measure {
            return None;
        }
        let size = if name == "microsecond" {
            super::ratio(false, super::from_u128(1), super::from_u128(1_000_000))
        } else {
            from_i64(scale)
        };
        Some(std::borrow::Cow::Owned(Size::Fixed(size)))
    }
}

impl Graph {
    fn receiver(&self, scopes: &[Scope], mut id: usize) -> Option<Vec<String>> {
        let mut path = Vec::new();
        loop {
            let node = &self.nodes[id];
            match node.form {
                Form::SelfInstance(_) => break,
                Form::Name((d, l)) | Form::Projection((d, l)) => {
                    let name = scopes[d]
                        .labels
                        .iter()
                        .find_map(|(&name, &label)| (label == l).then_some(name))?;
                    path.push(name.to_owned());
                    if matches!(node.form, Form::Name(_)) {
                        break;
                    }
                    id = node.parts[0];
                }
                _ => return None,
            }
        }
        path.reverse();
        Some(path)
    }

    pub(super) fn amount_format(
        &mut self,
        scopes: &[Scope],
        d: usize,
        id: usize,
        name: &str,
        unit: usize,
    ) {
        let mut row = &self.nodes[unit];
        let mut multiple = from_i64(1);
        if matches!(row.form, Form::Primitive(Op::Mul)) {
            let Form::Number(n) = &self.nodes[row.parts[0]].form else {
                return;
            };
            multiple = n.clone();
            row = &self.nodes[row.parts[1]];
        }
        let (measure, size) = match row.form {
            Form::Unit(u) => (0, Size::Instance(0, u, None)),
            Form::NamedUnit(u) if self.selected_receiver(scopes, row.parts[0]) => {
                (u.measure, Size::Instance(u.measure, u.label, None))
            }
            Form::NamedUnit(u) => (u.measure, self.display_size(u)),
            _ => return,
        };
        if let Some(receiver) = self.receiver(scopes, row.parts[0]) {
            let name = if let Form::NamedUnit(unit) = row.form {
                let owner = match self.nodes[row.parts[0]].form {
                    Form::SelfInstance(owner) => owner,
                    Form::Name((parent, label)) | Form::Projection((parent, label)) => {
                        let scope = &scopes[parent];
                        scope
                            .children
                            .get(&label)
                            .copied()
                            .unwrap_or_else(|| scope.alternatives[&label][0].1)
                    }
                    _ => unreachable!("BUG: a display receiver has an instance path"),
                };
                let bare = name.rsplit_once('.').map_or(name, |(_, bare)| bare);
                self.display_unit_name(scopes, d, owner, unit, bare, &row.at)
            } else {
                name.to_owned()
            };
            self.formats.insert(
                id,
                Arc::new(Format::Amount {
                    measure,
                    name,
                    receiver,
                    size,
                    multiple,
                }),
            );
        }
    }

    // Intermediate products can cancel later. An exposed dimension needs
    // a named unit, and distinct families require an explicit choice.
    pub(super) fn dimension_format(
        &self,
        scopes: &[Scope],
        owner: usize,
        elem: &super::Elem,
        boundary: Option<&super::Span>,
    ) -> Result<Option<Arc<Format>>, super::Error> {
        let mut candidates = BTreeMap::new();
        let scope = &scopes[owner];
        let sources = std::iter::once((None, owner)).chain(
            scope
                .labels
                .iter()
                .filter_map(|(&name, label)| scope.children.get(label).map(|&d| (Some(name), d))),
        );
        for (alias, d) in sources {
            for (name, unit) in self.measures.tables.get(&d).into_iter().flatten() {
                if name.starts_with('#')
                    || !lemma_core::ir::syntax::same_elem(
                        &self.measures.element(unit.measure),
                        elem,
                    )
                {
                    continue;
                }
                candidates
                    .entry((d, unit.measure))
                    .or_insert((alias, name, *unit));
            }
        }
        if candidates.len() != 1 {
            if let Some(at) = boundary {
                let mut names = self
                    .measures
                    .names
                    .iter()
                    .filter_map(|((d, name), id)| {
                        let (alias, _, _) = candidates.get(&(*d, *id))?;
                        Some(alias.map_or_else(|| name.clone(), |a| format!("{a}.{name}")))
                    })
                    .collect::<Vec<_>>();
                names.sort_unstable();
                names.dedup();
                if candidates.is_empty() && super::units::date_type(elem) {
                    return Err(super::error(
                        at,
                        "A duration result needs a named unit. Import 'uses lemma std' to display elapsed time, or use a date range to keep both dates.",
                    ));
                }
                let reason = if names.is_empty() {
                    "declare a measure with matching units".to_owned()
                } else {
                    format!("choose a unit from {}", names.join(" or "))
                };
                return Err(super::error(
                    at,
                    format!("anonymous intermediate at rule boundary: {reason}"),
                ));
            }
            return Ok(None);
        }
        let ((d, _), (alias, name, unit)) =
            candidates.pop_first().expect("BUG: one measure family");
        Ok(Some(Arc::new(Format::Amount {
            measure: unit.measure,
            name: self.display_unit_name(scopes, owner, d, unit, name, &scope.at),
            receiver: alias.into_iter().map(str::to_owned).collect(),
            size: self.display_size(unit),
            multiple: from_i64(1),
        })))
    }

    // Caller units and declared styles follow the same operand precedence.
    // The path is relative to the occurrence, so rows never share input units.
    pub(super) fn format_input(
        &self,
        scopes: &[Scope],
        i: usize,
        input: impl Fn(usize) -> Option<Arc<[lemma_core::Segment]>>,
        compatible: impl Fn(usize) -> bool,
    ) -> Option<Arc<[lemma_core::Segment]>> {
        let o = &self.nodes[i];
        if let Form::Given((d, l), _) = o.form {
            return scopes[d]
                .spec
                .data
                .get(l)
                .map(|data| Arc::from([lemma_core::Segment::Member(data.reference.name.clone())]));
        }
        let source = self.format_operand(i, |&j| {
            (compatible(j) && (input(j).is_some() || self.formats.contains_key(&j))).then_some(j)
        })?;
        let path = input(source)?;
        if matches!(o.form, Form::Projection(_)) {
            let mut prefix = self
                .receiver(scopes, o.parts[0])?
                .into_iter()
                .map(lemma_core::Segment::Application)
                .collect::<Vec<_>>();
            prefix.extend_from_slice(&path);
            return Some(prefix.into());
        }
        Some(path)
    }

    pub(super) fn inherited_format(
        &self,
        scopes: &[Scope],
        i: usize,
        compatible: impl Fn(usize) -> bool,
    ) -> Option<Arc<Format>> {
        let o = &self.nodes[i];
        let child = |id: &usize| {
            let style = self.formats.get(id)?;
            compatible(*id).then(|| style.clone())
        };
        match o.form {
            Form::Range => {
                let a = self.formats.get(&o.parts[0]).cloned();
                let b = self.formats.get(&o.parts[1]).cloned();
                (a.is_some() || b.is_some()).then(|| Arc::new(Format::Range(a, b)))
            }
            Form::Endpoint(bound) => {
                let Format::Range(a, b) = self.formats.get(&o.parts[0])?.as_ref() else {
                    return None;
                };
                match bound {
                    crate::parsing::RangeBound::Lower => a.clone(),
                    crate::parsing::RangeBound::Upper => b.clone(),
                }
            }
            Form::Projection(_) => {
                let mut style = self.format_operand(i, child)?;
                if matches!(*style, Format::Amount { .. } | Format::Range(..)) {
                    let path = self.receiver(scopes, o.parts[0])?;
                    let prepend = |s: &mut Arc<Format>| {
                        if let Format::Amount { receiver, .. } = Arc::make_mut(s) {
                            receiver.splice(..0, path.iter().cloned());
                        }
                    };
                    if let Format::Range(a, b) = Arc::make_mut(&mut style) {
                        a.iter_mut().chain(b).for_each(prepend);
                    } else {
                        prepend(&mut style);
                    }
                }
                Some(style)
            }
            _ => self.format_operand(i, child),
        }
    }

    fn format_operand<T>(&self, i: usize, child: impl Fn(&usize) -> Option<T>) -> Option<T> {
        let o = &self.nodes[i];
        match o.form {
            // A span is a new amount. Its endpoints may use different units.
            Form::Primitive(Op::Sub)
                if matches!(
                    self.nodes[o.parts[0]].form,
                    Form::Endpoint(crate::parsing::RangeBound::Upper)
                ) && matches!(
                    self.nodes[o.parts[1]].form,
                    Form::Endpoint(crate::parsing::RangeBound::Lower)
                ) && self.nodes[o.parts[0]].parts == self.nodes[o.parts[1]].parts =>
            {
                None
            }
            Form::Name(key) | Form::Projection(key) => child(self.roots.get(&key)?),
            Form::Primitive(Op::Round | Op::Floor | Op::Ceil) => {
                o.parts.iter().rev().find_map(child)
            }
            Form::Primitive(Op::Abs | Op::Pow) => child(o.parts.first()?),
            Form::Primitive(Op::Mul | Op::Div)
            | Form::Additive(..)
            | Form::Primitive(Op::Add | Op::Sub) => o.parts.iter().find_map(child),
            Form::Choose | Form::Given(..) | Form::Shift(..) => child(o.parts.first()?),
            _ => None,
        }
    }
}
