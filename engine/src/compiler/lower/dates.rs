//! A date is a duration from the UTC origin. Keep date typing through
//! emission so treating a duration as a date requires an explicit origin.
use super::{from_u128, ratio, Elem, Form, Graph, Meas, Op, Span};
use crate::runtime::math::rationals::from_i64;

pub(super) fn duration() -> Elem {
    Elem::Measure(Meas::Dimension(vec![(0, 1)]))
}

impl Graph {
    pub(super) fn duration_unit(&mut self, d: usize, at: &Span, unit: usize) -> usize {
        let receiver = self.push(at, Form::SelfInstance(d), vec![]);
        self.push(at, Form::Unit(unit), vec![receiver])
    }

    pub(super) fn date(&mut self, d: usize, at: &Span, micros: u64) -> usize {
        let seconds = ratio(false, from_u128(micros.into()), from_u128(1_000_000));
        let n = self.push(at, Form::Number(seconds), vec![]);
        let unit = self.duration_unit(d, at, 0);
        self.push(at, Form::Date, vec![n, unit])
    }

    pub(super) fn guard_shift(&mut self, i: usize, d: usize, op: Op, time: bool) {
        let at = self.nodes[i].at.clone();
        let args = std::mem::take(&mut self.nodes[i].parts);
        let raw = self.push(&at, Form::Shift(op), args);
        let parts = self.checked_date_parts(d, &at, raw, time);
        self.nodes[i].form = Form::Choose;
        self.nodes[i].parts = parts;
    }
    pub(super) fn checked_date_parts(
        &mut self,
        d: usize,
        at: &Span,
        raw: usize,
        time: bool,
    ) -> Vec<usize> {
        let mut parts = vec![raw];
        for (invalid, goal) in self.date_checks(d, at, raw, time) {
            let failure = self.push(at, Form::Violation(goal, raw), vec![raw]);
            parts.extend([invalid, failure]);
        }
        parts
    }

    pub(super) fn date_checks(
        &mut self,
        d: usize,
        at: &Span,
        raw: usize,
        time: bool,
    ) -> [(usize, usize); 2] {
        let micros = self.duration_unit(d, at, 1);
        let n = self.push(at, Form::DateCount, vec![raw, micros]);
        let zero = self.push(at, Form::Number(from_i64(0)), vec![]);
        let one = self.push(at, Form::Number(from_i64(1)), vec![]);
        let end = self.push(
            at,
            Form::Number(from_i64(if time {
                172_800_000_000
            } else {
                crate::compiler::resolve::END as i64
            })),
            vec![],
        );
        let rem = self.push(at, Form::Primitive(Op::Mod), vec![n, one]);
        let fractional = self.push(at, Form::Primitive(Op::Is), vec![rem, zero]);
        let (op, lower) = if time {
            (
                Op::Le,
                self.push(at, Form::Number(from_i64(-86_400_000_000)), vec![]),
            )
        } else {
            (Op::Lt, zero)
        };
        let fractional = self.push(at, Form::Primitive(Op::Not), vec![fractional]);
        let before = self.push(at, Form::Primitive(op), vec![n, lower]);
        let after = self.push(at, Form::Primitive(Op::Ge), vec![n, end]);
        let invalid = self.push(
            at,
            Form::Junction(crate::compiler::parsing::LogicalConnective::Or),
            vec![before, after],
        );
        [
            (
                invalid,
                if time {
                    crate::runtime::goal::TIME_RANGE
                } else {
                    crate::runtime::goal::DATE_RANGE
                },
            ),
            (fractional, crate::runtime::goal::WHOLE_MICROSECONDS),
        ]
    }
}

impl Graph {
    // The value remains an instant. Its offset follows the same arguments,
    // projections and branch guards as the date, measured in seconds.
    pub(super) fn clock_offsets(
        &mut self,
        scopes: &[super::Scope],
        order: &super::evidence::Ordering,
    ) -> std::collections::BTreeMap<usize, usize> {
        use super::Format;
        let mut offsets = std::collections::BTreeMap::new();
        let roots = self
            .nodes
            .iter()
            .enumerate()
            .filter_map(|(id, o)| {
                (matches!(&o.form,Form::Given(_,Some(ty))|Form::Items(ty) if super::checks::calendar_input(ty)) ||
                matches!(
                    o.form,
                    Form::Date | Form::Time | Form::AsTime(_)
                        | Form::Calendar(..)
                        | Form::Additive(..)
                        | Form::Contains(_)
                        | Form::Endpoint(_)
                        | Form::Range
                        | Form::First
                        | Form::Last
                ))
                .then_some(id)
            })
            .collect::<Vec<_>>();
        if roots.is_empty() {
            return offsets;
        }
        let bindings = self.application_arguments();
        let needed = super::history::dependencies(self, &bindings, roots);
        let zero = self.push(&scopes[0].at, Form::Number(from_i64(0)), vec![]);
        for &i in &order.nodes {
            if !needed.contains(&i)
                && !matches!(
                    self.nodes[i].form,
                    Form::Projection(_)
                        | Form::Rows(_)
                        | Form::Given(_, None)
                        | Form::Argument(_)
                        | Form::Across(..)
                        | Form::Name(_)
                        | Form::Choose
                        | Form::Violation(..)
                )
            {
                continue;
            }
            let at = self.nodes[i].at.clone();
            let parts = &self.nodes[i].parts;
            let source = |j: &usize| offsets.get(j).copied().unwrap_or(zero);
            let offset = match &self.nodes[i].form {
                Form::Date | Form::Time => match self.formats.get(&i).map(AsRef::as_ref) {
                    Some(Format::Date(_, Some(zone)) | Format::Time(Some(zone)))
                        if zone.offset_minutes != 0 =>
                    {
                        self.push(
                            &at,
                            Form::Number(from_i64(i64::from(zone.offset_seconds()))),
                            vec![],
                        )
                    }
                    _ => zero,
                },
                Form::Name(m) => source(&self.roots[m]),
                Form::AsTime(_) | Form::Shift(_) => source(&parts[0]),
                Form::Additive(..) => parts
                    .iter()
                    .map(source)
                    .find(|&v| v != zero)
                    .unwrap_or(zero),
                Form::Violation(_, value) => source(value),
                Form::Items(ty)
                    if super::units::date_type(ty) && !self.duration_items.contains(&i) =>
                {
                    let values = parts.iter().map(source).collect();
                    self.push(&at, Form::Items(Elem::Number), values)
                }
                Form::Range if parts.iter().any(|id| source(id) != zero) => {
                    // Range orders the instants, not the offsets. Preserve the
                    // same tie break for equal instants carrying different zones.
                    let [a, b] = [source(&parts[0]), source(&parts[1])];
                    let endpoints = parts.clone();
                    let reversed = self.push(&at, Form::Primitive(Op::Gt), endpoints);
                    let low = self.push(&at, Form::Choose, vec![a, reversed, b]);
                    let high = self.push(&at, Form::Choose, vec![b, reversed, a]);
                    self.push(&at, Form::Items(Elem::Number), vec![low, high])
                }
                Form::First | Form::Last | Form::Endpoint(_) if source(&parts[0]) != zero => {
                    let form = match self.nodes[i].form {
                        Form::First
                        | Form::Endpoint(crate::compiler::parsing::RangeBound::Lower) => {
                            Form::First
                        }
                        _ => Form::Last,
                    };
                    self.push(&at, form, vec![source(&parts[0])])
                }
                Form::Map if source(&parts[1]) != zero => {
                    self.push(&at, Form::Map, vec![parts[0], source(&parts[1])])
                }
                Form::Top if source(&parts[0]) != zero => {
                    self.push(&at, Form::Top, vec![source(&parts[0]), parts[1]])
                }
                Form::Append if parts.iter().all(|id| source(id) != zero) => {
                    self.push(&at, Form::Append, parts.iter().map(source).collect())
                }
                Form::Choose => {
                    let mut values = parts.clone();
                    for j in values.iter_mut().step_by(2) {
                        *j = source(j);
                    }
                    if values.iter().step_by(2).all(|&id| id == values[0]) {
                        values[0]
                    } else {
                        self.push(&at, Form::Choose, values)
                    }
                }
                Form::Projection((d, l)) => {
                    let (d, l) = (*d, *l);
                    let value = source(&self.roots[&(d, l)]);
                    self.project_change(scopes, &at, parts[0], &[d], &[value], zero)
                }
                Form::Across(ds, l) => {
                    let ds = ds.clone();
                    let values = ds
                        .iter()
                        .map(|&d| source(&self.roots[&(d, *l)]))
                        .collect::<Vec<_>>();
                    self.project_change(scopes, &at, parts[0], &ds, &values, zero)
                }
                Form::Rows(m) | Form::Given(m, _) | Form::Argument(m) => {
                    let (d, l) = *m;
                    let arguments = bindings
                        .get(m)
                        .into_iter()
                        .flatten()
                        .map(|&(app, arg)| (app, source(&arg)))
                        .collect::<Vec<_>>();
                    let mut fallback = parts.first().map(source).unwrap_or(zero);
                    let list = matches!(
                        &self.nodes[i].form,
                        Form::Rows(_) | Form::Given(_, Some(Elem::Range(_)))
                    ) || matches!(self.nodes[i].form, Form::Given(_, None))
                        && matches!(self.nodes[parts[0]].form, Form::Range);
                    let bound = self.bindings.contains_key(m);
                    let date = match &self.nodes[i].form {
                        Form::Given(_, Some(ty)) => {
                            super::checks::calendar_input(ty) && !self.durations.contains(m)
                        }
                        Form::Given(_, None) => {
                            matches!(self.nodes[parts[0]].form, Form::Date | Form::Time)
                                || list && fallback != zero
                        }
                        Form::Rows(_) => fallback != zero,
                        _ => false,
                    };
                    if date && list && fallback == zero {
                        fallback = self.push(&at, Form::Items(Elem::Number), vec![zero, zero]);
                    }
                    if !bound
                        && date
                        && (l < scopes[d].spec.data.len()
                            || self
                                .extra
                                .get(&d)
                                .and_then(|e| e.get(&l))
                                .is_some_and(|name| {
                                    !name.starts_with('#') || name.starts_with("#cell")
                                }))
                    {
                        let label = self.change_label(scopes, &[d]);
                        let result =
                            self.auxiliary_port(scopes, &at, d, &arguments, Some(fallback), list);
                        self.extra.get_mut(&d).expect("BUG: offset port").insert(
                            label,
                            if list {
                                format!("#offsets{l}")
                            } else {
                                format!("#offset{l}")
                            },
                        );
                        result
                    } else if arguments.iter().any(|&(_, v)| v != zero) {
                        self.auxiliary_port(
                            scopes,
                            &at,
                            d,
                            &arguments,
                            (!bound).then_some(fallback),
                            list,
                        )
                    } else {
                        zero
                    }
                }
                _ => zero,
            };
            if offset != zero {
                offsets.insert(i, offset);
            }
        }
        offsets
    }
}
