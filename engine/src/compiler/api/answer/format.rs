use super::{on_demand, CoreOutcome, Explanation, Outcome, Target, Value};
use crate::compiler::{
    api::decimal::render,
    literals::{DateGranularity, DateTimeValue, TimeValue, TimezoneValue},
    lower::{
        branch_units::UnitSource,
        display::{Format, Size},
    },
};
use crate::runtime::{
    eval::cells,
    math::{
        naturals as n,
        rationals::{self as q, Parts},
    },
    Segment, SharedAnswer, Temporal,
};

impl super::AnswerFormats {
    /// The source of the unit of a value that an instance received, and the caller path of
    /// the instance that passed it.
    pub(super) fn passed_unit(
        &self,
        answer: &SharedAnswer,
        instance: usize,
        field: &str,
    ) -> Option<(usize, &UnitSource)> {
        use crate::runtime::eval::heap::Seg;
        let heap = answer.heap();
        let d = cells::instance_definition(heap, instance);
        let label = answer.sources().definitions[d].label(field)?;
        let (above, step) = cells::path_step(heap, cells::instance_path(heap, instance))?;
        match step {
            Seg::Application(application) => {
                Some((above, self.passed.values.get(&(d, application, label))?))
            }
            Seg::Position(_) => {
                let source = self.passed.dictated.get(&(d, label))?;
                Some((cells::path_step(heap, above)?.0, source))
            }
            Seg::Label(_) => None,
        }
    }

    fn caller_path(&self, answer: &SharedAnswer, mut path: usize) -> Option<Vec<Segment>> {
        let mut steps = Vec::new();
        while let Some((above, step)) = cells::path_step(answer.heap(), path) {
            steps.push(step);
            path = above;
        }
        steps.reverse();
        self.execution.caller_path(&steps)
    }

    /// The unit that a value asks for, and the instance that sizes it. It follows the
    /// applicable branch of a rule, the rules that this branch reads, and values passed from
    /// one instance to another.
    pub(super) fn preferred<'a>(
        &'a self,
        answer: &mut SharedAnswer,
        path: &[Segment],
        rule: Option<(usize, usize)>,
        input: Option<&'a [Segment]>,
        style: Option<&'a std::sync::Arc<Format>>,
    ) -> Option<(Vec<Segment>, &'a std::sync::Arc<Format>)> {
        let mut key = rule;
        let mut path = path.to_vec();
        let (mut input, mut style) = (input, style);
        let mut receiver = None;
        let found = loop {
            if let Some(rule) = key.and_then(|key| self.branches.get(&key)) {
                let index = match &rule.selector {
                    None => 0,
                    Some(name) => {
                        let selector = [&path[..], &[Segment::Member(name.clone())]].concat();
                        let CoreOutcome::Val(id) = on_demand(answer.outcome_at(&selector))? else {
                            return None;
                        };
                        let index =
                            cells::num_of(answer.heap(), id).expect("BUG: a branch has a number");
                        let index = q::small_integer(&index).expect("BUG: a branch is an integer");
                        usize::try_from(index).expect("BUG: a branch is an index")
                    }
                };
                let source = &rule.branches[index];
                (input, style) = (source.input.as_deref(), source.format.as_ref());
                key = self.source_rule(answer, &mut path, source);
                if key.is_some() {
                    continue;
                }
            }
            let Some(field) = input else {
                break style.map(|style| (path, style));
            };
            if let Some(supplied) = self.supplied(&path, Some(field)) {
                break Some((supplied.owner_path(&path, field), &supplied.style));
            }
            let (last, above) = field.split_last()?;
            let (Segment::Member(name), owner) = (last, [&path[..], above].concat()) else {
                break style.map(|style| (path, style));
            };
            let instance = if owner.is_empty() {
                None
            } else {
                match on_demand(answer.outcome_at(&owner)) {
                    Some(CoreOutcome::Val(id)) => cells::instance_of_value(answer.heap(), id),
                    _ => None,
                }
            };
            let Some(instance) = instance else {
                break style.map(|style| (path, style));
            };
            // A command such as `last` returns a row that the request numbers in its list.
            let row = cells::instance_path(answer.heap(), instance);
            if let Some(row) = self.caller_path(answer, row) {
                let field = std::slice::from_ref(last);
                if let Some(supplied) = self.supplied(&row, Some(field)) {
                    break Some((supplied.owner_path(&row, field), &supplied.style));
                }
            }
            let own = self.row_style(answer, instance, name);
            if let Some((style, true)) = own {
                break Some((owner, style));
            }
            if let Some((above, source)) = self.passed_unit(answer, instance, name) {
                let definition = cells::instance_definition(answer.heap(), instance);
                receiver.get_or_insert((owner, definition));
                path = self.caller_path(answer, above)?;
                (input, style) = (source.input.as_deref(), source.format.as_ref());
                key = self.source_rule(answer, &mut path, source);
                continue;
            }
            break match own {
                Some((style, _)) if matches!(owner.last(), Some(Segment::Position(_))) => {
                    Some((owner, style))
                }
                _ => style.map(|style| (path, style)),
            };
        }?;
        // The instance that receives an amount sizes its unit.
        if let (Some((owner, definition)), Format::Amount { measure, name, .. }) =
            (receiver, found.1.as_ref())
        {
            let bare = name.rsplit('.').next().expect("BUG: a unit has a name");
            let units = self.passed.units.get(&(definition, *measure));
            if let Some(unit) = units.and_then(|units| units.get(bare)) {
                return Some((owner, unit));
            }
        }
        Some(found)
    }

    /// The rule that a value comes from, when its branches prefer different units.
    fn source_rule(
        &self,
        answer: &mut SharedAnswer,
        path: &mut Vec<Segment>,
        source: &UnitSource,
    ) -> Option<(usize, usize)> {
        let (instance, name) = source.rule.as_ref()?;
        let below = [&path[..], instance].concat();
        let definition = self.definition_at(answer, &below)?;
        let key = (
            definition,
            answer.sources().definitions[definition].label(name)?,
        );
        self.branches.contains_key(&key).then(|| {
            *path = below;
            key
        })
    }

    fn definition_at(&self, answer: &mut SharedAnswer, owner: &[Segment]) -> Option<usize> {
        if owner.is_empty() {
            return Some(self.public);
        }
        let CoreOutcome::Val(id) = on_demand(answer.outcome_at(owner))? else {
            return None;
        };
        let instance = cells::instance_of_value(answer.heap(), id)?;
        Some(cells::instance_definition(answer.heap(), instance))
    }

    pub(super) fn row_unit(
        &self,
        answer: &mut SharedAnswer,
        path: &[Segment],
        input: &[Segment],
    ) -> Option<(Vec<Segment>, &std::sync::Arc<Format>, bool)> {
        let (Segment::Member(field), prefix) = input.split_last()? else {
            return None;
        };
        let owner = [path, prefix].concat();
        if !matches!(owner.last(), Some(Segment::Position(_))) {
            return None;
        }
        let CoreOutcome::Val(id) = on_demand(answer.outcome_at(&owner))? else {
            return None;
        };
        let instance = cells::instance_of_value(answer.heap(), id)?;
        let (style, written) = self.row_style(answer, instance, field)?;
        Some((owner, style, written))
    }

    /// The unit of a field of a row, and whether a written row declares it.
    pub(super) fn row_style(
        &self,
        answer: &SharedAnswer,
        row: usize,
        field: &str,
    ) -> Option<(&std::sync::Arc<Format>, bool)> {
        let heap = answer.heap();
        let d = cells::instance_definition(heap, row);
        let label = answer.sources().definitions[d].label(field)?;
        if let Some((_, crate::runtime::eval::heap::Seg::Application(app))) =
            cells::path_step(heap, cells::instance_path(heap, row))
        {
            if let Some(unit) = self.written_units.get(&(d, app, label)) {
                return Some((unit, true));
            }
        }
        Some((self.styles.get(&(d, label))?, false))
    }
}

impl Outcome {
    fn present<'a, T>(
        &'a self,
        read: impl FnOnce(
            &mut SharedAnswer,
            &[Segment],
            Option<&'a Format>,
            Temporal,
            Value,
        ) -> Option<T>,
    ) -> Option<T> {
        let value = self.value()?;
        let mut answer = self.0.state.borrow_mut();
        let (path, definition, label) = match &self.0.target {
            Target::Root(label) => (&[][..], self.0.formats.public, Some(*label)),
            Target::Nested(parts) => {
                let (last, path) = parts.split_last()?;
                match last {
                    Segment::Member(name) | Segment::Application(name) => {
                        let CoreOutcome::Val(id) = on_demand(answer.outcome_at(path))? else {
                            return None;
                        };
                        let instance = cells::instance_of_value(answer.heap(), id)?;
                        let d = cells::instance_definition(answer.heap(), instance);
                        (path, d, answer.sources().definitions[d].label(name))
                    }
                    Segment::Position(_) => {
                        // A written value retains the unit of its own literal,
                        // even when a filter changes the item's position.
                        if let Some(trace) = on_demand(answer.trace_at(parts)) {
                            if let Some(step) = trace.last() {
                                if let Some(style) = step.origins.iter().find_map(|origin| {
                                    self.0.formats.step_styles.get(&origin.span.file)?.get(&(
                                        step.step.place.expr,
                                        origin.span.start,
                                        origin.span.end,
                                    ))
                                }) {
                                    let instance = trace.instance(step);
                                    return read(
                                        &mut answer,
                                        &instance,
                                        style.format.as_deref(),
                                        style.temporal,
                                        value,
                                    );
                                }
                            }
                        }
                        let (Segment::Member(name), owner) = path.split_last()? else {
                            return None;
                        };
                        let d = if owner.is_empty() {
                            self.0.formats.public
                        } else {
                            let CoreOutcome::Val(id) = on_demand(answer.outcome_at(owner))? else {
                                return None;
                            };
                            let instance = cells::instance_of_value(answer.heap(), id)?;
                            cells::instance_definition(answer.heap(), instance)
                        };
                        (owner, d, answer.sources().definitions[d].label(name))
                    }
                }
            }
        };
        let decl = label.and_then(|l| answer.sources().definitions[definition].members.get(&l));
        let temporal = label
            .and_then(|l| {
                self.0
                    .formats
                    .temporal_ranges
                    .get(&(definition, l))
                    .copied()
            })
            .unwrap_or_else(|| decl.map_or(Temporal::Plain, |m| m.temporal));
        let input = label.and_then(|l| {
            let key = (definition, l);
            if let Some(sum) = self.0.formats.sum_inputs.get(&key) {
                let list = &sum[..sum.len() - 2];
                let CoreOutcome::Val(id) = on_demand(answer.outcome_at(&[path, list].concat()))?
                else {
                    return None;
                };
                return (cells::list_len(answer.heap(), id) == Some(1)).then_some(sum);
            }
            self.0.formats.inputs.get(&key)
        });
        let input = input.map(AsRef::as_ref).or(match &self.0.target {
            Target::Nested(parts) => parts
                .last()
                .filter(|part| matches!(part, Segment::Member(_)))
                .map(std::slice::from_ref),
            Target::Root(_) => None,
        });
        let formats = &self.0.formats;
        let key = label.map(|label| (definition, label));
        let style = key.and_then(|key| formats.styles.get(&key));
        let found = if key.is_some_and(|key| formats.sum_inputs.contains_key(&key)) {
            // The sum of one row has the unit that the row was supplied in or that it sizes.
            if let Some(supplied) = formats.supplied(path, input) {
                let input = input.expect("BUG: a supplied style has an input");
                Some((supplied.owner_path(path, input), &supplied.style))
            } else {
                input
                    .and_then(|input| formats.row_unit(&mut answer, path, input))
                    .map(|(owner, style, _)| (owner, style))
            }
        } else {
            formats.preferred(&mut answer, path, key, input, style)
        };
        if let Some((owner, style)) = found {
            return read(&mut answer, &owner, Some(style), temporal, value);
        }
        let style = style.map(AsRef::as_ref);

        read(&mut answer, path, style, temporal, value)
    }

    /// The unit that the spec asks for: `usd` for `rule fee: price as usd`. The result has
    /// another unit when this one has no size.
    pub fn preferred_unit(&self) -> Option<&str> {
        fn name(style: &Format) -> Option<&str> {
            match style {
                Format::Amount { name, .. } => name.rsplit('.').next(),
                Format::Ratio(name, _) => Some(name),
                Format::Range(Some(low), Some(high)) => match (low.as_ref(), high.as_ref()) {
                    (Format::Range(..), _) | (_, Format::Range(..)) => None,
                    (low, high) => name(low).filter(|unit| name(high) == Some(unit)),
                },
                _ => None,
            }
        }
        self.present(|_, _, style, temporal, value| {
            if temporal != Temporal::Plain
                || matches!(value, Value::List { .. } | Value::Keyed { .. })
            {
                return None;
            }
            style.and_then(name)
        })
    }

    /// The units that the instance of this value has for it. `amount_in` and `ratio_in` read the
    /// value in them; a unit without a size has no value there. Empty for other result types.
    pub fn units(&self) -> Vec<&str> {
        enum Names {
            Measure(usize, usize),
            Ratio(usize),
        }
        let formats = &self.0.formats;
        let found = self.present(|answer, path, style, temporal, value| {
            if temporal != Temporal::Plain {
                return None;
            }
            match (style, value) {
                (
                    Some(Format::Amount {
                        measure, receiver, ..
                    }),
                    Value::Amount(..),
                ) => {
                    let owner = [path, receiver].concat();
                    let definition = formats.definition_at(answer, &owner)?;
                    Some(Names::Measure(definition, *measure))
                }
                (_, Value::Ratio(_)) => Some(Names::Ratio(formats.definition_at(answer, path)?)),
                _ => None,
            }
        });
        let mut units: Vec<&str> = match found {
            None => return Vec::new(),
            Some(Names::Measure(definition, measure)) => formats
                .units
                .get(&(definition, measure))
                .map(|table| table.keys().map(String::as_str).collect())
                .unwrap_or_default(),
            Some(Names::Ratio(definition)) => {
                let mut names = vec!["percent", "permille"];
                names.extend(formats.ratio_names(definition));
                names
            }
        };
        if let Some(preferred) = self.preferred_unit() {
            if !units.contains(&preferred) {
                units.push(preferred);
            }
        }
        units
    }

    /// The displayed unit and exact magnitude, before decimal formatting.
    /// Returns None for other result types.
    pub fn amount(&self) -> Option<(&str, q::Rational)> {
        self.present(|answer, path, style, temporal, value| {
            let Value::Amount(x, _) = value else {
                return None;
            };
            if temporal != Temporal::Plain {
                return None;
            }
            let (name, above, below) =
                sized_magnitude(&self.0.formats, answer, path, style, &q::parts(&x))?;
            Some((name, q::ratio(x.is_negative(), above, below)))
        })
    }

    /// Exact magnitude in a unit of the result's own measure and instance.
    /// Use the local unit name. Unknown units and unavailable sizes return None.
    pub fn amount_in(&self, unit: &str) -> Option<q::Rational> {
        self.present(|answer, path, style, temporal, value| {
            if temporal != Temporal::Plain {
                return None;
            }
            let Value::Amount(x, _) = value else {
                return None;
            };
            let x = q::parts(&x);
            self.convert_amount(answer, path, style, unit, &x)
                .or_else(|| {
                    let Target::Root(label) = self.0.target else {
                        return None;
                    };
                    let input = self
                        .0
                        .formats
                        .sum_inputs
                        .get(&(self.0.formats.public, label))?;
                    self.sum_in(answer, input, unit, &x)
                })
        })
    }

    // A row-local unit can express the sum when every row uses the same
    // scale. Compare one canonical unit so a zero total cannot mask a mismatch.
    fn sum_in(
        &self,
        answer: &mut SharedAnswer,
        input: &[Segment],
        unit: &str,
        x: &Parts,
    ) -> Option<q::Rational> {
        let position = input.len() - 2;
        let CoreOutcome::Val(list) = on_demand(answer.outcome_at(&input[..position]))? else {
            return None;
        };
        let len = cells::list_len(answer.heap(), list)?;
        if len < 2 {
            return None;
        }
        let mut row = input.to_vec();
        let one = q::parts(&q::from_i64(1));
        let mut scale: Option<q::Rational> = None;
        for i in 1..=len {
            row[position] = Segment::Position(i);
            let (owner, style, _) = self.0.formats.row_unit(answer, &[], &row)?;
            let next = self.convert_amount(answer, &owner, Some(style), unit, &one)?;
            if let Some(first) = &scale {
                if first != &next {
                    return None;
                }
            } else {
                scale = Some(next);
            }
        }
        let scale = q::parts(&scale?);
        Some(q::ratio(
            x.is_negative(),
            n::multiply(x.numerator(), scale.numerator()),
            n::multiply(x.denominator(), scale.denominator()),
        ))
    }

    /// Convert both endpoints using each endpoint's own instance.
    pub fn amount_range_in(&self, unit: &str) -> Option<(q::Rational, q::Rational)> {
        self.present(|answer, path, style, temporal, value| {
            if temporal != Temporal::Plain {
                return None;
            }
            let Value::Range(ends) = value else {
                return None;
            };
            let Format::Range(left, right) = style? else {
                return None;
            };
            let (Value::Amount(low, _), Value::Amount(high, _)) = ends.into_pair() else {
                return None;
            };
            Some((
                self.convert_amount(answer, path, left.as_deref(), unit, &q::parts(&low))?,
                self.convert_amount(answer, path, right.as_deref(), unit, &q::parts(&high))?,
            ))
        })
    }

    fn convert_amount(
        &self,
        answer: &mut SharedAnswer,
        path: &[Segment],
        style: Option<&Format>,
        unit: &str,
        x: &Parts,
    ) -> Option<q::Rational> {
        let Format::Amount {
            measure,
            receiver,
            name,
            ..
        } = style?
        else {
            return None;
        };
        if name.rsplit('.').next()?.eq_ignore_ascii_case(unit) {
            let (_, above, below) = magnitude(answer, path, style, x)?;
            return Some(q::ratio(x.is_negative(), above, below));
        }
        let mut owner = path.to_vec();
        owner.extend_from_slice(receiver);
        let definition = self.0.formats.definition_at(answer, &owner)?;
        // A unit of an extension that only the result's spec reads has one size.
        let formats = &self.0.formats;
        let size = formats.unit_size(definition, *measure, unit).or_else(|| {
            formats
                .unit_size(formats.public, *measure, unit)
                .filter(|size| !matches!(size.as_ref(), Size::Instance(..)))
        })?;
        let (above, below) = scaled_parts(answer, &owner, &size, x)?;
        Some(q::ratio(x.is_negative(), above, below))
    }

    /// Exact magnitude in a built-in ratio unit, an unambiguous local unit, a unit by its full
    /// name, or the preferred unit.
    pub fn ratio_in(&self, unit: &str) -> Option<q::Rational> {
        let Value::Ratio(value) = self.value()? else {
            return None;
        };
        let factor = self.present(|answer, path, style, _, _| {
            if let Some(Format::Ratio(name, factor)) = style {
                if name == unit {
                    return Some(factor.clone());
                }
            }
            let d = if path.is_empty() {
                self.0.formats.public
            } else {
                let CoreOutcome::Val(id) = on_demand(answer.outcome_at(path))? else {
                    return None;
                };
                let instance = cells::instance_of_value(answer.heap(), id)?;
                cells::instance_definition(answer.heap(), instance)
            };
            self.0.formats.ratio_factor(d, unit)
        })?;
        let value = q::parts(&value);
        let factor = q::parts(&factor);
        Some(q::ratio(
            value.is_negative(),
            n::multiply(value.numerator(), factor.numerator()),
            n::multiply(value.denominator(), factor.denominator()),
        ))
    }

    fn selected_style(
        &self,
        answer: &mut SharedAnswer,
        temporal: Temporal,
        style: Option<&Format>,
    ) -> Option<Format> {
        let (parent, label, position) = match &self.0.target {
            Target::Root(label) => (&[][..], *label, None),
            Target::Nested(parts) => {
                let (parts, position) = match parts.as_slice() {
                    [prefix @ .., Segment::Position(n)] => (prefix, Some(*n)),
                    other => (other, None),
                };
                let (Segment::Member(name), parent) = parts.split_last()? else {
                    return None;
                };
                let d = if parent.is_empty() {
                    self.0.formats.public
                } else {
                    let CoreOutcome::Val(id) = on_demand(answer.outcome_at(parent))? else {
                        return None;
                    };
                    cells::instance_definition(
                        answer.heap(),
                        cells::instance_of_value(answer.heap(), id)?,
                    )
                };
                (
                    parent,
                    answer.sources().definitions[d].label(name)?,
                    position,
                )
            }
        };
        zone_style(answer, parent, label, temporal, style, position)
    }

    /// Format a scalar or range on first use. A violation, a structured
    /// collection or an unavailable display unit has no scalar text.
    #[must_use]
    pub fn format(&self) -> Option<&str> {
        self.0
            .formatted
            .get_or_init(|| {
                self.present(|answer, path, style, temporal, value| {
                    if temporal != Temporal::Plain
                        && matches!(value, Value::Amount(..) | Value::Range(_))
                    {
                        if let Some(selected) = self.selected_style(answer, temporal, style) {
                            return step_text(
                                &self.0.formats,
                                answer,
                                path,
                                Some(&selected),
                                temporal,
                                value,
                            );
                        }
                    }
                    step_text(&self.0.formats, answer, path, style, temporal, value)
                })
            })
            .as_deref()
    }
}

pub(super) fn zone_style(
    answer: &mut SharedAnswer,
    parent: &[Segment],
    label: usize,
    temporal: Temporal,
    style: Option<&Format>,
    position: Option<usize>,
) -> Option<Format> {
    let mut path = parent.to_vec();
    path.push(Segment::Member(format!("#zone{label}")));
    if let Some(position) = position {
        path.push(Segment::Position(position));
    }
    let CoreOutcome::Val(id) = on_demand(answer.outcome_at(&path))? else {
        return None;
    };
    if cells::list_len(answer.heap(), id).is_some() {
        let (a, b) = match style {
            Some(Format::Range(a, b)) => (a.as_deref(), b.as_deref()),
            _ => (None, None),
        };
        let mut endpoint = |index, style: Option<&Format>| {
            path.push(Segment::Position(index));
            let result = on_demand(answer.outcome_at(&path));
            path.pop();
            let CoreOutcome::Val(id) = result? else {
                return None;
            };
            offset_style(answer, id, temporal, style)
                .or_else(|| style.cloned())
                .map(std::sync::Arc::new)
        };
        return Some(Format::Range(endpoint(1, a), endpoint(2, b)));
    }
    offset_style(answer, id, temporal, style)
}

fn offset_style(
    answer: &SharedAnswer,
    id: usize,
    temporal: Temporal,
    style: Option<&Format>,
) -> Option<Format> {
    let crate::runtime::eval::heap::Cell::Num(seconds) = answer.heap().cells[id] else {
        unreachable!("BUG: a timezone is numeric");
    };
    let delta = i32::try_from(
        q::small_integer(&answer.heap().rational(seconds)).expect("BUG: UTC offset is integral"),
    )
    .expect("BUG: UTC offset fits in seconds");
    let zone = TimezoneValue::from_offset_seconds(delta).expect("BUG: checked UTC offset");
    match (temporal, style) {
        (Temporal::Time, Some(Format::Time(None))) if delta == 0 => None,
        (Temporal::Time, _) => Some(Format::Time(Some(zone))),
        (Temporal::Date, Some(Format::Date(granularity, old)))
            if old.is_some() || zone.offset_minutes != 0 =>
        {
            Some(Format::Date(*granularity, Some(zone)))
        }
        (Temporal::Date, None) => Some(Format::Date(DateGranularity::DateTime, Some(zone))),
        _ => None,
    }
}

fn magnitude<'a>(
    answer: &mut SharedAnswer,
    path: &[Segment],
    style: Option<&'a Format>,
    x: &Parts,
) -> Option<(&'a str, n::Natural, n::Natural)> {
    let Format::Amount {
        name,
        receiver,
        size,
        multiple,
        ..
    } = style?
    else {
        return None;
    };
    let mut owner = path.to_vec();
    owner.extend_from_slice(receiver);
    let (above, below) = scaled_parts(answer, &owner, size, x)?;
    let m = q::parts(multiple);
    Some((
        name,
        n::multiply(&above, m.denominator()),
        n::multiply(&below, m.numerator()),
    ))
}

/// The magnitude in the unit of the style, or in the first unit of its measure that has a
/// size in this instance.
fn sized_magnitude<'a>(
    formats: &'a super::AnswerFormats,
    answer: &mut SharedAnswer,
    path: &[Segment],
    style: Option<&'a Format>,
    x: &Parts,
) -> Option<(&'a str, n::Natural, n::Natural)> {
    if let Some(found) = magnitude(answer, path, style, x) {
        return Some(found);
    }
    let Format::Amount {
        measure,
        receiver,
        name,
        ..
    } = style?
    else {
        return None;
    };
    let owner = [path, receiver].concat();
    let definition = formats.definition_at(answer, &owner)?;
    let units = formats.units.get(&(definition, *measure))?;
    let sized = units.iter().find_map(|(name, size)| {
        let (above, below) = scaled_parts(answer, &owner, size, x)?;
        Some((name.as_str(), above, below))
    });
    // Zero is zero in every unit, whatever its size.
    sized.or_else(|| {
        n::is_zero(x.numerator()).then(|| (name.as_str(), x.numerator().clone(), n::from_u128(1)))
    })
}

/// Express one target unit in the source unit. Both magnitudes are for a
/// single canonical unit, so this also works when the converted value is zero.
pub(super) fn conversion_rule(source: &Explanation, target: &Explanation) -> Option<String> {
    let mut answer = target.shared.state.borrow_mut();
    let one = q::parts(&q::from_i64(1));
    let (from, source_n, source_d) = magnitude(
        &mut answer,
        &source.owner_path(),
        source.style.as_deref(),
        &one,
    )?;
    let (to, target_n, target_d) = magnitude(
        &mut answer,
        &target.owner_path(),
        target.style.as_deref(),
        &one,
    )?;
    let factor = render(
        false,
        &n::multiply(&source_n, &target_d),
        &n::multiply(&source_d, &target_n),
    );
    let rule = format!("1 {to} is {factor} {from}");
    match target.style.as_deref() {
        Some(Format::Amount {
            size: Size::Instance(_, _, Some(reference)),
            ..
        }) => Some(format!("{rule} ({reference})")),
        _ => Some(rule),
    }
}

fn scaled_parts(
    answer: &mut SharedAnswer,
    owner: &[Segment],
    size: &Size,
    x: &Parts,
) -> Option<(n::Natural, n::Natural)> {
    let size = match size {
        Size::Fixed(_) | Size::Compound(..) => q::parts(&size.constant()?),
        Size::Instance(measure, unit, reference) => {
            // A rate member can be settled even when no expression read this unit.
            let outcome = on_demand(answer.unit_size(owner, *measure, *unit)).or_else(|| {
                let mut path = owner.to_vec();
                path.extend(super::segments(reference.as_deref()?)?);
                on_demand(answer.outcome_at(&path))
            })?;
            let CoreOutcome::Val(id) = outcome else {
                return None;
            };
            q::parts(&cells::num_of(answer.heap(), id).expect("BUG: unit size is numeric"))
        }
    };
    if size.is_negative() || n::is_zero(size.numerator()) {
        return None;
    }
    Some((
        n::multiply(x.numerator(), size.denominator()),
        n::multiply(x.denominator(), size.numerator()),
    ))
}

pub(super) fn step_text(
    formats: &super::AnswerFormats,
    answer: &mut SharedAnswer,
    path: &[Segment],
    style: Option<&Format>,
    temporal: Temporal,
    value: Value,
) -> Option<String> {
    match value {
        Value::Range(pair) => {
            let (lo, hi) = pair.into_pair();
            let (a, b) = match style {
                Some(Format::Range(a, b)) => (a.as_deref(), b.as_deref()),
                _ => (style, style),
            };
            let first = format_endpoint(formats, answer, path, a, temporal, lo)?;
            let last = format_endpoint(formats, answer, path, b, temporal, hi)?;
            Some(format!("{first}...{last}"))
        }
        other => format_endpoint(formats, answer, path, style, temporal, other),
    }
}

fn format_endpoint(
    formats: &super::AnswerFormats,
    answer: &mut SharedAnswer,
    path: &[Segment],
    style: Option<&Format>,
    temporal: Temporal,
    value: Value,
) -> Option<String> {
    match value {
        Value::Text(s) => Some(s),
        Value::Boolean(b) => Some(b.to_string()),
        Value::Number(x) => Some(render(x.is_negative(), &x.numerator(), &x.denominator())),
        Value::Ratio(x) => {
            let x = q::parts(&x);
            let (name, factor) = match style {
                Some(Format::Ratio(name, factor)) => (name.as_str(), q::parts(factor)),
                _ => ("percent", q::parts(&q::from_i64(100))),
            };
            let number = render(
                x.is_negative(),
                &n::multiply(x.numerator(), factor.numerator()),
                &n::multiply(x.denominator(), factor.denominator()),
            );
            Some(match name {
                "percent" => format!("{number}%"),
                "permille" => format!("{number}%%"),
                _ => format!("{number} {name}"),
            })
        }
        Value::Amount(x, _) if matches!(style, Some(Format::Time(_))) => {
            clock(x, Temporal::Time, style)
        }
        Value::Amount(x, _)
            if temporal != Temporal::Plain || matches!(style, Some(Format::Date(..))) =>
        {
            clock(x, temporal, style)
        }
        Value::Amount(x, _) => {
            let (name, above, below) =
                sized_magnitude(formats, answer, path, style, &q::parts(&x))?;
            Some(format!(
                "{} {name}",
                render(x.is_negative(), &above, &below)
            ))
        }
        Value::Range(_) | Value::Instance | Value::Keyed { .. } | Value::List { .. } => None,
    }
}

fn clock(x: q::Rational, kind: Temporal, style: Option<&Format>) -> Option<String> {
    let q::Exact::Value(micros) = q::multiply(&x, &q::from_i64(1_000_000)) else {
        return None;
    };
    let instant = i64::try_from(q::small_integer(&micros)?).ok()?;
    let timezone = match style {
        Some(Format::Date(_, zone) | Format::Time(zone)) => zone.clone(),
        _ => Some(TimezoneValue { offset_minutes: 0 }),
    };
    let offset = timezone.as_ref().map_or(0, TimezoneValue::offset_seconds);
    let local = instant.checked_add(i64::from(offset) * 1_000_000)?;
    if kind == Temporal::Time {
        let t = jiff::tz::Offset::UTC
            .to_datetime(crate::runtime::date_at(local.rem_euclid(86_400_000_000)).ok()?);
        return Some(
            TimeValue {
                hour: t.hour() as u8,
                minute: t.minute() as u8,
                second: t.second() as u8,
                microsecond: t.subsec_nanosecond() as u32 / 1000,
                timezone,
            }
            .to_string(),
        );
    }
    let zone = jiff::tz::Offset::from_seconds(offset).expect("BUG: validated fixed offset");
    let t = zone.to_datetime(crate::runtime::date_at(instant).ok()?);
    let granularity = match style {
        _ if t.time() != jiff::civil::Time::MIN => DateGranularity::DateTime,
        Some(Format::Date(DateGranularity::Year | DateGranularity::YearMonth, _))
            if t.day() != 1 =>
        {
            DateGranularity::Full
        }
        Some(Format::Date(DateGranularity::Year, _)) if t.month() != 1 => {
            DateGranularity::YearMonth
        }
        Some(Format::Date(DateGranularity::IsoWeek { .. }, _))
            if t.weekday() != jiff::civil::Weekday::Monday =>
        {
            DateGranularity::Full
        }
        Some(Format::Date(DateGranularity::IsoWeek { .. }, _)) => DateGranularity::IsoWeek {
            iso_year: t.iso_week_date().year().into(),
            week: t.iso_week_date().week() as u32,
        },
        Some(Format::Date(g, _)) => *g,
        _ => DateGranularity::DateTime,
    };
    Some(
        DateTimeValue {
            year: t.year().into(),
            month: t.month() as u32,
            day: t.day() as u32,
            hour: t.hour() as u32,
            minute: t.minute() as u32,
            second: t.second() as u32,
            microsecond: t.subsec_nanosecond() as u32 / 1000,
            timezone,
            granularity,
        }
        .to_string(),
    )
}
