use super::{on_demand, CoreOutcome, Explanation, Outcome, Target, Value};
use crate::compiler::{
    api::decimal::render,
    literals::{DateGranularity, DateTimeValue, TimeValue, TimezoneValue},
    lower::display::{Format, Size},
};
use crate::runtime::{
    eval::cells,
    math::{
        naturals as n,
        rationals::{self as q, Parts},
    },
    Segment, SharedAnswer, Temporal,
};
use chrono::{Datelike, Timelike};

impl super::AnswerFormats {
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
        let input = input.map(AsRef::as_ref);
        if let Some(supplied) = self.0.formats.supplied(path, input) {
            return read(
                &mut answer,
                &supplied.owner_path(path, input.expect("BUG: a supplied style has an input")),
                Some(&supplied.style),
                temporal,
                value,
            );
        }
        if let Some((owner, style, _)) =
            input.and_then(|input| self.0.formats.row_unit(&mut answer, path, input))
        {
            return read(&mut answer, &owner, Some(style), temporal, value);
        }
        let style = label
            .and_then(|l| self.0.formats.styles.get(&(definition, l)))
            .map(AsRef::as_ref);

        read(&mut answer, path, style, temporal, value)
    }

    /// The displayed unit and exact magnitude, before decimal formatting.
    /// Returns None for other result types or an unavailable unit size.
    pub fn amount(&self) -> Option<(&str, q::Rational)> {
        self.present(|answer, path, style, temporal, value| {
            let Value::Amount(x, _) = value else {
                return None;
            };
            if temporal != Temporal::Plain {
                return None;
            }
            let (name, above, below) = magnitude(answer, path, style, &q::parts(&x))?;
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
        let definition = if owner.is_empty() {
            self.0.formats.public
        } else {
            let CoreOutcome::Val(id) = on_demand(answer.outcome_at(&owner))? else {
                return None;
            };
            let instance = cells::instance_of_value(answer.heap(), id)?;
            cells::instance_definition(answer.heap(), instance)
        };
        let size = self.0.formats.unit_size(definition, *measure, unit)?;
        let (above, below) = scaled_parts(answer, &owner, &size, x)?;
        Some(q::ratio(x.is_negative(), above, below))
    }

    /// Exact magnitude in a built-in ratio unit or an unambiguous local unit.
    pub fn ratio_in(&self, unit: &str) -> Option<q::Rational> {
        let Value::Ratio(value) = self.value()? else {
            return None;
        };
        let factor = self.present(|answer, path, _, _, _| {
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
                            return step_text(answer, path, Some(&selected), temporal, value);
                        }
                    }
                    step_text(answer, path, style, temporal, value)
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
            let first = format_endpoint(answer, path, a, temporal, lo)?;
            let last = format_endpoint(answer, path, b, temporal, hi)?;
            Some(format!("{first}...{last}"))
        }
        other => format_endpoint(answer, path, style, temporal, other),
    }
}

fn format_endpoint(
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
            let (name, above, below) = magnitude(answer, path, style, &q::parts(&x))?;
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
        let t = crate::runtime::date_at(local.rem_euclid(86_400_000_000)).ok()?;
        return Some(
            TimeValue {
                hour: t.hour() as u8,
                minute: t.minute() as u8,
                second: t.second() as u8,
                microsecond: t.timestamp_subsec_micros(),
                timezone,
            }
            .to_string(),
        );
    }
    let t = crate::runtime::date_at(local).ok()?;
    let granularity = match style {
        _ if t.num_seconds_from_midnight() != 0 || t.timestamp_subsec_micros() != 0 => {
            DateGranularity::DateTime
        }
        Some(Format::Date(DateGranularity::Year | DateGranularity::YearMonth, _))
            if t.day() != 1 =>
        {
            DateGranularity::Full
        }
        Some(Format::Date(DateGranularity::Year, _)) if t.month() != 1 => {
            DateGranularity::YearMonth
        }
        Some(Format::Date(DateGranularity::IsoWeek { .. }, _))
            if t.weekday() != chrono::Weekday::Mon =>
        {
            DateGranularity::Full
        }
        Some(Format::Date(DateGranularity::IsoWeek { .. }, _)) => DateGranularity::IsoWeek {
            iso_year: t.iso_week().year(),
            week: t.iso_week().week(),
        },
        Some(Format::Date(g, _)) => *g,
        _ => DateGranularity::DateTime,
    };
    Some(
        DateTimeValue {
            year: t.year(),
            month: t.month(),
            day: t.day(),
            hour: t.hour(),
            minute: t.minute(),
            second: t.second(),
            microsecond: t.timestamp_subsec_micros(),
            timezone,
            granularity,
        }
        .to_string(),
    )
}
