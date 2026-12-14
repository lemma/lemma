use super::{CoreOutcome, Explanation, Outcome, Target, Value};
use crate::{
    api::decimal::render,
    literals::{DateGranularity, DateTimeValue, TimeValue, TimezoneValue},
    lower::display::{Format, Size},
};
use chrono::{Datelike, Timelike};
use lemma_core::{
    eval::cells,
    math::{
        naturals as n,
        rationals::{self as q, Parts},
    },
    Segment, SharedAnswer, Temporal,
};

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
            Target::Root(label) => (&[][..], 0, Some(*label)),
            Target::Nested(parts) => {
                let (last, path) = parts.split_last()?;
                match last {
                    Segment::Member(name) | Segment::Application(name) => {
                        let CoreOutcome::Val(id) = answer.outcome_at(path)? else {
                            return None;
                        };
                        let instance = cells::instance_of_value(answer.heap(), id)?;
                        let d = cells::instance_definition(answer.heap(), instance);
                        (path, d, answer.sources().definitions[d].label(name))
                    }
                    Segment::Position(_) => (path, 0, None),
                }
            }
        };
        let decl = label.and_then(|l| answer.sources().definitions[definition].members.get(&l));
        let temporal = decl.map_or(Temporal::Plain, |m| m.temporal);
        let input = label.and_then(|l| self.0.formats.inputs.get(&(definition, l)));
        if let Some(supplied) = self.0.formats.supplied(path, input.map(AsRef::as_ref)) {
            return read(
                &mut answer,
                &supplied.owner,
                Some(&supplied.style),
                temporal,
                value,
            );
        }
        let style = label
            .and_then(|l| self.0.formats.styles.get(&(definition, l)))
            .map(AsRef::as_ref);

        read(&mut answer, path, style, temporal, value)
    }

    /// The displayed unit and exact magnitude, before decimal formatting.
    /// Returns None for other result types or an unavailable unit size.
    pub fn amount(&self) -> Option<(&str, Parts)> {
        self.present(|answer, path, style, temporal, value| {
            let Value::Amount(x, _) = value else {
                return None;
            };
            if temporal != Temporal::Plain {
                return None;
            }
            let (name, above, below) = magnitude(answer, path, style, &x)?;
            Some((name, q::parts(&q::ratio(x.is_negative(), above, below))))
        })
    }

    /// Exact magnitude in a unit of the result's own measure and instance.
    /// Use the local unit name. Unknown units and unavailable sizes return None.
    pub fn amount_in(&self, unit: &str) -> Option<Parts> {
        self.present(|answer, path, style, temporal, value| {
            let Value::Amount(x, _) = value else {
                return None;
            };
            if temporal != Temporal::Plain {
                return None;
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
            if name.rsplit('.').next()?.eq_ignore_ascii_case(unit) {
                let (_, above, below) = magnitude(answer, path, style, &x)?;
                return Some(q::parts(&q::ratio(x.is_negative(), above, below)));
            }
            let mut owner = path.to_vec();
            owner.extend(receiver.iter().cloned().map(Segment::Application));
            let definition = if owner.is_empty() {
                0
            } else {
                let CoreOutcome::Val(id) = answer.outcome_at(&owner)? else {
                    return None;
                };
                let instance = cells::instance_of_value(answer.heap(), id)?;
                cells::instance_definition(answer.heap(), instance)
            };
            let size = self.0.formats.unit_size(definition, *measure, unit)?;
            let (above, below) = scaled_parts(answer, &owner, &size, &x)?;
            Some(q::parts(&q::ratio(x.is_negative(), above, below)))
        })
    }

    /// Format a scalar or range on first use. A violation, a structured
    /// collection or an unavailable display unit has no scalar text.
    #[must_use]
    pub fn format(&self) -> Option<&str> {
        self.0
            .formatted
            .get_or_init(|| self.present(step_text))
            .as_deref()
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
    owner.extend(receiver.iter().cloned().map(Segment::Application));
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
    let mut answer = target.state.borrow_mut();
    let one = q::parts(&q::from_i64(1));
    let (from, source_n, source_d) =
        magnitude(&mut answer, &source.path, source.style.as_deref(), &one)?;
    let (to, target_n, target_d) =
        magnitude(&mut answer, &target.path, target.style.as_deref(), &one)?;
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
        Size::Fixed(value) => q::parts(value),
        Size::Compound(coefficient, factors, powers) => {
            use lemma_core::eval::units::{supplied_product, Product};
            let Product::Done(value) = supplied_product(coefficient, factors, powers) else {
                return None;
            };
            q::parts(&value)
        }
        Size::Instance(measure, unit, ..) => {
            let CoreOutcome::Val(id) = answer.unit_size(owner, *measure, *unit)? else {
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
        Value::Text(s) => Some(s),
        Value::Boolean(b) => Some(b.to_string()),
        Value::Number(x) => Some(render(x.is_negative(), x.numerator(), x.denominator())),
        Value::Ratio(x) => {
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
            let (name, above, below) = magnitude(answer, path, style, &x)?;
            Some(format!(
                "{} {name}",
                render(x.is_negative(), &above, &below)
            ))
        }
        Value::Range(pair) => {
            let (lo, hi) = *pair;
            let (a, b) = match style {
                Some(Format::Range(a, b)) => (a.as_deref(), b.as_deref()),
                _ => (style, style),
            };
            let first = step_text(answer, path, a, temporal, lo)?;
            let last = step_text(answer, path, b, temporal, hi)?;
            Some(format!("{first}...{last}"))
        }
        Value::Instance | Value::Keyed { .. } | Value::List { .. } => None,
    }
}

fn clock(x: Parts, kind: Temporal, style: Option<&Format>) -> Option<String> {
    let q::Exact::Value(micros) = q::multiply(
        &q::ratio(
            x.is_negative(),
            x.numerator().clone(),
            x.denominator().clone(),
        ),
        &q::from_i64(1_000_000),
    ) else {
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
        let t = lemma_core::date_at(local.rem_euclid(86_400_000_000)).ok()?;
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
    let t = lemma_core::date_at(local).ok()?;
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
