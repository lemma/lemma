//! The primitives on texts, dates and times (`CORE.md` 8.4).

use crate::answers::{End, Item, Message, Outcome, Range, Value};
use crate::calendar::{self, Date, DateRange, Time};
use crate::naturals::{self, Natural, Order};
use crate::primitives::{holds, veto};
use crate::programs::{Operator, WrittenDate, WrittenTime};
use crate::rationals::{self, Rational};

fn item(item: Item) -> Outcome {
    Outcome::Value(Value::Item(item))
}

fn boolean(b: bool) -> Outcome {
    item(Item::Boolean(b))
}

/// The date, in an offset when it is written without one (3.4).
pub fn placed_date(written: WrittenDate, offset: i64) -> Date {
    if written.placed {
        written.date
    } else {
        in_offset(written.date, offset)
    }
}

fn in_offset(date: Date, offset: i64) -> Date {
    match date {
        Date::Day { day, offset: _ } => Date::Day { day, offset },
        Date::Instant { micros, offset: _ } => Date::Instant { micros, offset },
    }
}

/// The time, in an offset when it is written without one (3.4).
pub fn placed_time(written: WrittenTime, offset: i64) -> Time {
    if written.placed {
        written.time
    } else {
        Time {
            micros: written.time.micros,
            offset,
        }
    }
}

// Texts

/// 3.1: a Unicode code point that a text can have.
fn is_code_point(point: u32) -> bool {
    point < 0xD800 || (point > 0xDFFF && point < 0x11_0000)
}

fn is_code_point_at(text: &[u32], i: usize) -> bool {
    is_code_point(text[i])
}

/// 3.1: the elements of a text are code points.
pub fn is_text(text: &[u32]) -> bool {
    let mut all = true;
    let mut i = 0;
    while i < text.len() && all {
        all = is_code_point_at(text, i);
        i += 1;
    }
    all
}

/// `text_length`.
pub fn text_length(text: &[u32]) -> Outcome {
    item(Item::Number(rationals::whole(
        false,
        naturals::from_u64(text.len() as u64),
    )))
}

fn same_point(a: &[u32], b: &[u32], i: usize) -> bool {
    a[i] == b[i]
}

fn same_points(a: &[u32], b: &[u32]) -> bool {
    let mut all = true;
    let mut i = 0;
    while i < a.len() && all {
        all = same_point(a, b, i);
        i += 1;
    }
    all
}

fn same_text(a: &[u32], b: &[u32]) -> bool {
    a.len() == b.len() && same_points(a, b)
}

/// The operators on two texts.
pub fn text_first(operator: Operator, a: &[u32], b: &Item) -> Outcome {
    match (operator, b) {
        (Operator::Is, Item::Text(b)) => boolean(same_text(a, b)),
        _ => panic!("BUG: no row takes a text and another value"),
    }
}

// Orders

fn order(order: calendar::Order) -> Order {
    match order {
        calendar::Order::Less => Order::Less,
        calendar::Order::Equal => Order::Equal,
        calendar::Order::Greater => Order::Greater,
    }
}

pub fn compare_dates(a: Date, b: Date) -> Order {
    order(calendar::compare_dates(a, b))
}

pub fn compare_times(a: Time, b: Time) -> Option<Order> {
    if let Some(o) = calendar::compare_times(a, b) {
        return Some(order(o));
    }
    None
}

// Dates

fn date(result: Option<Date>) -> Outcome {
    match result {
        None => veto(Message::DateOutOfRange),
        Some(d) => item(Item::Date(d)),
    }
}

fn date_range(result: Option<DateRange>) -> Outcome {
    match result {
        None => veto(Message::DateOutOfRange),
        Some(r) => item(Item::Range(Range {
            lower: End::Date(r.low),
            upper: End::Date(r.high),
        })),
    }
}

/// The operators on one date.
pub fn one_date(operator: Operator, d: Date) -> Outcome {
    match operator {
        Operator::ToTime => item(Item::Time(calendar::to_time(d))),
        Operator::CalendarYear => date_range(calendar::calendar_year(d)),
        Operator::CalendarMonth => date_range(calendar::calendar_month(d)),
        Operator::CalendarWeek => date_range(calendar::calendar_week(d)),
        _ => panic!("BUG: no row takes one date"),
    }
}

/// What a number is in a small part of one: the whole number of parts, when it is one, and when it
/// is not too large for a date.
pub enum Parts {
    NotWhole,
    TooLarge,
    Whole(i64),
}

/// The greatest number of parts by which a date may be moved: more than there are microseconds.
const PARTS: u64 = 1_152_921_504_606_846_976;

fn with_sign(negative: bool, magnitude: i64) -> i64 {
    if negative {
        -magnitude
    } else {
        magnitude
    }
}

fn whole_parts(negative: bool, magnitude: &Natural) -> Parts {
    if naturals::at_most(magnitude, &naturals::from_u64(PARTS)) {
        Parts::Whole(with_sign(negative, naturals::low_u64(magnitude) as i64))
    } else {
        Parts::TooLarge
    }
}

/// The number of parts of a number, when it is whole.
fn parts(q: &Rational, count: u64) -> Parts {
    let division = naturals::divide(&naturals::from_u64(count), &q.denominator);
    if naturals::is_zero(&division.remainder) {
        whole_parts(
            q.negative,
            &naturals::multiply(&q.numerator, &division.quotient),
        )
    } else {
        Parts::NotWhole
    }
}

/// `shift_duration`.
fn shift_duration(d: Date, seconds: &Rational) -> Outcome {
    match parts(seconds, 1_000_000) {
        Parts::NotWhole => veto(Message::NotMicroseconds),
        Parts::TooLarge => veto(Message::DateOutOfRange),
        Parts::Whole(micros) => date(calendar::shift_micros(d, micros)),
    }
}

/// `shift_calendar`.
fn shift_calendar(d: Date, months: &Rational) -> Outcome {
    match parts(months, 1) {
        Parts::NotWhole => veto(Message::NotMonths),
        Parts::TooLarge => veto(Message::DateOutOfRange),
        Parts::Whole(months) => date(calendar::shift_months(d, months)),
    }
}

/// The operators on a date and a number.
fn date_number(operator: Operator, d: Date, q: &Rational) -> Outcome {
    match operator {
        Operator::ShiftDuration => shift_duration(d, q),
        Operator::ShiftCalendar => shift_calendar(d, q),
        _ => panic!("BUG: no row takes a date and a number"),
    }
}

/// The operators on a date and another value.
pub fn date_first(operator: Operator, a: Date, b: &Item) -> Outcome {
    match b {
        Item::Date(b) => boolean(holds(operator, compare_dates(a, *b))),
        Item::Number(q) => date_number(operator, a, q),
        _ => panic!("BUG: no row takes a date and another value"),
    }
}

fn times_hold(operator: Operator, order: Option<Order>) -> Outcome {
    match order {
        None => veto(Message::NoOrdering),
        Some(o) => boolean(holds(operator, o)),
    }
}

fn two_times(operator: Operator, a: Time, b: Time) -> Outcome {
    match operator {
        Operator::Is => boolean(calendar::same_time(a, b)),
        _ => times_hold(operator, compare_times(a, b)),
    }
}

/// The operators on two times.
pub fn time_first(operator: Operator, a: Time, b: &Item) -> Outcome {
    match b {
        Item::Time(b) => two_times(operator, a, *b),
        _ => panic!("BUG: no row takes a time and another value"),
    }
}

// Spans

fn seconds(micros: i64) -> Rational {
    rationals::ratio(
        micros < 0,
        naturals::from_u64(rationals::magnitude(micros)),
        naturals::from_u64(1_000_000),
    )
}

fn span(operator: Operator, a: Date, b: Date) -> Outcome {
    match operator {
        Operator::SpanDuration => item(Item::Number(seconds(calendar::span_micros(a, b)))),
        Operator::SpanCalendar => item(Item::Number(rationals::from_i64(calendar::span_months(
            a, b,
        )))),
        _ => panic!("BUG: no row takes a range of dates"),
    }
}

/// The spans of a range of dates.
pub fn one_range(operator: Operator, range: &Range) -> Outcome {
    match (&range.lower, &range.upper) {
        (End::Date(a), End::Date(b)) => span(operator, *a, *b),
        _ => panic!("BUG: no row takes a range of other ends"),
    }
}
