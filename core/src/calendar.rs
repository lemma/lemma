//! Dates, times and the calendar (`CORE.md` 3.4 and 8.4), on integers: durations are whole
//! microseconds. The calendar is the proleptic Gregorian one, of the years 0001 to 9999.

/// Microseconds in a minute (`CORE.md` 3.4).
const MINUTE: i64 = 60_000_000;

/// Microseconds in a day (`CORE.md` 3.4).
const DAY: i64 = 86_400_000_000;

/// The days of the years 0001 to 9999 (`CORE.md` 3.4).
const DAYS: i64 = 3_652_059;

/// The months of the years 0001 to 9999 (`CORE.md` 3.4).
const MONTHS: i64 = 119_988;

/// The microseconds of the years 0001 to 9999 (`CORE.md` 3.4).
const MICROS: i64 = 315_537_897_600_000_000;

/// A date (`CORE.md` 3.4): a calendar day, in days from 0001-01-01, or an instant, in
/// microseconds from 0001-01-01T00:00 in its own offset. An offset is in minutes from UTC.
#[derive(Clone, Copy)]
pub enum Date {
    Day { day: i64, offset: i64 },
    Instant { micros: i64, offset: i64 },
}

/// A time of day (`CORE.md` 3.4), in microseconds from midnight, with its offset in minutes.
#[derive(Clone, Copy)]
pub struct Time {
    pub micros: i64,
    pub offset: i64,
}

/// A day of the calendar (`CORE.md` 3.4), as it is written: months and days count from 1.
#[derive(Clone, Copy)]
pub struct Civil {
    pub year: i64,
    pub month: i64,
    pub day: i64,
}

/// How two values of one ordered kind compare (`CORE.md` 8.1).
#[derive(Clone, Copy)]
pub enum Order {
    Less,
    Equal,
    Greater,
}

/// A range of dates (`CORE.md` 7.12): from `low` up to `high`.
#[derive(Clone, Copy)]
pub struct DateRange {
    pub low: Date,
    pub high: Date,
}

/// Whether an offset is less than 24 hours either way (`CORE.md` 3.4).
fn is_offset(offset: i64) -> bool {
    -1440 < offset && offset < 1440
}

/// Whether a number is from 0 up to a limit.
fn is_below(number: i64, limit: i64) -> bool {
    0 <= number && number < limit
}

/// Whether a date is representable (`CORE.md` 3.4).
pub fn is_valid_date(date: Date) -> bool {
    match date {
        Date::Day { day, offset } => is_below(day, DAYS) && is_offset(offset),
        Date::Instant { micros, offset } => is_below(micros, MICROS) && is_offset(offset),
    }
}

/// Whether a time is representable (`CORE.md` 3.4).
pub fn is_valid_time(time: Time) -> bool {
    is_below(time.micros, DAY) && is_offset(time.offset)
}

/// The smaller of two numbers.
fn smaller(a: i64, b: i64) -> i64 {
    if a <= b {
        a
    } else {
        b
    }
}

/// The days of the first `years` years (`CORE.md` 3.4).
fn days_of_years(years: i64) -> i64 {
    365 * years + years / 4 - years / 100 + years / 400
}

/// The days of the first `months` months of a year without a leap day (`CORE.md` 3.4).
fn days_of_months(months: i64) -> i64 {
    match months {
        0 => 0,
        1 => 31,
        2 => 59,
        3 => 90,
        4 => 120,
        5 => 151,
        6 => 181,
        7 => 212,
        8 => 243,
        9 => 273,
        10 => 304,
        _ => 334,
    }
}

/// Whether a year has a leap day (`CORE.md` 3.4).
fn is_leap(year: i64) -> bool {
    year % 4 == 0 && (year % 100 != 0 || year % 400 == 0)
}

/// Whether a leap day is among the first `months` months of a year (`CORE.md` 3.4).
fn is_past_leap_day(year: i64, months: i64) -> bool {
    months >= 2 && is_leap(year)
}

/// The leap days in the first `months` months of a year (`CORE.md` 3.4).
fn leap_days(year: i64, months: i64) -> i64 {
    if is_past_leap_day(year, months) {
        1
    } else {
        0
    }
}

/// The first day of the month that comes `months` months after January 0001 (`CORE.md` 3.4).
fn month_start(months: i64) -> i64 {
    let years = months / 12;
    let rest = months % 12;
    days_of_years(years) + days_of_months(rest) + leap_days(years + 1, rest)
}

/// The length of the month that comes `months` months after January 0001 (`CORE.md` 3.4).
fn month_length(months: i64) -> i64 {
    month_start(months + 1) - month_start(months)
}

/// The whole years before a day, which are `guess` or one more (`CORE.md` 3.4).
fn years_by_guess(day: i64, guess: i64) -> i64 {
    if days_of_years(guess + 1) <= day {
        guess + 1
    } else {
        guess
    }
}

/// The whole years before a day (`CORE.md` 3.4): 400 years have 146097 days.
fn years_before(day: i64) -> i64 {
    years_by_guess(day, 400 * day / 146_097)
}

/// The whole months before a day, which are `guess` or one more (`CORE.md` 3.4).
fn months_by_guess(day: i64, guess: i64) -> i64 {
    if month_start(guess + 1) <= day {
        guess + 1
    } else {
        guess
    }
}

/// The whole months before a day, given the months before its year (`CORE.md` 3.4).
fn months_in_year(day: i64, months: i64) -> i64 {
    months_by_guess(day, months + (day - month_start(months)) / 32)
}

/// The whole months before a day, so the month it is in (`CORE.md` 3.4).
fn month_of(day: i64) -> i64 {
    months_in_year(day, 12 * years_before(day))
}

/// Whether a number is from 1 to a last one.
fn counts_to(number: i64, last: i64) -> bool {
    0 < number && number <= last
}

/// Whether a year and a month are a month of the calendar (`CORE.md` 3.4).
fn is_month(year: i64, month: i64) -> bool {
    counts_to(year, 9999) && counts_to(month, 12)
}

/// The months before a month of the calendar (`CORE.md` 3.4).
fn months_before(year: i64, month: i64) -> i64 {
    12 * (year - 1) + (month - 1)
}

/// Whether the month has the day (`CORE.md` 3.4).
fn has_day(civil: Civil) -> bool {
    counts_to(
        civil.day,
        month_length(months_before(civil.year, civil.month)),
    )
}

/// Whether a day of the calendar exists and is representable (`CORE.md` 3.4).
pub fn is_valid_civil(civil: Civil) -> bool {
    is_month(civil.year, civil.month) && has_day(civil)
}

/// The day number of an existing day of the calendar (`CORE.md` 3.4).
fn number_of(civil: Civil) -> i64 {
    month_start(months_before(civil.year, civil.month)) + (civil.day - 1)
}

/// The day number of a day of the calendar, when that day exists (`CORE.md` 3.4).
pub fn day_of_civil(civil: Civil) -> Option<i64> {
    if is_valid_civil(civil) {
        Some(number_of(civil))
    } else {
        None
    }
}

/// The day of the calendar of a representable day number (`CORE.md` 3.4).
pub fn civil_of_day(day: i64) -> Civil {
    let months = month_of(day);
    Civil {
        year: months / 12 + 1,
        month: months % 12 + 1,
        day: day - month_start(months) + 1,
    }
}

/// The offset of a date (`CORE.md` 3.4).
pub fn offset_of(date: Date) -> i64 {
    match date {
        Date::Day { day: _, offset } => offset,
        Date::Instant { micros: _, offset } => offset,
    }
}

/// The calendar day a date is in, in its offset (`CORE.md` 3.4).
pub fn day_of(date: Date) -> i64 {
    match date {
        Date::Day { day, offset: _ } => day,
        Date::Instant { micros, offset: _ } => micros / DAY,
    }
}

/// A date as microseconds in its offset: a calendar day at its start (`CORE.md` 3.4).
fn local_of(date: Date) -> i64 {
    match date {
        Date::Day { day, offset: _ } => day * DAY,
        Date::Instant { micros, offset: _ } => micros,
    }
}

/// A date as microseconds in UTC, so the instant it is (`CORE.md` 3.4).
fn instant_of(date: Date) -> i64 {
    local_of(date) - offset_of(date) * MINUTE
}

/// The order of two integers.
fn compare(a: i64, b: i64) -> Order {
    if a < b {
        Order::Less
    } else if a == b {
        Order::Equal
    } else {
        Order::Greater
    }
}

/// The order of two dates: as instants (`CORE.md` 3.4).
pub fn compare_dates(a: Date, b: Date) -> Order {
    compare(instant_of(a), instant_of(b))
}

/// Whether two dates are equal: the same instant (`CORE.md` 3.4).
pub fn same_instant(a: Date, b: Date) -> bool {
    instant_of(a) == instant_of(b)
}

/// The order of two times: none when their offsets differ (`CORE.md` 3.4).
pub fn compare_times(a: Time, b: Time) -> Option<Order> {
    if a.offset == b.offset {
        Some(compare(a.micros, b.micros))
    } else {
        None
    }
}

/// Whether two times are equal: the same offset and time of day (`CORE.md` 3.4).
pub fn same_time(a: Time, b: Time) -> bool {
    a.offset == b.offset && a.micros == b.micros
}

/// Whether a number from 0 up to a limit stays there when a change is added.
fn stays_below(number: i64, change: i64, limit: i64) -> bool {
    -number <= change && change < limit - number
}

/// A date moved by microseconds, when that is representable (`CORE.md` 8.4).
pub fn shift_micros(date: Date, micros: i64) -> Option<Date> {
    let start = local_of(date);
    if stays_below(start, micros, MICROS) {
        Some(Date::Instant {
            micros: start + micros,
            offset: offset_of(date),
        })
    } else {
        None
    }
}

/// The day `rest` days into the month `target`, at most its last day (`CORE.md` 8.4).
fn clamped_day(target: i64, rest: i64) -> i64 {
    month_start(target) + smaller(rest, month_length(target) - 1)
}

/// The day of the calendar `months` months after a day (`CORE.md` 8.4).
fn moved_day(day: i64, months: i64) -> i64 {
    let before = month_of(day);
    clamped_day(before + months, day - month_start(before))
}

/// A date moved by months that stay representable (`CORE.md` 8.4).
fn moved(date: Date, months: i64) -> Date {
    match date {
        Date::Day { day, offset } => Date::Day {
            day: moved_day(day, months),
            offset,
        },
        Date::Instant { micros, offset } => Date::Instant {
            micros: moved_day(micros / DAY, months) * DAY + micros % DAY,
            offset,
        },
    }
}

/// A date moved by months, when that is representable (`CORE.md` 8.4).
pub fn shift_months(date: Date, months: i64) -> Option<Date> {
    if stays_below(month_of(day_of(date)), months, MONTHS) {
        Some(moved(date, months))
    } else {
        None
    }
}

/// The microseconds from one date to another (`CORE.md` 8.4).
pub fn span_micros(a: Date, b: Date) -> i64 {
    instant_of(b) - instant_of(a)
}

/// The last representable microsecond in an offset that is at or before a date, for a date
/// that is not before every one of them (`CORE.md` 8.4).
fn local_in(date: Date, offset: i64) -> i64 {
    smaller(instant_of(date) + offset * MINUTE, MICROS - 1)
}

/// The whole months from a date to a microsecond in its offset, which are `guess` or one
/// less (`CORE.md` 8.4).
fn span_by_guess(date: Date, limit: i64, guess: i64) -> i64 {
    if local_of(moved(date, guess)) <= limit {
        guess
    } else {
        guess - 1
    }
}

/// The whole months from a date to a microsecond in its offset (`CORE.md` 8.4).
fn span_until(date: Date, limit: i64) -> i64 {
    span_by_guess(date, limit, month_of(limit / DAY) - month_of(day_of(date)))
}

/// The whole months from one date to another that is not before it (`CORE.md` 8.4).
pub fn span_months(a: Date, b: Date) -> i64 {
    span_until(a, local_in(b, offset_of(a)))
}

/// The time of day of a date, with its offset (`CORE.md` 8.4).
pub fn to_time(date: Date) -> Time {
    Time {
        micros: local_of(date) % DAY,
        offset: offset_of(date),
    }
}

/// The range of calendar days from `low` up to `high`, when representable (`CORE.md` 8.4).
fn days_between(low: i64, high: i64, offset: i64) -> Option<DateRange> {
    if high < DAYS {
        Some(DateRange {
            low: Date::Day { day: low, offset },
            high: Date::Day { day: high, offset },
        })
    } else {
        None
    }
}

/// The range of the months from `low` up to `high`, when representable (`CORE.md` 8.4).
fn months_between(low: i64, high: i64, offset: i64) -> Option<DateRange> {
    days_between(month_start(low), month_start(high), offset)
}

/// The calendar year of a date (`CORE.md` 8.4).
pub fn calendar_year(date: Date) -> Option<DateRange> {
    let before = 12 * (month_of(day_of(date)) / 12);
    months_between(before, before + 12, offset_of(date))
}

/// The calendar month of a date (`CORE.md` 8.4).
pub fn calendar_month(date: Date) -> Option<DateRange> {
    let before = month_of(day_of(date));
    months_between(before, before + 1, offset_of(date))
}

/// The ISO 8601 week of a date: 0001-01-01 was a Monday (`CORE.md` 8.4).
pub fn calendar_week(date: Date) -> Option<DateRange> {
    let day = day_of(date);
    let monday = day - day % 7;
    days_between(monday, monday + 7, offset_of(date))
}
