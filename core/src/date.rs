//! Dates for the core: an ISO 8601 date or datetime with an optional UTC offset.
//!
//! A date written without an offset is local. Before it is compared, evaluation
//! places it in the zone of the request's effective date, else UTC (`CORE.md` 3.4).
//! Dates compare as instants; a calendar day is the instant its day starts.

use std::cmp::Ordering;

/// Whether a value is a calendar day or an instant.
#[derive(Debug, Clone, Copy, PartialEq, Eq, Hash)]
pub enum Granularity {
    Date,
    DateTime,
}

#[derive(Debug, Clone, PartialEq, Eq, Hash)]
pub struct Date {
    pub year: i32,
    pub month: u32,
    pub day: u32,
    pub hour: u32,
    pub minute: u32,
    pub second: u32,
    pub microsecond: u32,
    /// Offset from UTC in minutes; `None` until the date is placed in a zone.
    pub offset_minutes: Option<i32>,
    pub granularity: Granularity,
}

const MICROS_PER_DAY: i128 = 86_400_000_000;

fn is_leap(year: i32) -> bool {
    (year % 4 == 0 && year % 100 != 0) || year % 400 == 0
}

fn days_in_month(year: i32, month: u32) -> u32 {
    match month {
        1 | 3 | 5 | 7 | 8 | 10 | 12 => 31,
        4 | 6 | 9 | 11 => 30,
        2 if is_leap(year) => 29,
        2 => 28,
        _ => 0,
    }
}

/// Days since 1970-01-01 of a proleptic Gregorian date (Howard Hinnant's `days_from_civil`).
fn days_from_civil(year: i32, month: u32, day: u32) -> i128 {
    let year = i128::from(year) - i128::from(month <= 2);
    let era = year.div_euclid(400);
    let year_of_era = year - era * 400;
    let month = i128::from(month);
    let day_of_year =
        (153 * (month + if month > 2 { -3 } else { 9 }) + 2) / 5 + i128::from(day) - 1;
    let day_of_era = year_of_era * 365 + year_of_era / 4 - year_of_era / 100 + day_of_year;
    era * 146_097 + day_of_era - 719_468
}

/// The inverse of [`days_from_civil`].
fn civil_from_days(days: i128) -> (i128, u32, u32) {
    let days = days + 719_468;
    let era = days.div_euclid(146_097);
    let day_of_era = days - era * 146_097;
    let year_of_era =
        (day_of_era - day_of_era / 1460 + day_of_era / 36_524 - day_of_era / 146_096) / 365;
    let day_of_year = day_of_era - (365 * year_of_era + year_of_era / 4 - year_of_era / 100);
    let month_index = (5 * day_of_year + 2) / 153;
    let day = day_of_year - (153 * month_index + 2) / 5 + 1;
    let month = if month_index < 10 {
        month_index + 3
    } else {
        month_index - 9
    };
    let year = year_of_era + era * 400 + i128::from(month <= 2);
    (
        year,
        u32::try_from(month).expect("BUG: a civil month is 1 to 12"),
        u32::try_from(day).expect("BUG: a civil day is 1 to 31"),
    )
}

fn number(text: &str, digits: usize, what: &str) -> Result<u32, String> {
    if text.len() != digits || !text.bytes().all(|byte| byte.is_ascii_digit()) {
        return Err(format!("{what} must be {digits} digits, got '{text}'"));
    }
    text.parse()
        .map_err(|_| format!("{what} '{text}' is not a number"))
}

impl Date {
    /// Parses `YYYY-MM-DD`, optionally followed by `THH:MM`, `:SS`, `.ffffff` and
    /// `Z` or `±HH:MM`.
    pub fn parse(text: &str) -> Result<Date, String> {
        let (date, time) = match text.split_once('T') {
            Some((date, time)) => (date, Some(time)),
            None => (text, None),
        };
        let mut parts = date.splitn(3, '-');
        let (Some(year), Some(month), Some(day)) = (parts.next(), parts.next(), parts.next())
        else {
            return Err(format!("'{text}' is not YYYY-MM-DD"));
        };
        let year = i32::try_from(number(year, 4, "year")?).expect("BUG: four digits fit i32");
        let month = number(month, 2, "month")?;
        let day = number(day, 2, "day")?;
        let mut parsed = Date {
            year,
            month,
            day,
            hour: 0,
            minute: 0,
            second: 0,
            microsecond: 0,
            offset_minutes: None,
            granularity: if time.is_some() {
                Granularity::DateTime
            } else {
                Granularity::Date
            },
        };
        if let Some(time) = time {
            let (clock, offset) = if let Some(clock) = time.strip_suffix('Z') {
                (clock, Some(0))
            } else if let Some(position) = time.rfind(['+', '-']) {
                let (clock, offset) = time.split_at(position);
                let sign = if offset.starts_with('-') { -1 } else { 1 };
                let Some((hours, minutes)) = offset[1..].split_once(':') else {
                    return Err(format!("offset '{offset}' is not ±HH:MM"));
                };
                let (hours, minutes) = (
                    number(hours, 2, "offset hour")?,
                    number(minutes, 2, "offset minute")?,
                );
                if hours > 23 || minutes > 59 {
                    return Err(format!("offset '{offset}' is beyond ±23:59"));
                }
                let minutes = hours * 60 + minutes;
                (
                    clock,
                    Some(sign * i32::try_from(minutes).expect("BUG: an offset fits i32")),
                )
            } else {
                (time, None)
            };
            parsed.offset_minutes = offset;
            let (clock, fraction) = match clock.split_once('.') {
                Some((clock, fraction)) => (clock, Some(fraction)),
                None => (clock, None),
            };
            let mut fields = clock.split(':');
            let (Some(hour), Some(minute)) = (fields.next(), fields.next()) else {
                return Err(format!("'{clock}' is not HH:MM"));
            };
            parsed.hour = number(hour, 2, "hour")?;
            parsed.minute = number(minute, 2, "minute")?;
            if let Some(second) = fields.next() {
                parsed.second = number(second, 2, "second")?;
            }
            if fields.next().is_some() {
                return Err(format!("'{clock}' is not HH:MM:SS"));
            }
            if let Some(fraction) = fraction {
                if fraction.is_empty()
                    || fraction.len() > 6
                    || !fraction.bytes().all(|b| b.is_ascii_digit())
                {
                    return Err(format!("fraction '{fraction}' is not 1 to 6 digits"));
                }
                let padded = format!("{fraction:0<6}");
                parsed.microsecond = padded.parse().expect("BUG: six ASCII digits parse");
            }
        }
        parsed.validate()?;
        Ok(parsed)
    }

    /// The date placed in `offset_minutes`, unless it has an offset of its own.
    pub fn in_zone(&self, offset_minutes: i32) -> Date {
        Date {
            offset_minutes: Some(self.offset_minutes.unwrap_or(offset_minutes)),
            ..self.clone()
        }
    }

    /// `to_time`: the date's clock time with its offset; `00:00` for a calendar day
    /// (`CORE.md` 8).
    pub fn to_time(&self) -> Time {
        match self.granularity {
            Granularity::Date => Time {
                hour: 0,
                minute: 0,
                second: 0,
                microsecond: 0,
                offset_minutes: self.offset_minutes,
            },
            Granularity::DateTime => Time {
                hour: self.hour,
                minute: self.minute,
                second: self.second,
                microsecond: self.microsecond,
                offset_minutes: self.offset_minutes,
            },
        }
    }

    fn validate(&self) -> Result<(), String> {
        if !(1..=12).contains(&self.month)
            || self.day == 0
            || self.day > days_in_month(self.year, self.month)
        {
            return Err(format!(
                "Invalid date: {}-{}-{}.",
                self.year, self.month, self.day
            ));
        }
        if self.hour > 23 || self.minute > 59 || self.second > 59 || self.microsecond > 999_999 {
            return Err(format!(
                "Invalid time: {}:{}:{}.{}.",
                self.hour, self.minute, self.second, self.microsecond
            ));
        }
        Ok(())
    }

    fn offset(&self) -> i128 {
        let minutes = self
            .offset_minutes
            .expect("BUG: evaluation places a date in a zone before it is compared");
        i128::from(minutes) * 60_000_000
    }

    /// Microseconds since 1970-01-01T00:00:00Z, or why the date is not valid.
    pub fn utc_microseconds(&self) -> Result<i128, String> {
        self.validate()?;
        let local = days_from_civil(self.year, self.month, self.day) * MICROS_PER_DAY
            + ((i128::from(self.hour) * 60 + i128::from(self.minute)) * 60
                + i128::from(self.second))
                * 1_000_000
            + i128::from(self.microsecond);
        Ok(local - self.offset())
    }

    /// The instant one microsecond later, in the same offset.
    pub fn plus_microsecond(&self) -> Result<Date, String> {
        let local = self.utc_microseconds()? + 1 + self.offset();
        let days = local.div_euclid(MICROS_PER_DAY);
        let within = local.rem_euclid(MICROS_PER_DAY);
        let (year, month, day) = civil_from_days(days);
        let narrow = |value: i128| u32::try_from(value).expect("BUG: a time field fits u32");
        Ok(Date {
            year: i32::try_from(year).map_err(|_| "The date is out of range.".to_string())?,
            month,
            day,
            hour: narrow(within / 3_600_000_000),
            minute: narrow(within / 60_000_000 % 60),
            second: narrow(within / 1_000_000 % 60),
            microsecond: narrow(within % 1_000_000),
            offset_minutes: self.offset_minutes,
            granularity: Granularity::DateTime,
        })
    }

    /// Dates compare as instants; a calendar day is the instant its day starts in its
    /// zone (`CORE.md` 3.4). This is a total preorder, which `sort`, `min` and `max`
    /// rely on. Unzoned dates are all placed in the request's zone, so two of them on
    /// the same calendar day compare equal.
    pub fn compare(&self, other: &Date) -> Result<Ordering, String> {
        Ok(self.utc_microseconds()?.cmp(&other.utc_microseconds()?))
    }
}

/// A time of day, optionally with an offset from UTC. Like a date, a time without
/// an offset is local and is placed in a zone before it is compared (`CORE.md` 3.4).
#[derive(Debug, Clone, PartialEq, Eq, Hash)]
pub struct Time {
    pub hour: u32,
    pub minute: u32,
    pub second: u32,
    pub microsecond: u32,
    pub offset_minutes: Option<i32>,
}

impl Time {
    pub fn in_zone(&self, offset_minutes: i32) -> Time {
        Time {
            offset_minutes: Some(self.offset_minutes.unwrap_or(offset_minutes)),
            ..self.clone()
        }
    }

    fn local_microseconds(&self) -> Result<i128, String> {
        if self.hour > 23 || self.minute > 59 || self.second > 59 || self.microsecond > 999_999 {
            return Err(format!(
                "Invalid time: {}:{}:{}.{}.",
                self.hour, self.minute, self.second, self.microsecond
            ));
        }
        Ok(
            ((i128::from(self.hour) * 60 + i128::from(self.minute)) * 60 + i128::from(self.second))
                * 1_000_000
                + i128::from(self.microsecond),
        )
    }

    fn offset(&self) -> i128 {
        i128::from(
            self.offset_minutes
                .expect("BUG: evaluation places a time in a zone before it is used"),
        ) * 60_000_000
    }

    /// Times compare as instants on one day, in UTC, as the engine does.
    pub fn compare(&self, other: &Time) -> Result<Ordering, String> {
        Ok((self.local_microseconds()? - self.offset())
            .cmp(&(other.local_microseconds()? - other.offset())))
    }

    /// The time of day `microseconds` later, wrapping around midnight.
    pub fn plus_microseconds(&self, microseconds: i128) -> Result<Time, String> {
        let within = (self.local_microseconds()? + microseconds).rem_euclid(MICROS_PER_DAY);
        let narrow = |value: i128| u32::try_from(value).expect("BUG: a time field fits u32");
        Ok(Time {
            hour: narrow(within / 3_600_000_000),
            minute: narrow(within / 60_000_000 % 60),
            second: narrow(within / 1_000_000 % 60),
            microsecond: narrow(within % 1_000_000),
            offset_minutes: self.offset_minutes,
        })
    }
}

impl Date {
    /// The instant `microseconds` later, in the same offset.
    pub fn plus_microseconds(&self, microseconds: i128) -> Result<Date, String> {
        let local = self.utc_microseconds()? + microseconds + self.offset();
        let days = local.div_euclid(MICROS_PER_DAY);
        let within = local.rem_euclid(MICROS_PER_DAY);
        let (year, month, day) = civil_from_days(days);
        let narrow = |value: i128| u32::try_from(value).expect("BUG: a time field fits u32");
        Ok(Date {
            year: i32::try_from(year)
                .map_err(|_| "The date calculation overflowed.".to_string())?,
            month,
            day,
            hour: narrow(within / 3_600_000_000),
            minute: narrow(within / 60_000_000 % 60),
            second: narrow(within / 1_000_000 % 60),
            microsecond: narrow(within % 1_000_000),
            offset_minutes: self.offset_minutes,
            granularity: Granularity::DateTime,
        })
    }

    /// The date `months` calendar months later, its day clamped to the last day of
    /// the target month (`engine/src/computation/datetime.rs`: `apply_calendar_to_datetime`).
    pub fn plus_months(&self, months: i64) -> Result<Date, String> {
        self.validate()?;
        let total = i64::from(self.year) * 12 + i64::from(self.month) - 1 + months;
        let year = i32::try_from(total.div_euclid(12))
            .map_err(|_| "The calendar offset is too large.".to_string())?;
        let month = u32::try_from(total.rem_euclid(12) + 1).expect("BUG: a month is 1 to 12");
        Ok(Date {
            year,
            month,
            day: self.day.min(days_in_month(year, month)),
            ..self.clone()
        })
    }

    /// Microseconds from `self` to `later`, as instants.
    pub fn microseconds_until(&self, later: &Date) -> Result<i128, String> {
        Ok(later.utc_microseconds()? - self.utc_microseconds()?)
    }

    /// Whole calendar months from `self` to `later`, counted as the engine does
    /// (`signed_full_months_between`): a month is complete when its day and time of
    /// day have been reached.
    pub fn full_months_until(&self, later: &Date) -> Result<i64, String> {
        let (earlier, later, sign) = match self.compare(later)? {
            Ordering::Equal => return Ok(0),
            Ordering::Less => (self, later, 1),
            Ordering::Greater => (later, self, -1),
        };
        let mut months = (i64::from(later.year) - i64::from(earlier.year)) * 12
            + i64::from(later.month)
            - i64::from(earlier.month);
        let later_before = later.day < earlier.day
            || (later.day == earlier.day
                && (later.hour, later.minute, later.second, later.microsecond)
                    < (
                        earlier.hour,
                        earlier.minute,
                        earlier.second,
                        earlier.microsecond,
                    ));
        if later_before {
            months -= 1;
        }
        Ok(sign * months)
    }
}

#[cfg(test)]
mod tests {
    use super::Date;
    use std::cmp::Ordering;

    #[test]
    fn civil_days_round_trip_across_leap_years_and_the_epoch() {
        for days in -800_000..800_000i128 {
            let (year, month, day) = super::civil_from_days(days);
            let year = i32::try_from(year).expect("in range");
            assert_eq!(super::days_from_civil(year, month, day), days);
        }
    }

    #[test]
    fn offsets_compare_in_utc() {
        let amsterdam = Date::parse("2025-03-01T10:00+01:00").expect("valid");
        let utc = Date::parse("2025-03-01T09:00Z").expect("valid");
        let local = Date::parse("2025-03-01T10:00").expect("valid");
        assert_eq!(amsterdam.compare(&utc), Ok(Ordering::Equal));
        assert_eq!(local.in_zone(60).compare(&utc), Ok(Ordering::Equal));
        assert_eq!(local.in_zone(0).compare(&utc), Ok(Ordering::Greater));
        assert_eq!(
            amsterdam.in_zone(0),
            amsterdam,
            "a date keeps an offset of its own"
        );
    }

    #[test]
    fn calendar_days_are_the_instant_their_day_starts_in_their_zone() {
        let day = Date::parse("2025-03-01").expect("valid");
        assert_eq!(
            day.in_zone(60).compare(&day.in_zone(60)),
            Ok(Ordering::Equal)
        );
        assert_eq!(
            day.in_zone(300).compare(&day.in_zone(-300)),
            Ok(Ordering::Less),
            "the day starts earlier further east"
        );
        let just_after_midnight = Date::parse("2025-03-01T00:30+01:00").expect("valid");
        assert_eq!(
            just_after_midnight.compare(&day.in_zone(60)),
            Ok(Ordering::Greater)
        );
        assert_eq!(
            just_after_midnight.compare(&day.in_zone(0)),
            Ok(Ordering::Less)
        );
    }

    #[test]
    #[should_panic(expected = "BUG: evaluation places a date in a zone before it is compared")]
    fn an_instant_without_a_zone_is_never_compared() {
        let local = Date::parse("2025-03-01T10:00").expect("valid");
        let utc = Date::parse("2025-03-01T09:00Z").expect("valid");
        assert_eq!(local.compare(&utc), Ok(Ordering::Equal));
    }

    #[test]
    fn invalid_dates_are_rejected() {
        assert!(Date::parse("2025-02-29").is_err());
        assert!(Date::parse("2024-02-29").is_ok());
        assert!(Date::parse("2025-13-01").is_err());
        assert!(Date::parse("2025-01-01T24:00").is_err());
        assert!(Date::parse("2025-1-01").is_err());
    }

    #[test]
    fn one_microsecond_later_rolls_over_a_year_end() {
        let last = Date::parse("2024-12-31T23:59:59.999999+02:00").expect("valid");
        assert_eq!(last.granularity, super::Granularity::DateTime);
        let next = last.plus_microsecond().expect("in range");
        assert_eq!(
            next,
            Date::parse("2025-01-01T00:00:00+02:00").expect("valid")
        );
    }
}

#[cfg(test)]
mod arithmetic_tests {
    use super::{Date, Time};

    #[test]
    fn adding_months_clamps_to_the_last_day_of_the_month() {
        let end_of_january = Date::parse("2025-01-31").expect("valid").in_zone(0);
        assert_eq!(
            end_of_january.plus_months(1).expect("in range"),
            Date::parse("2025-02-28").expect("valid").in_zone(0)
        );
        let leap = Date::parse("2024-01-31").expect("valid").in_zone(0);
        assert_eq!(leap.plus_months(1).expect("in range").day, 29);
        let march = Date::parse("2025-03-31").expect("valid").in_zone(0);
        assert_eq!(march.plus_months(-1).expect("in range").day, 28);
    }

    #[test]
    fn full_months_count_only_completed_months() {
        let start = Date::parse("2024-01-31").expect("valid").in_zone(0);
        let end = Date::parse("2024-03-30").expect("valid").in_zone(0);
        assert_eq!(start.full_months_until(&end), Ok(1));
        let birth = Date::parse("1990-05-20").expect("valid").in_zone(0);
        let today = Date::parse("2024-06-15").expect("valid").in_zone(0);
        assert_eq!(birth.full_months_until(&today), Ok(34 * 12));
    }

    #[test]
    fn a_time_wraps_around_midnight() {
        let late = Time {
            hour: 23,
            minute: 30,
            second: 0,
            microsecond: 0,
            offset_minutes: Some(0),
        };
        let wrapped = late.plus_microseconds(3_600_000_000).expect("valid");
        assert_eq!((wrapped.hour, wrapped.minute), (0, 30));
    }
}
