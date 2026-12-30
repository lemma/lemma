#![cfg(feature = "compiler")]

//! Range span projection: `(lo...hi) as <unit> as number` = **width** of the interval.
//! All ranges require an explicit unit before `as number`; bare `as number` on
//! date/measure ranges is rejected.
//!
//! | Range type | Valid `as` targets | Must reject |
//! |------------|--------------------|-------------|
//! | **DateRange** | `as <duration_unit> as number`, `as year/month as number` | bare `as number`, mass units |
//! | **NumberRange** | `as number` (no unit needed) | mass, duration units |
//! | **MeasureRange** (any family) | `as <same-family unit> as number` | cross-family units, bare `as number` |
//! | **RatioRange** | `as <ratio_unit>` | duration, mass |
//!
//! Calendar measure-range span `as` is not supported.

#[path = "support/document.rs"]
pub mod document;

const USES_UNITS: &str = "uses lemma units";

fn assert_fraction(parts: &lemma_engine::Rational, numerator: u32, denominator: u32) {
    assert!(!parts.is_negative());
    assert_eq!(parts.numerator().limbs, [numerator]);
    assert_eq!(parts.denominator().limbs, [denominator]);
}

/// The width is the exact fraction `numerator / denominator`. Its text is checked separately.
fn assert_span(code: impl AsRef<str>, numerator: u32, denominator: u32, text: &str) {
    let answer = document::evaluate(code.as_ref(), "test");
    let Some(lemma_engine::Value::Number(span)) = answer["span"].value() else {
        panic!("expected a numeric width, got {:?}", answer["span"])
    };
    assert_fraction(&span, numerator, denominator);
    assert_eq!(answer["span"].format(), Some(text));
}

fn assert_ratio_span(code: &str, numerator: u32, denominator: u32, text: &str) {
    let answer = document::evaluate(code, "test");
    let Some(lemma_engine::Value::Ratio(span)) = answer["span"].value() else {
        panic!("expected a ratio width, got {:?}", answer["span"])
    };
    assert_fraction(&span, numerator, denominator);
    assert_eq!(answer["span"].format(), Some(text));
}

const MONEY: &str = r#"data money: measure
  -> unit eur: 1.00
  -> unit usd: 0.91"#;

const WEIGHT: &str = r#"data weight: measure
  -> unit stone: 1
  -> unit lb: 14"#;

// =============================================================================
// DateRange
// =============================================================================

mod date_range {
    use super::*;

    #[test]
    fn span_as_days() {
        let code = format!(
            r#"spec test
{USES_UNITS}
rule span: 2024-01-01...2024-01-11 as day as number"#
        );
        assert_span(&code, 10, 1, "10");
    }

    #[test]
    fn span_as_seconds() {
        let code = format!(
            r#"spec test
{USES_UNITS}
rule span: 2024-01-01...2024-01-02 as second as number"#
        );
        assert_span(&code, 86400, 1, "86400");
    }

    #[test]
    fn span_as_years_calendar_unit() {
        let code = r#"spec test
uses lemma units
rule span: 2024-01-15...2025-01-15 as year as number"#;
        assert_span(code, 1, 1, "1");
    }

    #[test]
    fn span_as_months_calendar_unit() {
        let code = r#"spec test
uses lemma units
rule span: 2024-01-16...2024-02-16 as month as number"#;
        assert_span(code, 1, 1, "1");
    }

    #[test]
    fn rejects_bare_as_number_on_date_range() {
        // Date range `as number` without a unit is not allowed.
        let code = format!(
            r#"spec test
{USES_UNITS}
rule bad: 2024-01-01...2024-01-11 as number"#
        );
        assert_eq!(document::load_err(&code), "source-1.lemma:37..70: Cannot use 'as number' on a measure range, date range or time range without an explicit unit");
    }

    #[test]
    fn rejects_span_as_mass_unit() {
        let code = format!(
            r#"spec test
{USES_UNITS}
{WEIGHT}
rule bad: 2024-01-01...2024-01-11 as stone as number"#
        );
        assert_eq!(document::load_err(&code), "source-1.lemma:94..126: Cannot convert '2024-01-01...2024-01-11 as stone': units belong to different measure families with incompatible unit dimensions");
    }

    #[test]
    fn rejects_span_as_ratio_unit() {
        let code = r#"spec test
rule bad: 2024-01-01...2024-01-11 as percent as number"#;
        assert_eq!(
            document::load_err(code),
            "source-1.lemma:20..54: This range cannot be converted to a ratio."
        );
    }
}

// =============================================================================
// NumberRange
// =============================================================================

mod number_range {
    use super::*;

    // Number ranges have no unit, so `as number` is unambiguous and valid.

    #[test]
    fn span_as_number() {
        let code = r#"spec test
rule span: (0...100) as number
rule scalar: 100 as number"#;
        assert_span(code, 100, 1, "100");
        let answer = document::evaluate(code, "test");
        assert_eq!(answer["span"], 100);
        assert_eq!(answer["scalar"], 100);
        assert_eq!(
            answer["span"].format(),
            answer["scalar"].format(),
            "span and scalar cast should match"
        );
    }

    #[test]
    fn span_48_as_number() {
        let code = r#"spec test
rule span: (0...48) as number"#;
        assert_span(code, 48, 1, "48");
    }

    #[test]
    fn reversed_endpoints_span_as_number() {
        let code = r#"spec test
rule span: (100...0) as number"#;
        assert_span(code, 100, 1, "100");
    }

    #[test]
    fn rejects_span_as_mass_unit() {
        // Number range `as <measure unit>` is rejected — no unit basis for span.
        let code = format!(
            r#"spec test
{USES_UNITS}
{WEIGHT}
rule bad: (0...100) as stone"#
        );
        assert_eq!(
            document::load_err(&code),
            "source-1.lemma:94..112: This range cannot be converted to a measure unit."
        );
    }

    #[test]
    fn rejects_span_as_ratio_unit() {
        let code = r#"spec test
rule bad: (0...100) as percent"#;
        assert_eq!(
            document::load_err(code),
            "source-1.lemma:20..40: This range cannot be converted to a ratio."
        );
    }
}

// =============================================================================
// MeasureRange (trait duration / units.duration)
// =============================================================================

mod duration_measure_range {
    use super::*;

    #[test]
    fn span_as_days() {
        let code = format!(
            r#"spec test
{USES_UNITS}
rule span: (7 day...14 day) as day as number"#
        );
        assert_span(&code, 7, 1, "7");
    }

    #[test]
    fn span_as_hours() {
        let code = format!(
            r#"spec test
{USES_UNITS}
rule span: (2 hour...5 hour) as hour as number"#
        );
        assert_span(&code, 3, 1, "3");
    }

    #[test]
    fn span_as_seconds() {
        let code = format!(
            r#"spec test
{USES_UNITS}
rule span: (7 day...14 day) as second as number"#
        );
        assert_span(&code, 604800, 1, "604800");
    }

    #[test]
    fn span_as_weeks_mixed_day_endpoint() {
        let code = format!(
            r#"spec test
{USES_UNITS}
rule span: (7 day...2 week) as day as number"#
        );
        assert_span(&code, 7, 1, "7");
    }

    #[test]
    fn rejects_bare_as_number_on_measure_range() {
        // Duration measure range `as number` without explicit unit is rejected.
        let code = format!(
            r#"spec test
{USES_UNITS}
rule bad: (7 day...14 day) as number"#
        );
        assert_eq!(document::load_err(&code), "source-1.lemma:37..63: Cannot use 'as number' on a measure range, date range or time range without an explicit unit");
    }

    #[test]
    fn rejects_span_as_mass_unit() {
        let code = format!(
            r#"spec test
{USES_UNITS}
{WEIGHT}
rule bad: (7 day...14 day) as stone as number"#
        );
        assert_eq!(document::load_err(&code), "source-1.lemma:94..119: Cannot convert '7 day...14 day as stone': units belong to different measure families with incompatible unit dimensions");
    }

    #[test]
    fn rejects_span_as_ratio_unit() {
        let code = format!(
            r#"spec test
{USES_UNITS}
rule bad: (7 day...14 day) as percent as number"#
        );
        assert_eq!(
            document::load_err(&code),
            "source-1.lemma:37..64: This range cannot be converted to a ratio."
        );
    }
}

// =============================================================================
// MeasureRange (mass / money — not a duration)
// =============================================================================

mod mass_measure_range {
    use super::*;

    #[test]
    fn rejects_span_as_duration_with_mass_endpoints() {
        // Mass measure range cannot produce a duration span.
        let code = format!(
            r#"spec test
{USES_UNITS}
{WEIGHT}
rule bad: (3 stone...5 stone) as day as number"#
        );
        assert_eq!(document::load_err(&code), "source-1.lemma:94..120: Cannot convert '3 stone...5 stone as day': units belong to different measure families with incompatible unit dimensions");
    }

    #[test]
    fn span_as_same_mass_unit() {
        let code = format!(
            r#"spec test
{WEIGHT}
rule span: (3 stone...5 stone) as stone as number"#
        );
        assert_span(&code, 2, 1, "2");
    }

    #[test]
    fn span_as_lb_cross_unit_within_family() {
        let code = format!(
            r#"spec test
{WEIGHT}
rule span: (1 stone...3 stone) as lb as number"#
        );
        // This declaration gives lb a size of fourteen stone.
        let a = document::evaluate(&code, "test");
        let Some(lemma_engine::Value::Number(span)) = a["span"].value() else {
            panic!("expected numeric width")
        };
        assert!(!span.is_negative());
        assert_eq!(span.numerator().limbs, [1]);
        assert_eq!(span.denominator().limbs, [7]);
        let imperial = code
            .replace("stone: 1", "stone: 14")
            .replace("lb: 14", "lb: 1");
        assert_span(&imperial, 28, 1, "28");
    }

    #[test]
    fn rejects_span_as_duration_nonsensical_unit_pairing() {
        let code = format!(
            r#"spec test
{USES_UNITS}
data cargo: measure -> unit crate: 1
rule bad: (3 crate...5 crate) as day as number"#
        );
        assert_eq!(document::load_err(&code), "source-1.lemma:74..100: Cannot convert '3 crate...5 crate as day': units belong to different measure families with incompatible unit dimensions");
    }
}

mod money_measure_range {
    use super::*;

    #[test]
    fn rejects_span_as_duration_with_money_endpoints() {
        let code = format!(
            r#"spec test
{USES_UNITS}
{MONEY}
rule bad: (10 eur...50 eur) as day as number"#
        );
        assert_eq!(document::load_err(&code), "source-1.lemma:97..121: Cannot convert '10 eur...50 eur as day': units belong to different measure families with incompatible unit dimensions");
    }

    #[test]
    fn span_as_same_money_unit() {
        let code = format!(
            r#"spec test
{MONEY}
rule span: (10 eur...50 eur) as eur as number"#
        );
        assert_span(&code, 40, 1, "40");
    }

    #[test]
    fn span_as_usd_cross_unit_within_family() {
        let code = format!(
            r#"spec test
{MONEY}
rule span: (10 eur...50 eur) as usd as number"#
        );
        // 40 eur at 0.91 eur per usd is exactly 4000/91 usd.
        assert_span(&code, 4000, 91, "43.956043956043956043956043956");
    }
}

// =============================================================================
// RatioRange
// =============================================================================

mod ratio_range {
    use super::*;

    #[test]
    fn span_as_percent() {
        // Ratio range span in same ratio unit.
        let code = r#"spec test
rule span: (10%...50%) as percent"#;
        assert_ratio_span(code, 2, 5, "40%");
    }

    #[test]
    fn span_as_permille() {
        let code = r#"spec test
rule span: (100 permille...500 permille) as permille"#;
        assert_ratio_span(code, 2, 5, "400%%");
    }

    #[test]
    fn rejects_span_as_duration_unit() {
        let code = format!(
            r#"spec test
{USES_UNITS}
rule bad: (10%...50%) as day as number"#
        );
        assert_eq!(
            document::load_err(&code),
            "source-1.lemma:37..55: This range cannot be converted to a measure unit."
        );
    }

    #[test]
    fn rejects_span_as_mass_unit() {
        let code = format!(
            r#"spec test
{USES_UNITS}
{WEIGHT}
rule bad: (10%...50%) as stone as number"#
        );
        assert_eq!(
            document::load_err(&code),
            "source-1.lemma:94..114: This range cannot be converted to a measure unit."
        );
    }
}

// =============================================================================
// Calendar interval — span `as` not supported
// =============================================================================

mod calendar_range_span {
    use super::*;

    #[test]
    fn rejects_span_as_duration_unit() {
        // Calendar range span in duration units is not supported.
        let code = format!(
            r#"spec test
{USES_UNITS}
rule bad: (18 year...67 year) as day as number"#
        );
        assert_eq!(document::load_err(&code), "source-1.lemma:37..63: Cannot convert '18 year...67 year as day': units belong to different measure families with incompatible unit dimensions");
    }

    #[test]
    fn rejects_bare_as_number() {
        let code = r#"spec test
uses lemma units
rule bad: (18 year...67 year) as number"#;
        assert_eq!(document::load_err(code), "source-1.lemma:37..66: Cannot use 'as number' on a measure range, date range or time range without an explicit unit");
    }
}
