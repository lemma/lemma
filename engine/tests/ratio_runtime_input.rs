#![cfg(feature = "compiler")]

//! Strict runtime-input grammar for ratio data.
#[path = "support/document.rs"]
pub mod document;
use lemma_engine::{data, Error};
const PERCENT_SPEC: &str = r#"
spec s
data r: ratio
rule out: r
"#;
#[test]
fn rejects_bare_zero() {
    let engine = document::load_ok(PERCENT_SPEC);
    let Err(Error::InvalidValue { path, message }) =
        engine.evaluate("s", "2026", "2026", data! {"r":"0"})
    else {
        panic!("expected a data error")
    };
    assert_eq!(path, "r");
    assert_eq!(message, "ratio requires a unit");
}

#[test]
fn rejects_bare_decimal() {
    let engine = document::load_ok(PERCENT_SPEC);
    let Err(Error::InvalidValue { path, message }) =
        engine.evaluate("s", "2026", "2026", data! {"r":"0.5"})
    else {
        panic!("expected a data error")
    };
    assert_eq!(path, "r");
    assert_eq!(message, "ratio requires a unit");
}

#[test]
fn rejects_bare_negative() {
    let engine = document::load_ok(PERCENT_SPEC);
    let Err(Error::InvalidValue { path, message }) =
        engine.evaluate("s", "2026", "2026", data! {"r":"-0.25"})
    else {
        panic!("expected a data error")
    };
    assert_eq!(path, "r");
    assert_eq!(message, "ratio requires a unit");
}

// ─── Accepted: percent sigil ──────────────────────────────────────────

#[test]
fn accepts_percent_sigil_integer() {
    let engine = document::load_ok(PERCENT_SPEC);
    let result = engine
        .evaluate("s", "2026", "2026", data! {"r":"50%"})
        .unwrap();
    document::assert_percent(&result["out"], "50");
    assert_eq!(result["out"].format(), Some("50%"));
}

#[test]
fn accepts_percent_sigil_decimal() {
    let engine = document::load_ok(PERCENT_SPEC);
    let result = engine
        .evaluate("s", "2026", "2026", data! {"r":"50.5%"})
        .unwrap();
    document::assert_percent(&result["out"], "50.5");
    assert_eq!(result["out"].format(), Some("50.5%"));
}

#[test]
fn accepts_percent_sigil_negative() {
    let engine = document::load_ok(PERCENT_SPEC);
    let result = engine
        .evaluate("s", "2026", "2026", data! {"r":"-50%"})
        .unwrap();
    document::assert_percent(&result["out"], "-50");
    assert_eq!(result["out"].format(), Some("-50%"));
}

#[test]
fn comma_thousands_separator_in_percent_vetoes() {
    let engine = document::load_ok(PERCENT_SPEC);
    let Err(Error::InvalidValue { path, message }) =
        engine.evaluate("s", "2026", "2026", data! {"r":"5,000%"})
    else {
        panic!("expected a data error")
    };
    assert_eq!(path, "r");
    assert_eq!(message, "invalid ratio literal");
}

// ─── Accepted: permille sigil ─────────────────────────────────────────

#[test]
fn accepts_permille_sigil() {
    let engine = document::load_ok(PERCENT_SPEC);
    let result = engine
        .evaluate("s", "2026", "2026", data! {"r":"25%%"})
        .unwrap();
    document::assert_percent(&result["out"], "2.5");
    assert_eq!(result["out"].format(), Some("25%%"));
}

#[test]
fn accepts_permille_sigil_negative() {
    let engine = document::load_ok(PERCENT_SPEC);
    let result = engine
        .evaluate("s", "2026", "2026", data! {"r":"-25%%"})
        .unwrap();
    document::assert_percent(&result["out"], "-2.5");
    assert_eq!(result["out"].format(), Some("-25%%"));
}

// ─── Accepted: keyword forms (single and multi-space) ─────────────────

#[test]
fn accepts_percent_keyword_single_space() {
    let engine = document::load_ok(PERCENT_SPEC);
    let result = engine
        .evaluate("s", "2026", "2026", data! {"r":"50 percent"})
        .unwrap();
    document::assert_percent(&result["out"], "50");
    assert_eq!(result["out"].format(), Some("50%"));
}

#[test]
fn accepts_percent_keyword_multi_space() {
    let engine = document::load_ok(PERCENT_SPEC);
    let result = engine
        .evaluate("s", "2026", "2026", data! {"r":"50    percent"})
        .unwrap();
    document::assert_percent(&result["out"], "50");
    assert_eq!(result["out"].format(), Some("50%"));
}

#[test]
fn accepts_percent_keyword_tab() {
    let engine = document::load_ok(PERCENT_SPEC);
    let result = engine
        .evaluate("s", "2026", "2026", data! {"r":"50\tpercent"})
        .unwrap();
    document::assert_percent(&result["out"], "50");
    assert_eq!(result["out"].format(), Some("50%"));
}

#[test]
fn accepts_permille_keyword() {
    let engine = document::load_ok(PERCENT_SPEC);
    let result = engine
        .evaluate("s", "2026", "2026", data! {"r":"25 permille"})
        .unwrap();
    document::assert_percent(&result["out"], "2.5");
    assert_eq!(result["out"].format(), Some("25%%"));
}

// ─── Accepted: user-defined ratio unit ────────────────────────────────

#[test]
fn accepts_user_defined_ratio_unit() {
    let engine = document::load_ok(
        r#"
spec s
data r: ratio -> unit basis_points: 10000
rule out: r
"#,
    );
    let result = engine
        .evaluate("s", "2026", "2026", data! {"r":"500 basis_points"})
        .unwrap();
    document::assert_percent(&result["out"], "5");
    assert_eq!(result["out"].format(), Some("500 basis_points"));
}

// ─── Cross-form equivalence ───────────────────────────────────────────

#[test]
fn sigil_and_keyword_produce_same_value() {
    let engine = document::load_ok(PERCENT_SPEC);
    let result = engine
        .evaluate("s", "2026", "2026", data! {"r":"50%"})
        .unwrap();
    document::assert_percent(&result["out"], "50");
    assert_eq!(result["out"].format(), Some("50%"));
    let result = engine
        .evaluate("s", "2026", "2026", data! {"r":"50 percent"})
        .unwrap();
    document::assert_percent(&result["out"], "50");
    assert_eq!(result["out"].format(), Some("50%"));
}

#[test]
fn permille_sigil_and_keyword_produce_same_value() {
    let engine = document::load_ok(PERCENT_SPEC);
    let result = engine
        .evaluate("s", "2026", "2026", data! {"r":"25%%"})
        .unwrap();
    document::assert_percent(&result["out"], "2.5");
    assert_eq!(result["out"].format(), Some("25%%"));
    let result = engine
        .evaluate("s", "2026", "2026", data! {"r":"25 permille"})
        .unwrap();
    document::assert_percent(&result["out"], "2.5");
    assert_eq!(result["out"].format(), Some("25%%"));
}

// ─── Rejected: empty / whitespace ─────────────────────────────────────

#[test]
fn rejects_empty() {
    let engine = document::load_ok(PERCENT_SPEC);
    let Err(Error::InvalidValue { path, message }) =
        engine.evaluate("s", "2026", "2026", data! {"r":""})
    else {
        panic!("expected a data error")
    };
    assert_eq!(path, "r");
    assert_eq!(message, "ratio cannot be empty");
}

#[test]
fn rejects_whitespace_only() {
    let engine = document::load_ok(PERCENT_SPEC);
    let Err(Error::InvalidValue { path, message }) =
        engine.evaluate("s", "2026", "2026", data! {"r":"   "})
    else {
        panic!("expected a data error")
    };
    assert_eq!(path, "r");
    assert_eq!(message, "ratio cannot be empty");
}

// ─── Rejected: sigil without number ───────────────────────────────────

#[test]
fn rejects_bare_percent_sigil() {
    let engine = document::load_ok(PERCENT_SPEC);
    let Err(Error::InvalidValue { path, message }) =
        engine.evaluate("s", "2026", "2026", data! {"r":"%"})
    else {
        panic!("expected a data error")
    };
    assert_eq!(path, "r");
    assert_eq!(message, "invalid ratio literal");
}

#[test]
fn rejects_bare_permille_sigil() {
    let engine = document::load_ok(PERCENT_SPEC);
    let Err(Error::InvalidValue { path, message }) =
        engine.evaluate("s", "2026", "2026", data! {"r":"%%"})
    else {
        panic!("expected a data error")
    };
    assert_eq!(path, "r");
    assert_eq!(message, "invalid ratio literal");
}

#[test]
fn rejects_sigil_before_number() {
    let engine = document::load_ok(PERCENT_SPEC);
    let Err(Error::InvalidValue { path, message }) =
        engine.evaluate("s", "2026", "2026", data! {"r":"%5"})
    else {
        panic!("expected a data error")
    };
    assert_eq!(path, "r");
    assert_eq!(message, "invalid ratio literal");
    let Err(Error::InvalidValue { path, message }) =
        engine.evaluate("s", "2026", "2026", data! {"r":"%%5"})
    else {
        panic!("expected a data error")
    };
    assert_eq!(path, "r");
    assert_eq!(message, "invalid ratio literal");
}

// ─── Rejected: sigil with separator (strict glue rule) ────────────────

#[test]
fn rejects_percent_sigil_with_space() {
    let engine = document::load_ok(PERCENT_SPEC);
    let Err(Error::InvalidValue { path, message }) =
        engine.evaluate("s", "2026", "2026", data! {"r":"5 %"})
    else {
        panic!("expected a data error")
    };
    assert_eq!(path, "r");
    assert_eq!(message, "invalid ratio literal");
}

#[test]
fn rejects_permille_sigil_with_space() {
    let engine = document::load_ok(PERCENT_SPEC);
    let Err(Error::InvalidValue { path, message }) =
        engine.evaluate("s", "2026", "2026", data! {"r":"5  %%"})
    else {
        panic!("expected a data error")
    };
    assert_eq!(path, "r");
    assert_eq!(message, "invalid ratio literal");
}

// ─── Rejected: digit after sigil / mixed sigil-keyword ────────────────

#[test]
fn rejects_digit_after_percent_sigil() {
    let engine = document::load_ok(PERCENT_SPEC);
    let Err(Error::InvalidValue { path, message }) =
        engine.evaluate("s", "2026", "2026", data! {"r":"5%5"})
    else {
        panic!("expected a data error")
    };
    assert_eq!(path, "r");
    assert_eq!(message, "invalid ratio literal");
}

#[test]
fn rejects_digit_after_permille_sigil() {
    let engine = document::load_ok(PERCENT_SPEC);
    let Err(Error::InvalidValue { path, message }) =
        engine.evaluate("s", "2026", "2026", data! {"r":"5%%5"})
    else {
        panic!("expected a data error")
    };
    assert_eq!(path, "r");
    assert_eq!(message, "invalid ratio literal");
}

#[test]
fn rejects_sigil_glued_to_keyword() {
    let engine = document::load_ok(PERCENT_SPEC);
    let Err(Error::InvalidValue { path, message }) =
        engine.evaluate("s", "2026", "2026", data! {"r":"5%percent"})
    else {
        panic!("expected a data error")
    };
    assert_eq!(path, "r");
    assert_eq!(message, "invalid ratio literal");
}

// ─── Rejected: trailing junk ──────────────────────────────────────────

#[test]
fn rejects_trailing_token_after_keyword() {
    let engine = document::load_ok(PERCENT_SPEC);
    let Err(Error::InvalidValue { path, message }) =
        engine.evaluate("s", "2026", "2026", data! {"r":"50 percent extra"})
    else {
        panic!("expected a data error")
    };
    assert_eq!(path, "r");
    assert_eq!(message, "invalid ratio literal");
}

// ─── Rejected: unknown unit name ──────────────────────────────────────

#[test]
fn rejects_unknown_unit_name() {
    let engine = document::load_ok(PERCENT_SPEC);
    let Err(Error::InvalidValue { path, message }) =
        engine.evaluate("s", "2026", "2026", data! {"r":"50 fictional"})
    else {
        panic!("expected a data error")
    };
    assert_eq!(path, "r");
    assert_eq!(message, "unknown ratio unit 'fictional'");
}

// ─── Measure-side regression: `%` is no longer accepted by NumberWithUnit ───

#[test]
fn measure_type_rejects_percent_sigil() {
    let engine = document::load_ok(
        r#"
spec s
data r: measure -> unit eur: 1
rule out: r
"#,
    );
    let Err(Error::InvalidValue { path, message }) =
        engine.evaluate("s", "2026", "2026", data! {"r":"5%"})
    else {
        panic!("expected a data error")
    };
    assert_eq!(path, "r");
    assert_eq!(message, "expected a measure unit");
}

#[test]
fn measure_type_rejects_permille_sigil() {
    let engine = document::load_ok(
        r#"
spec s
data r: measure -> unit eur: 1
rule out: r
"#,
    );
    let Err(Error::InvalidValue { path, message }) =
        engine.evaluate("s", "2026", "2026", data! {"r":"5%%"})
    else {
        panic!("expected a data error")
    };
    assert_eq!(path, "r");
    assert_eq!(message, "expected a measure unit");
}

#[test]
fn custom_ratio_unit_result_displays_magnitude_in_that_unit() {
    let engine =
        document::load_ok("spec bps\ndata r: ratio -> unit basis_points: 10000\nrule out: r");
    let result = engine
        .evaluate("bps", "2026", "2026", data! {"r":"500 basis_points"})
        .unwrap();
    document::assert_percent(&result["out"], "5");
    assert_eq!(result["out"].format(), Some("500 basis_points"));
}

#[test]
fn text_and_ratio_keep_their_declared_meanings() {
    let source = r#"
spec spread
data rate: ratio -> unit basis_points: 10000
data label: text
rule cost: rate
rule description: label
"#;
    let a = document::load_ok(source)
        .evaluate(
            "spread",
            "2026",
            "2026",
            data! {"rate":"500 basis_points","label":"  500 basis_points  "},
        )
        .unwrap();
    document::assert_percent(&a["cost"], "5");
    assert_eq!(a["description"].format(), Some("  500 basis_points  "));
}

#[test]
fn qualified_input_distinguishes_ratio_declarers() {
    let source = r#"
spec spreads
data first_rate: ratio -> unit basis_points: 10000
data second_rate: ratio -> unit basis_points: 100
rule spread: first_rate + second_rate
"#;
    let plan = document::load_ok(source).plan("spreads").unwrap();
    let Err(Error::InvalidValue { path, message }) =
        plan.evaluate("2026", "2026", data! {"first_rate":"5 basis_points"})
    else {
        panic!("expected ambiguity")
    };
    assert_eq!(path, "first_rate");
    assert_eq!(message, "ambiguous ratio unit 'basis_points'");
    let a=plan.evaluate("2026", "2026", data!{"first_rate":"5 first_rate.basis_points","second_rate":"5 second_rate.basis_points"}).unwrap();
    document::assert_percent(&a["spread"], "5.05");
}
