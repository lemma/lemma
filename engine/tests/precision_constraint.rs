#![cfg(feature = "compiler")]

//! `-> precision <step>` rounds a value to the nearest whole multiple of its step.

#[path = "support/document.rs"]
pub mod document;
use lemma_engine::{data, parsing::TypeConstraintCommand, Data, Requirement};
use rust_decimal::Decimal;

fn number(text: &str) -> Decimal {
    Decimal::from_str_exact(text).unwrap()
}

fn shown(code: &str, input: Data) -> String {
    let answer = document::load_ok(code)
        .evaluate("s", "2026", "2026", input)
        .unwrap();
    let outcome = &answer["r"];
    outcome
        .format()
        .unwrap_or_else(|| panic!("expected a value, got {outcome:?}"))
        .to_owned()
}

#[test]
fn number_is_rounded_to_a_decimal_step() {
    let code = "spec s\ndata x: number -> precision 0.01\nrule r: x\n";
    for (value, rounded) in [
        ("3.14", "3.14"),
        ("3", "3"),
        ("0", "0"),
        ("3.141", "3.14"),
        ("3.146", "3.15"),
        ("3.145", "3.15"),
        ("-3.145", "-3.15"),
        ("-0.001", "0"),
    ] {
        assert_eq!(shown(code, data! {"x": number(value)}), rounded, "{value}");
    }
}

#[test]
fn number_is_rounded_to_a_step_that_is_no_power_of_ten() {
    let quarter = "spec s\ndata x: number -> precision 0.25\nrule r: x\n";
    for (value, rounded) in [
        ("1.75", "1.75"),
        ("1.8", "1.75"),
        ("1.9", "2"),
        ("-0.6", "-0.5"),
    ] {
        assert_eq!(
            shown(quarter, data! {"x": number(value)}),
            rounded,
            "{value}"
        );
    }
    let fifty = "spec s\ndata x: number -> precision 50\nrule r: x\n";
    for (value, rounded) in [("150", "150"), ("124", "100"), ("125", "150"), ("-20", "0")] {
        assert_eq!(shown(fifty, data! {"x": number(value)}), rounded, "{value}");
    }
}

#[test]
fn rules_read_the_rounded_value() {
    let code = "spec s\ndata x: number -> precision 1\nrule r: x * 2\n";
    assert_eq!(shown(code, data! {"x": number("2.4")}), "4");
    assert_eq!(shown(code, data! {"x": number("2.5")}), "6");
}

#[test]
fn measure_is_rounded_to_a_step_from_any_of_its_units() {
    let code = r#"spec s
data money: measure -> unit eur: 1 -> unit cent: 0.01
data x: money -> precision 0.05 eur
rule r: x as eur
"#;
    for (value, rounded) in [
        ("1.25 eur", "1.25 eur"),
        ("1.27 eur", "1.25 eur"),
        ("1.28 eur", "1.3 eur"),
        ("127 cent", "1.25 eur"),
        ("-0.03 eur", "-0.05 eur"),
    ] {
        assert_eq!(shown(code, data! {"x": value}), rounded, "{value}");
    }
}

#[test]
fn measure_step_in_a_small_unit_rounds_a_value_in_a_large_unit() {
    let code = r#"spec s
data span: measure -> unit minute: 1 -> unit hour: 60
data x: span -> precision 15 minute
rule r: x as minute
"#;
    for (value, rounded) in [
        ("1.5 hour", "90 minute"),
        ("1.4 hour", "90 minute"),
        ("50 minute", "45 minute"),
        ("53 minute", "60 minute"),
    ] {
        assert_eq!(shown(code, data! {"x": value}), rounded, "{value}");
    }
}

#[test]
fn ratio_is_rounded_to_a_step_in_percent() {
    let code = "spec s\ndata x: ratio -> precision 0.1 percent\nrule r: x as percent\n";
    for (value, rounded) in [
        ("12.5 percent", "12.5%"),
        ("12.54 percent", "12.5%"),
        ("12.55 percent", "12.6%"),
        ("125.4 permille", "12.5%"),
    ] {
        assert_eq!(shown(code, data! {"x": value}), rounded, "{value}");
    }
}

#[test]
fn list_elements_are_rounded_one_by_one() {
    let code = r#"spec s
data amount: number -> precision 0.5
data x: amount list
rule r: x -> sum
"#;
    let input = data! {"x": [number("1.5"), number("2.2"), number("-0.3")]};
    assert_eq!(shown(code, input), "3");
}

#[test]
fn a_fallback_is_rounded_too() {
    let code = "spec s\ndata x: number -> precision 0.5 -> default 2.3\nrule r: x\n";
    assert_eq!(shown(code, data! {}), "2.5");
}

#[test]
fn other_constraints_check_the_rounded_value() {
    let code = "spec s\ndata x: number -> precision 1 -> maximum 10\nrule r: x\n";
    assert_eq!(shown(code, data! {"x": number("10.4")}), "10");
    let answer = document::load_ok(code)
        .evaluate("s", "2026", "2026", data! {"x": number("10.6")})
        .unwrap();
    let violations = answer["r"].violations();
    let [source] = violations.as_slice() else {
        panic!("expected one violation, got {violations:?}")
    };
    assert_eq!(source.path, "x");
    assert_eq!(source.requirement, Requirement::Maximum);
}

#[test]
fn a_missing_value_stays_missing() {
    let code = "spec s\ndata x: number -> precision 1\nrule r: x\n";
    let answer = document::load_ok(code)
        .evaluate("s", "2026", "2026", data! {})
        .unwrap();
    let violations = answer["r"].violations();
    let [source] = violations.as_slice() else {
        panic!("expected one violation, got {violations:?}")
    };
    assert_eq!(source.path, "x");
    assert_eq!(source.requirement, Requirement::Present);
}

#[test]
fn plan_publishes_the_step_with_its_unit() {
    let plan = document::load_ok(
        r#"spec s
data money: measure -> unit eur: 1 -> unit cent: 0.01
data x: money -> precision 0.05 eur
rule r: x
"#,
    )
    .plan("s")
    .unwrap();
    let [bound] = plan.bounds("2026", "x").unwrap() else {
        panic!("expected one bound")
    };
    assert_eq!(bound.command, TypeConstraintCommand::Precision);
    assert_eq!(bound.to_string(), "precision: 0.05 eur");
    assert_eq!(
        plan.constraint_magnitude("2026", "x", &bound.value, Some("cent"))
            .as_deref(),
        Some("5")
    );
}

#[test]
fn step_must_be_greater_than_zero() {
    for step in ["0", "-0.01", "0.00"] {
        let error = document::load_err(format!(
            "spec s\ndata x: number -> precision {step}\nrule r: x\n"
        ));
        document::assert_contains(&error, "the precision step must be greater than zero");
    }
    let error = document::load_err(
        r#"spec s
data money: measure -> unit eur: 1
data x: money -> precision 0 eur
rule r: x
"#,
    );
    document::assert_contains(&error, "the precision step must be greater than zero");
}

#[test]
fn step_must_have_the_type_of_the_data() {
    for (code, message) in [
        (
            "spec s\ndata money: measure -> unit eur: 1\ndata x: money -> precision 0.01\nrule r: x\n",
            "the precision step of a measure needs a unit",
        ),
        (
            "spec s\ndata x: ratio -> precision 0.01\nrule r: x\n",
            "the precision step of a ratio needs a unit",
        ),
        (
            "spec s\ndata money: measure -> unit eur: 1\ndata x: number -> precision 0.01 eur\nrule r: x\n",
            "the precision step of a number has no unit",
        ),
        (
            "spec s\ndata x: number -> precision 1 percent\nrule r: x\n",
            "the precision step of a number has no unit",
        ),
    ] {
        document::assert_contains(&document::load_err(code), message);
    }
}

#[test]
fn only_numbers_measures_and_ratios_have_a_precision() {
    for declaration in [
        "data x: text -> precision 1",
        "data x: boolean -> precision 1",
        "data x: date -> precision 1",
        "data x: number range -> precision 1",
    ] {
        let error = document::load_err(format!("spec s\n{declaration}\nrule r: x\n"));
        document::assert_contains(&error, "precision requires a number, a measure or a ratio");
    }
}

#[test]
fn a_second_precision_is_a_planning_error() {
    let error = document::load_err(
        "spec s\ndata x: number -> precision 0.01 -> precision 0.1\nrule r: x\n",
    );
    document::assert_contains(&error, "duplicate precision constraint");
}

#[test]
fn explanation_shows_the_supplied_and_the_rounded_value() {
    let answer = document::load_ok("spec s\ndata x: number -> precision 0.01\nrule r: x\n")
        .evaluate("s", "2026", "2026", data! {"x": number("3.14159")})
        .unwrap();
    let text = answer["r"].explain().to_string();
    assert_eq!(text, "r: 3.14\n└─ x: 3.14\n   └─ x\n      └─ x: 3.14159");
}

#[test]
fn the_precision_of_the_type_leads_over_its_parent() {
    let own = r#"spec s
data amount: number -> precision 0.5
data x: amount -> precision 0.2
rule r: x
"#;
    // Rounding to 0.5 first would give 0.6.
    assert_eq!(shown(own, data! {"x": number("0.3")}), "0.4");
    let inherited = r#"spec s
data amount: number -> precision 0.5
data x: amount
rule r: x
"#;
    assert_eq!(shown(inherited, data! {"x": number("0.3")}), "0.5");
}
