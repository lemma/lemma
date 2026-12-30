//! Typed scalar defaults and sealed import bindings.

use crate::document;

use crate::lists::*;

#[test]
fn default_number_evaluates() {
    let engine = document::load_ok(
        r#"
spec test
data n: number -> default 42
rule r: n
"#,
    );
    assert_eq!(
        engine
            .evaluate("test", "2026-10-05", "2026-10-05", lemma_engine::data! {})
            .expect("evaluate")["r"],
        42
    );
}

#[test]
fn default_measure_evaluates() {
    let engine = load_ok(
        r#"
spec test
uses lemma units
data age: units.calendar -> default 25 year
rule r: age as year
"#,
    );
    assert_eq!(
        value(&evaluate(&engine, "test", Data::new()), "r"),
        "25 year"
    );
}

#[test]
fn default_overridden_by_caller() {
    let engine = load_ok(
        r#"
spec test
uses lemma units
data age: units.calendar -> default 25 year
rule r: age as year
"#,
    );
    assert_eq!(
        value(
            &evaluate(
                &engine,
                "test",
                data([("age", InputValue::Amount(30.into(), "year".into()))])
            ),
            "r"
        ),
        "30 year"
    );
}

#[test]
fn default_boolean() {
    let engine = crate::document::load_ok(
        r#"
spec test
data active: boolean -> default true
rule r: active
"#,
    );
    assert!(matches!(
        engine
            .evaluate("test", "2026-10-05", "2026-10-05", lemma_engine::data! {})
            .expect("evaluate")["r"]
            .value(),
        Some(lemma_engine::Value::Boolean(true))
    ));
}

#[test]
fn default_text_with_options() {
    let engine = crate::document::load_ok(
        r#"
spec test
data status: text
  -> option "a"
  -> option "b"
  -> default "a"
rule r: status
"#,
    );
    assert!(
        matches!(engine.evaluate("test","2026-10-05","2026-10-05",lemma_engine::data!{}).expect("evaluate")["r"].value(), Some(lemma_engine::Value::Text(s)) if s == "a")
    );
}

#[test]
fn default_violating_minimum_is_planning_error() {
    let joined = document::load_err(
        r#"
spec test
data n: number -> minimum 10 -> default 5
rule r: n
"#,
    );
    assert_eq!(
        &joined.to_lowercase(),
        "source-1.lemma:11..52: literal fallback violates a declared requirement"
    );
}

#[test]
fn default_twice_on_scalar_is_planning_error() {
    let joined = document::load_err(
        r#"
spec test
data n: number
  -> default 1
  -> default 2
"#,
    );
    assert_eq!(&joined, "source-1.lemma:43..55: duplicate fallback");
}

#[test]
fn default_several_values_on_scalar_is_planning_error() {
    let joined = document::load_err(
        r#"
spec test
data rate: ratio
  -> default 5%, 6%
"#,
    );
    assert_eq!(
        &joined,
        "source-1.lemma:30..47: a fallback requires one literal"
    );
}

#[test]
fn fill_is_unknown_command() {
    let joined = document::load_err(
        r#"
spec test
data n: number -> fill 42
"#,
    );
    assert_eq!(&joined, "source-1.lemma:3:19: Unknown constraint command 'fill'. Valid commands: help, suggest, default, add, unit, trait, minimum, maximum, above, below, lower, upper, precision, option, options, length");
}

#[test]
fn suggestion_does_not_change_fallback() {
    let engine = load_ok(
        r#"
spec test
data n: number -> default 1 -> suggest 2
rule r: n
"#,
    );
    assert_eq!(evaluate(&engine, "test", Data::new())["r"], 1);
}

#[test]
fn deprecated_standalone_with_is_parse_error() {
    let joined = document::load_err(
        r#"
spec inner
data v: number

spec outer
uses i: inner
with i.v: 42
"#,
    );
    assert_eq!(&joined, "source-1.lemma:7:1: Standalone `with alias.field: value` is not allowed Use `uses alias: spec -> with field: value`");
}

#[test]
fn several_field_pairs_on_one_line_for_single_instance() {
    let engine = load_ok(
        r#"
spec employee
data name: text
data salary: measure
  -> unit eur: 1.00

spec payroll
uses ada: employee
  -> with name: "Ada", salary: 9000 eur

rule paid:
  ada.salary
"#,
    );
    assert_eq!(
        value(&evaluate(&engine, "payroll", Data::new()), "paid"),
        "9000 eur"
    );
}

#[test]
fn field_pair_after_bare_number_is_not_a_unit() {
    let engine = document::load_ok(
        r#"
spec line
data qty: number
data sku: text

spec order
uses first_line: line
  -> with qty: 3, sku: "latte"

rule ordered:
  first_line.qty
"#,
    );
    assert_eq!(
        engine
            .evaluate("order", "2026-10-05", "2026-10-05", lemma_engine::data! {})
            .expect("evaluate")["ordered"],
        3
    );
}

#[test]
fn dotted_field_pair_after_bare_number_is_not_a_qualified_unit() {
    let engine = crate::document::load_ok(
        r#"
spec product_info
data code: text

spec line
data qty: number
uses item: product_info

spec order
uses first_line: line
  -> with qty: 3, item.code: "latte"

rule ordered:
  first_line.qty

rule code:
  first_line.item.code
"#,
    );
    let response = engine
        .evaluate("order", "2026-10-05", "2026-10-05", lemma_engine::data! {})
        .expect("evaluate");
    assert_eq!(response["ordered"], 3);
    assert!(matches!(response["code"].value(), Some(lemma_engine::Value::Text(s)) if s == "latte"));
}

#[test]
fn missing_comma_between_field_pairs_is_parse_error() {
    let joined = document::load_err(
        r#"
spec line
data qty: number
data sku: text

spec order
uses first_line: line
  -> with qty: 3 sku: "latte"
"#,
    );
    assert_eq!(&joined, "source-1.lemma:8:18: Expected a comma between field pairs Separate field pairs with commas, for example `-> with qty: 3, sku: \"latte\"`");
}

#[test]
fn missing_comma_before_dotted_field_pair_is_parse_error() {
    let joined = document::load_err(
        r#"
spec product_info
data code: text

spec line
data qty: number
uses item: product_info

spec order
uses first_line: line
  -> with qty: 3 item.code: "latte"
"#,
    );
    assert_eq!(&joined, "source-1.lemma:11:18: Expected a comma between field pairs Separate field pairs with commas, for example `-> with qty: 3, sku: \"latte\"`");
}

#[test]
fn trailing_comma_after_field_pair_is_parse_error() {
    let joined = document::load_err(
        r#"
spec line
data qty: number

spec order
uses first_line: line
  -> with qty: 3,
"#,
    );
    assert_eq!(&joined, "source-1.lemma:8:1: Trailing or empty comma in list Remove the extra comma, or add the missing field pair");
}

#[test]
fn spaced_comma_between_numbers_is_not_a_digit_separator() {
    let joined = document::load_err(
        r#"
spec test
data n: number
  -> default 1, 000
"#,
    );

    assert_eq!(
        &joined,
        "source-1.lemma:28..45: a fallback requires one literal"
    );
}

#[test]
fn show_exposes_value_not_suggestion() {
    let engine = load_ok(
        r#"
spec test
data n: number -> default 42
rule r: n
"#,
    );
    let plan = engine.plan("test").unwrap();
    let shown =
        lemma_engine::formatting::format_spec_refs(&[&plan.show("2026").unwrap().declaration]);
    assert_eq!(
        shown
            .lines()
            .map(str::trim)
            .filter(|line| line.starts_with("->"))
            .collect::<Vec<_>>(),
        ["-> default 42"]
    );
    assert_eq!(plan.evaluate("2026", "2026", Data::new()).unwrap()["r"], 42);
}

#[test]
fn default_ratio() {
    let engine = load_ok(
        r#"
spec test
data rate: ratio -> default 15%
rule r: rate
"#,
    );
    assert_eq!(value(&evaluate(&engine, "test", Data::new()), "r"), "15%");
}
