#![cfg(feature = "compiler")]

#[path = "support/document.rs"]
pub mod document;

#[test]
fn planning_local_duration_typedef_accepts_singular_and_plural_literals() {
    let code = r#"spec test
uses lemma std
rule value: (2 hour + 30 minute) as minute"#;
    let value = document::formatted(code, "test", "value");
    assert_eq!(value, "150 minute");
}

#[test]
fn planning_local_duration_typedef_accepts_plural_to_singular_conversion() {
    let code = r#"spec test
uses lemma std
rule value: 1 hour as hour"#;
    let value = document::formatted(code, "test", "value");
    assert_eq!(value, "1 hour");
}

#[test]
fn planning_imported_duration_typedef_exposes_units() {
    let code = r#"spec base_types
uses lemma std
data duration: std.duration

spec test
uses base_types
uses lemma std
data duration: base_types.duration
rule value: 90 minute as hour as number"#;
    let value = document::formatted(code, "test", "value");
    assert_eq!(value, "1.5");
}

#[test]
fn planning_duration_name_is_ordinary_user_type_name_after_keyword_removal() {
    let code = r#"spec test
uses lemma std
data duration: std.duration
data elapsed: duration -> suggest 2 hour
rule value: elapsed as minute"#;
    let answer=document::load_ok(code).evaluate("test","2026-03-07",lemma_engine::data!{"elapsed":lemma_engine::InputValue::Amount(2.into(),"hour".into())}).expect("evaluate");
    document::assert_amount(&answer["value"], "minute", 120, 1);
}

#[test]
fn planning_duration_trait_allows_extra_custom_units() {
    let code = r#"spec test
uses lemma std
data duration: std.duration
data travel_duration: duration
  -> unit fortnight: 1209600
data trip: 1 fortnight
rule value: trip as day as number"#;
    let value = document::formatted(code, "test", "value");
    assert_eq!(value, "14");
}

#[test]
fn planning_bare_duration_literal_without_visible_typedef() {
    let code = r#"spec test
rule value: 2 hour"#;
    document::assert_amount(&document::evaluate(code, "test")["value"], "hour", 2, 1);
    let unknown = code.replace("2 hour", "2 shift");
    assert_eq!(
        document::load_err(unknown),
        "source-1.lemma:22..29: Unknown unit 'shift'"
    );
}

#[test]
fn planning_duration_parent_type_without_visible_typedef_rejected() {
    let code = r#"spec test
data elapsed: duration"#;
    document::expect_plan_error_insensitive(code, "duration");
}

#[test]
fn planning_trait_duration_requires_second_factor_one() {
    let code = r#"spec test
data duration: measure
  -> unit second: 2
  -> unit hour: 3600
  -> trait duration"#;
    document::expect_plan_error_insensitive(code, "second 1");
}

#[test]
fn planning_trait_duration_requires_second_unit() {
    let code = r#"spec test
data duration: measure
  -> unit hour: 3600
  -> trait duration"#;
    document::expect_plan_error_insensitive(code, "second");
}

#[test]
fn planning_duplicate_trait_duration_rejected() {
    let code = r#"spec test
data duration: measure
  -> unit second: 1
  -> trait duration
  -> trait duration"#;
    document::expect_plan_error_insensitive(code, "duplicate");
}

#[test]
fn planning_unknown_trait_rejected() {
    let code = r#"spec test
data duration: measure
  -> unit second: 1
  -> trait temporal"#;
    document::expect_plan_error_insensitive(code, "trait");
}

#[test]
fn planning_trait_duration_on_non_measure_rejected() {
    let code = r#"spec test
data x: number
  -> trait duration"#;
    document::expect_plan_error_insensitive(code, "measure");
}
