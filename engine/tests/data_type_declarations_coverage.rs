#![cfg(feature = "compiler")]

//! QA coverage for parse-time `DataValue::Definition` (constraints / literals).
//!
//! Matrix: every primitive keyword x applicable-vs-incompatible constraint.
//! Named-typedef references: happy + unknown + name-collision with rule.
//! Qualified parent types (`uses` plus `data x: alias.TypeName`): happy + unknown + errors.

#[path = "support/document.rs"]
pub mod document;
use lemma_engine::{data, Engine, Requirement};

fn check_violation(
    plan: &lemma_engine::Plan,
    key: &str,
    value: impl Into<lemma_engine::InputValue>,
    requirement: Requirement,
) {
    let mut input = lemma_engine::Data::new();
    input.insert(key, value);
    let response = plan.evaluate(input).expect("evaluate constrained input");
    let violations = response["r"].violations();
    let [source] = violations.as_slice() else {
        panic!("expected one violation, got {violations:?}")
    };
    assert_eq!(source.path, key);
    assert_eq!(source.requirement, requirement);
}

fn assert_duplicate_constraint_error(joined: &str, command: &str) {
    assert_eq!(
        joined.split_once(": ").unwrap().1,
        format!("duplicate {command} constraint")
    );
}

fn assert_inverted_bounds_error(joined: &str, type_name: &str, min: &str, max: &str) {
    let expected = format!(
        "Type '{type_name}' has invalid range: minimum {min} is greater than maximum {max}"
    );
    assert_eq!(joined.split_once(": ").unwrap().1, expected);
}

fn fraction_ones(n: usize) -> String {
    "1".repeat(n)
}

#[test]
fn primitive_number_type_only_missing_vetoes() {
    let code = r#"
spec s
data x: number
rule r: x
"#;
    let answer = document::evaluate(code, "s");
    assert_eq!(document::present_paths(&answer, "r"), ["x"]);
}

#[test]
fn primitive_text_type_only_missing_vetoes() {
    let code = r#"
spec s
data x: text
rule r: x
"#;
    let answer = document::evaluate(code, "s");
    assert_eq!(document::present_paths(&answer, "r"), ["x"]);
}

#[test]
fn primitive_boolean_type_only_missing_vetoes() {
    let code = r#"
spec s
data b: boolean
rule r: b
"#;
    let answer = document::evaluate(code, "s");
    assert_eq!(document::present_paths(&answer, "r"), ["b"]);
}

#[test]
fn primitive_date_type_only_missing_vetoes() {
    let code = r#"
spec s
data d: date
rule r: d
"#;
    let answer = document::evaluate(code, "s");
    assert_eq!(document::present_paths(&answer, "r"), ["d"]);
}

#[test]
fn lemma_typedef_duration_missing_data_vetoes() {
    let code = r#"
spec s
uses lemma std
data d: std.duration
rule r: d
"#;
    let answer = document::evaluate(code, "s");
    assert_eq!(document::present_paths(&answer, "r"), ["d"]);
}

#[test]
fn primitive_percent_type_only_missing_vetoes() {
    let code = r#"
spec s
data p: ratio
rule r: p
"#;
    let answer = document::evaluate(code, "s");
    assert_eq!(document::present_paths(&answer, "r"), ["p"]);
}

// ─── Constraint × primitive compatibility matrix ─────────────────────

// `minimum` / `maximum` on number: valid, enforced
#[test]
fn number_minimum_enforces_on_user_value() {
    let code = r#"
spec s
data n: number -> minimum 10
rule r: n
"#;
    let plan = document::load_ok(code).plan("s", "2026").unwrap();
    check_violation(&plan, "n", 5, Requirement::Minimum);
}

#[test]
fn number_maximum_enforces_on_user_value() {
    let code = r#"
spec s
data n: number -> maximum 5
rule r: n
"#;
    let plan = document::load_ok(code).plan("s", "2026").unwrap();
    check_violation(&plan, "n", 10, Requirement::Maximum);
}

// `minimum` on text: INCOMPATIBLE — must be rejected at plan time
#[test]
fn text_minimum_constraint_is_rejected() {
    let code = r#"
spec s
data x: text -> minimum 5
rule r: x
"#;
    let mut engine = lemma_engine::Engine::new();
    let joined = document::plan_all(&mut engine, code)
        .expect_err("expected failure")
        .to_string();
    assert!(
        !joined.is_empty() && (joined.contains("minimum") || joined.contains("text")),
        "text does not support `minimum`; must be rejected, got: {joined}"
    );
}

// `decimals` on boolean: INCOMPATIBLE
#[test]
fn boolean_decimals_constraint_is_rejected() {
    let code = r#"
spec s
data b: boolean -> decimals 2
rule r: b
"#;
    let mut engine = lemma_engine::Engine::new();
    let joined = document::plan_all(&mut engine, code)
        .expect_err("expected failure")
        .to_string();
    assert!(
        !joined.is_empty() && (joined.contains("decimals") || joined.contains("boolean")),
        "boolean does not support `decimals`; must be rejected, got: {joined}"
    );
}

fn assert_decimals_needs_a_unit(joined: &str, kind: &str, type_name: &str, suggestion: &str) {
    assert!(
        joined.contains(&format!(
            "'decimals' is not valid on {kind} type '{type_name}': precision depends on the unit."
        )),
        "`decimals` on a {kind} must be rejected, got: {joined}"
    );
    assert!(
        joined.contains(&format!("for example '{suggestion}'")),
        "error must suggest '{suggestion}', got: {joined}"
    );
}

// `decimals` on measure: INCOMPATIBLE (precision depends on the unit)
#[test]
fn measure_decimals_constraint_is_rejected() {
    let code = r#"
spec s
data money: measure -> unit eur: 1 -> unit cent: 0.01 -> decimals 2
rule r: money
"#;
    let mut engine = lemma_engine::Engine::new();
    let joined = document::plan_all(&mut engine, code)
        .expect_err("expected failure")
        .to_string();
    assert_decimals_needs_a_unit(&joined, "measure", "money", "money -> round 0.01 eur");
}

#[test]
fn zero_decimals_on_a_measure_suggests_a_whole_unit_step() {
    let code = r#"
spec s
data money: measure -> unit eur: 1 -> unit cent: 0.01 -> decimals 0
rule r: money
"#;
    let mut engine = lemma_engine::Engine::new();
    let joined = document::plan_all(&mut engine, code)
        .expect_err("expected failure")
        .to_string();
    assert_decimals_needs_a_unit(&joined, "measure", "money", "money -> round 1 eur");
}

#[test]
fn decimals_on_a_type_extending_a_measure_is_rejected() {
    let code = r#"
spec s
data money: measure -> unit eur: 1 -> unit cent: 0.01
data price: money -> decimals 2
rule r: price
"#;
    let mut engine = lemma_engine::Engine::new();
    let joined = document::plan_all(&mut engine, code)
        .expect_err("expected failure")
        .to_string();
    assert_decimals_needs_a_unit(&joined, "measure", "money", "price -> round 0.01 eur");
}

// `decimals` on ratio: INCOMPATIBLE (precision depends on the unit)
#[test]
fn ratio_decimals_constraint_is_rejected() {
    let code = r#"
spec s
data rate: ratio -> decimals 2
rule r: rate
"#;
    let mut engine = lemma_engine::Engine::new();
    let joined = document::plan_all(&mut engine, code)
        .expect_err("expected failure")
        .to_string();
    assert_decimals_needs_a_unit(&joined, "ratio", "rate", "rate -> round 0.01 percent");
}

#[test]
fn decimals_on_a_type_extending_a_ratio_is_rejected() {
    let code = r#"
spec s
data share: ratio -> maximum 100 percent
data discount: share -> decimals 1
rule r: discount
"#;
    let mut engine = lemma_engine::Engine::new();
    let joined = document::plan_all(&mut engine, code)
        .expect_err("expected failure")
        .to_string();
    assert_decimals_needs_a_unit(&joined, "ratio", "share", "discount -> round 0.1 percent");
}

// `decimals` on text: INCOMPATIBLE
#[test]
fn text_decimals_constraint_is_rejected() {
    let code = r#"
spec s
data x: text -> decimals 2
rule r: x
"#;
    let mut engine = lemma_engine::Engine::new();
    let joined = document::plan_all(&mut engine, code)
        .expect_err("expected failure")
        .to_string();
    assert!(
        !joined.is_empty() && (joined.contains("decimals") || joined.contains("text")),
        "text does not support `decimals`; must be rejected, got: {joined}"
    );
}

// `unit` on date: INCOMPATIBLE
#[test]
fn date_unit_constraint_is_rejected() {
    let code = r#"
spec s
data d: date -> unit meter: 1
rule r: d
"#;
    let mut engine = lemma_engine::Engine::new();
    let joined = document::plan_all(&mut engine, code)
        .expect_err("expected failure")
        .to_string();
    assert!(
        !joined.is_empty() && (joined.contains("unit") || joined.contains("date")),
        "date does not support `unit`; must be rejected, got: {joined}"
    );
}

// `length` on text: VALID
#[test]
fn text_length_constraint_enforces_on_user_value() {
    let code = r#"
spec s
data msg: text -> length 5
rule r: msg
"#;
    let plan = document::load_ok(code).plan("s", "2026").unwrap();
    check_violation(&plan, "msg", "way too long", Requirement::Length);
}

// `length` on number: INCOMPATIBLE
#[test]
fn number_length_constraint_is_rejected() {
    let code = r#"
spec s
data n: number -> length 5
rule r: n
"#;
    let mut engine = lemma_engine::Engine::new();
    let joined = document::plan_all(&mut engine, code)
        .expect_err("expected failure")
        .to_string();
    assert!(
        !joined.is_empty() && (joined.contains("length") || joined.contains("number")),
        "number does not support `length`; must be rejected, got: {joined}"
    );
}

// ─── Suggest constraint ──────────────────────────────────────────────

#[test]
fn suggest_constraint_does_not_commit_when_missing() {
    let code = r#"
spec s
data n: number -> suggest 42
rule r: n
"#;
    let answer = document::evaluate(code, "s");
    assert_eq!(document::present_paths(&answer, "r"), ["n"]);
}

#[test]
fn suggest_is_overridden_by_user_value() {
    let code = r#"
spec s
data n: number -> suggest 42
rule r: n
"#;
    let response = document::load_ok(code)
        .evaluate("s", "2026", data! {"n":99})
        .unwrap();
    assert_eq!(response["r"].format(), Some("99"));
}

#[test]
fn suggest_that_violates_sibling_constraint_is_rejected() {
    // Suggest 3 violates `minimum 5` on the same chain.
    let code = r#"
spec s
data n: number -> suggest 3 -> minimum 5
rule r: n
"#;
    let mut engine = lemma_engine::Engine::new();
    let joined = document::plan_all(&mut engine, code)
        .expect_err("expected failure")
        .to_string();
    assert!(
        joined.contains("suggestion") && (joined.contains("minimum") || joined.contains("3")),
        "suggestion violating minimum on same chain must be rejected, got: {joined}"
    );
}

#[test]
fn suggest_of_wrong_primitive_is_rejected() {
    let code = r#"
spec s
data n: number -> suggest "not a number"
rule r: n
"#;
    let mut engine = lemma_engine::Engine::new();
    let joined = document::plan_all(&mut engine, code)
        .expect_err("expected failure")
        .to_string();
    assert!(
        joined.contains("suggest") && joined.contains("number"),
        "wrong-primitive suggestion must name suggest + number, got: {joined}"
    );
}

// ─── Chained constraints ─────────────────────────────────────────────

#[test]
fn chained_duplicate_minimum_is_planning_error() {
    let code = r#"
spec s
data n: number -> minimum 5 -> minimum 10
rule r: n
"#;
    let mut engine = lemma_engine::Engine::new();
    assert_duplicate_constraint_error(
        &document::plan_all(&mut engine, code)
            .expect_err("expected failure")
            .to_string(),
        "minimum",
    );
}

#[test]
fn chained_duplicate_maximum_is_planning_error() {
    let code = r#"
spec s
data n: number -> maximum 10 -> maximum 5
"#;
    let mut engine = lemma_engine::Engine::new();
    assert_duplicate_constraint_error(
        &document::plan_all(&mut engine, code)
            .expect_err("expected failure")
            .to_string(),
        "maximum",
    );
}

#[test]
fn chained_duplicate_decimals_is_planning_error() {
    let code = r#"
spec s
data n: number -> decimals 2 -> decimals 4
"#;
    let mut engine = lemma_engine::Engine::new();
    assert_duplicate_constraint_error(
        &document::plan_all(&mut engine, code)
            .expect_err("expected failure")
            .to_string(),
        "decimals",
    );
}

#[test]
fn chained_duplicate_suggest_is_planning_error() {
    let code = r#"
spec s
data n: number -> suggest 1 -> suggest 2
"#;
    let mut engine = lemma_engine::Engine::new();
    assert_duplicate_constraint_error(
        &document::plan_all(&mut engine, code)
            .expect_err("expected failure")
            .to_string(),
        "suggest",
    );
}

#[test]
fn parent_minimum_and_maximum_apply_before_child_minimum() {
    let code = r#"
spec s
data y: number -> minimum 5 -> maximum 10
data z: y -> minimum 3
rule r: z
"#;
    let plan = document::load_ok(code).plan("s", "2026").unwrap();
    check_violation(&plan, "z", 4, Requirement::Minimum);
    assert_eq!(plan.evaluate(data! {"z":5}).unwrap()["r"], 5);
    check_violation(&plan, "z", 2, Requirement::Minimum);
    check_violation(&plan, "z", 11, Requirement::Maximum);
}

#[test]
fn child_overrides_inherited_maximum() {
    let code = r#"
spec s
data big_number: number -> minimum 0 -> maximum 1000
data small_number: big_number -> maximum 100
rule r: small_number
"#;
    let plan = document::load_ok(code).plan("s", "2026").unwrap();
    check_violation(&plan, "small_number", 200, Requirement::Maximum);
}

#[test]
fn same_declaration_minimum_greater_than_maximum_is_planning_error() {
    let code = r#"
spec s
data n: number -> minimum 5 -> maximum 4
"#;
    let mut engine = lemma_engine::Engine::new();
    assert_inverted_bounds_error(
        &document::plan_all(&mut engine, code)
            .expect_err("expected failure")
            .to_string(),
        "n",
        "5",
        "4",
    );
}

#[test]
fn child_inherit_minimum_override_maximum_inverted_is_planning_error() {
    let code = r#"
spec s
data y: number -> minimum 5
data z: y -> maximum 4
"#;
    let mut engine = lemma_engine::Engine::new();
    assert_inverted_bounds_error(
        &document::plan_all(&mut engine, code)
            .expect_err("expected failure")
            .to_string(),
        "z",
        "5",
        "4",
    );
}

#[test]
fn child_inherit_maximum_override_minimum_inverted_is_planning_error() {
    let code = r#"
spec s
data y: number -> maximum 10
data z: y -> minimum 11
"#;
    let mut engine = lemma_engine::Engine::new();
    assert_inverted_bounds_error(
        &document::plan_all(&mut engine, code)
            .expect_err("expected failure")
            .to_string(),
        "z",
        "11",
        "10",
    );
}

#[test]
fn child_overrides_both_bounds_to_inverted_pair_is_planning_error() {
    let code = r#"
spec s
data y: number -> minimum 0 -> maximum 100
data z: y -> minimum 8 -> maximum 7
"#;
    let mut engine = lemma_engine::Engine::new();
    assert_inverted_bounds_error(
        &document::plan_all(&mut engine, code)
            .expect_err("expected failure")
            .to_string(),
        "z",
        "8",
        "7",
    );
}

// ─── Named typedef reference ─────────────────────────────────────────

#[test]
fn typedef_reference_resolves() {
    let code = r#"
spec s
data age: number -> minimum 0 -> maximum 150
data person_age: age
rule r: person_age
"#;
    let response = document::load_ok(code)
        .evaluate("s", "2026", data! {"person_age":30})
        .unwrap();
    assert_eq!(response["r"].format(), Some("30"));
}

#[test]
fn typedef_reference_inherits_constraints() {
    let code = r#"
spec s
data age: number -> minimum 0 -> maximum 150
data person_age: age
rule r: person_age
"#;
    let plan = document::load_ok(code).plan("s", "2026").unwrap();
    check_violation(&plan, "person_age", 200, Requirement::Maximum);
}

#[test]
fn typedef_reference_to_unknown_name_is_rejected() {
    let code = r#"
spec s
data x: nonexistent_type
rule r: x
"#;
    let mut engine = lemma_engine::Engine::new();
    let joined = document::plan_all(&mut engine, code)
        .expect_err("expected failure")
        .to_string();
    assert_eq!(
        joined,
        "source-1.lemma:8..32: unknown type nonexistent_type"
    );
}

// UX LANDMINE: `data x: answer` where `answer` is a local rule currently
// surfaces as "Unknown parent … for data definition". Users likely meant a value-copy reference.
#[test]
fn data_referencing_local_rule_name_suggests_reference_syntax() {
    let code = r#"
spec s
rule answer: 42
data x: answer
"#;
    let mut engine = lemma_engine::Engine::new();
    let joined = document::plan_all(&mut engine, code)
        .expect_err("expected failure")
        .to_string();
    assert!(
        joined.contains("answer") && joined.contains("local rule"),
        "error must name parent 'answer' as a local rule, got: {joined}"
    );
}

/// 10^9864 has 32,768 bits, the most of a denominator.
const MAX_FRACTIONAL_DIGITS: usize = 9864;

#[test]
fn number_literal_at_max_fractional_digits_plans() {
    for digits in [28, 29, MAX_FRACTIONAL_DIGITS] {
        let literal = format!("0.{}", fraction_ones(digits));
        let code = format!("spec s\ndata n: {literal}\nrule r: n\n");
        assert_eq!(document::formatted(&code, "s", "r"), literal);
    }
}

#[test]
fn number_literal_over_max_fractional_digits_is_planning_error() {
    let literal = format!("0.{}", fraction_ones(MAX_FRACTIONAL_DIGITS + 1));
    let code = format!("spec s\ndata n: {literal}\nrule r: n\n");
    let error = Engine::new().load(code.as_str()).unwrap_err();
    let lemma_engine::Error::Parse(error) = error else {
        panic!("expected a number parse error")
    };
    assert_eq!(
        error.message(),
        "Invalid number: the number is outside the range of calculations (a numerator and a denominator of at most 32768 bits)"
    );
}

#[test]
fn cross_spec_value_copy_reference_resolves() {
    let code = r#"
spec lib
data money: measure -> unit eur: 1 -> unit usd: 0.84

spec app
uses lib
data price: lib.money
rule r: price
"#;
    let response = document::load_ok(code)
        .evaluate("app", "2026", data! {"price":"100 eur"})
        .unwrap();
    assert_eq!(response["r"].format(), Some("100 eur"));
}

#[test]
fn cross_spec_value_copy_unknown_data_is_rejected() {
    let code = r#"
spec lib
data money: measure -> unit eur: 1

spec app
uses lib
  -> with money: lib.nonexistent
rule r: lib.money
"#;
    let mut engine = lemma_engine::Engine::new();
    let joined = document::plan_all(&mut engine, code)
        .expect_err("expected failure")
        .to_string();
    assert!(
        !joined.is_empty() && (joined.contains("nonexistent") || joined.contains("not found")),
        "unknown data in cross-spec value-copy reference must be rejected, got: {joined}"
    );
}

#[test]
fn cross_spec_value_copy_to_unknown_spec_is_rejected() {
    let code = r#"
spec app
uses dep: nonexistent_spec
  -> with money: 1
rule r: dep.money
"#;
    let mut engine = lemma_engine::Engine::new();
    let joined = document::plan_all(&mut engine, code)
        .expect_err("expected failure")
        .to_string();
    assert!(
        joined.contains("nonexistent_spec"),
        "unknown spec in `uses` must name missing parent, got: {joined}"
    );
}

#[test]
fn qualified_type_with_slashed_opaque_spec_name_resolves() {
    let code = r#"
spec logistics/terms
data incoterm_type: text -> options "FOB", "CIF"

spec logistics/shipping
uses logistics/terms
data incoterm: logistics/terms.incoterm_type
rule label: incoterm
"#;
    let response = document::load_ok(code)
        .evaluate("logistics/shipping", "2026", data! {"incoterm":"FOB"})
        .unwrap();
    assert_eq!(response["label"].format(), Some("FOB"));
}

#[test]
fn uses_bare_terms_does_not_resolve_to_logistics_terms() {
    let code = r#"
spec logistics/terms
data incoterm_type: text

spec logistics/shipping
uses terms
data incoterm: terms.incoterm_type
rule label: incoterm
"#;
    let mut engine = lemma_engine::Engine::new();
    let joined = document::plan_all(&mut engine, code)
        .expect_err("expected failure")
        .to_string();
    assert!(
        joined.contains("terms"),
        "bare `uses terms` must look for spec `terms`, not `logistics/terms`, got: {joined}"
    );
}

#[test]
fn show_exposes_default_help_for_each_primitive() {
    let code = r#"
spec help_defaults
uses lemma std
data flag: boolean
data n: number
data n_band: number range
data label: text
data amount: measure -> unit eur: 1
data band: amount range
data rate: ratio
data rate_band: ratio range
data when: date
data period: date range
data clock: time
data shift: time range
rule use_flag: flag
rule use_n: n
rule use_n_band: n_band
rule use_label: label
rule use_amount: amount
rule use_band: band
rule use_rate: rate
rule use_rate_band: rate_band
rule use_when: when
rule use_period: period
rule use_clock: clock
rule use_shift: shift
"#;
    let plan = document::load_ok(code)
        .plan("help_defaults", "2026")
        .unwrap();
    let expected = [
        ("flag", "Whether this holds (true or false)."),
        ("n", "A dimensionless number."),
        ("n_band", "The lower and upper bound of the number range."),
        ("label", "A text value."),
        ("amount", "A numeric amount in one of this type's units."),
        ("band", "The lower and upper bound of the measure range."),
        (
            "rate",
            "A ratio in one of this type's units (e.g. percent).",
        ),
        ("rate_band", "The lower and upper bound of the ratio range."),
        ("when", "A date, or a date and time with optional timezone."),
        ("period", "The start date and end date of the date range."),
        ("clock", "A time of day, with optional timezone."),
        ("shift", "The start time and end time of the time range."),
    ];
    for (name, help) in expected {
        assert_eq!(plan.help(name), Some(help), "default help for {name}");
    }
}

#[test]
fn extra_item_after_minimum_is_parse_error() {
    let mut engine = lemma_engine::Engine::new();
    let joined = document::error_in(
        &mut engine,
        r#"
spec s
data n: number -> minimum 5 6
rule r: n
"#,
    );
    assert!(
        joined.contains("one value") || joined.contains("comma"),
        "extra item after minimum must be a parse error, got: {joined}"
    );
}

#[test]
fn extra_item_after_help_is_parse_error() {
    let mut engine = lemma_engine::Engine::new();
    let joined = document::error_in(
        &mut engine,
        r#"
spec s
data n: number -> help "a" "b"
rule r: n
"#,
    );
    assert!(
        joined.contains("one value") || joined.contains("comma"),
        "extra item after help must be a parse error, got: {joined}"
    );
}

#[test]
fn extra_item_after_decimals_is_parse_error() {
    let mut engine = lemma_engine::Engine::new();
    let joined = document::error_in(
        &mut engine,
        r#"
spec s
data n: number -> decimals 2 3
rule r: n
"#,
    );
    assert!(
        joined.contains("one value") || joined.contains("comma"),
        "extra item after decimals must be a parse error, got: {joined}"
    );
}
