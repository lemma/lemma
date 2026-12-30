#![cfg(feature = "compiler")]

//! `-> options` is a constraint on any type, not a text-only list of strings.
//!
//! Inline literals and a single list-valued rule are the two forms. A value
//! must also satisfy minimum, maximum, precision, and length.

use document::{load_ok, present_paths};
use serde_json::{json, to_value};
#[path = "support/document.rs"]
pub mod document;

use document::{load_err as plan_err, load_ok as assert_plans};
use lemma_engine::{data, Data, InputValue, Requirement};

fn eval_value(code: &str, spec: &str, input: Data) -> String {
    let answer = document::load_ok(code)
        .evaluate(spec, "2026", "2026", input)
        .expect("evaluate");
    answer["picked"]
        .format()
        .expect("expected a value")
        .to_string()
}

fn violation(code: &str, spec: &str, input: Data) -> Requirement {
    let answer = document::load_ok(code)
        .evaluate(spec, "2026", "2026", input)
        .expect("evaluate");
    let mut violations = answer["picked"].violations();
    assert_eq!(violations.len(), 1, "{violations:?}");
    violations.pop().unwrap().requirement
}

fn person() -> &'static str {
    r#"
spec person
data name: text
data score: number
"#
}

#[test]
fn text_member_evaluates_and_outsider_vetoes() {
    let code = r#"
spec menu
data drink: text
  -> options "espresso", "latte"
rule picked:
  drink
"#;
    assert_eq!(
        eval_value(code, "menu", data! {"drink": "espresso"}),
        "espresso"
    );
    assert_eq!(
        violation(code, "menu", data! {"drink": "mocha"}),
        Requirement::Options
    );
}

#[test]
fn text_without_options_accepts_any_string() {
    let code = r#"
spec menu
data drink: text
rule picked:
  drink
"#;
    assert_eq!(eval_value(code, "menu", data! {"drink": "mocha"}), "mocha");
}

#[test]
fn text_option_and_options_both_append() {
    let code = r#"
spec menu
data drink: text
  -> options "espresso", "latte"
  -> option "mocha"
  -> options "a", "b"
rule picked:
  drink
"#;
    assert_eq!(eval_value(code, "menu", data! {"drink": "mocha"}), "mocha");
    assert_eq!(eval_value(code, "menu", data! {"drink": "a"}), "a");
    assert_eq!(
        eval_value(code, "menu", data! {"drink": "espresso"}),
        "espresso"
    );
}

#[test]
fn text_option_longer_than_length_is_planning_error() {
    let err = document::load_err(
        r#"
spec menu
data drink: text
  -> length 1
  -> options "a", "ab"
rule picked:
  drink
"#,
    );
    assert_eq!(
        err.split_once(": ").unwrap().1,
        "option violates the length constraint for drink"
    );
}

#[test]
fn text_length_and_options_both_apply() {
    let code = r#"
spec menu
data drink: text
  -> length 1
  -> options "a", "b"
rule picked:
  drink
"#;
    assert_eq!(eval_value(code, "menu", data! {"drink": "a"}), "a");
    assert_eq!(
        violation(code, "menu", data! {"drink": "ab"}),
        Requirement::Length
    );
    assert_eq!(
        violation(code, "menu", data! {"drink": "c"}),
        Requirement::Options
    );
}

#[test]
fn text_suggest_and_with_must_be_in_options() {
    document::load_ok(
        r#"
spec menu
data drink: text
  -> options "espresso", "latte"
  -> suggest "latte"
rule picked:
  drink
"#,
    );
    let suggest = document::load_err(
        r#"
spec menu
data drink: text
  -> options "espresso", "latte"
  -> suggest "mocha"
rule picked:
  drink
"#,
    );
    assert_eq!(
        suggest.split_once(": ").unwrap().1,
        "suggestion is outside the allowed options for drink"
    );
    document::load_ok(
        r#"
spec menu
data drink: text
  -> options "espresso", "latte"
  -> default "latte"
rule picked:
  drink
"#,
    );
    let committed = document::load_err(
        r#"
spec menu
data drink: text
  -> options "espresso", "latte"
  -> default "mocha"
rule picked:
  drink
"#,
    );
    assert_eq!(
        committed.split_once(": ").unwrap().1,
        "fallback is outside the allowed options for drink"
    );
}

#[test]
fn text_help_plans_beside_options() {
    document::load_ok(
        r#"
spec menu
data drink: text
  -> help "Which drink."
  -> options "espresso", "latte"
rule picked:
  drink
"#,
    );
}

#[test]
fn quoted_text_option_is_not_a_rule_of_the_same_name() {
    let code = r#"
spec menu
data names: text list
  -> add "ada"
rule offered:
  names
data drink: text
  -> options "offered"
rule picked:
  drink
"#;
    assert_eq!(
        eval_value(code, "menu", data! {"drink": "offered"}),
        "offered"
    );
    assert_eq!(
        violation(code, "menu", data! {"drink": "ada"}),
        Requirement::Options
    );
}

// --- number, measure, ratio, date, boolean ---

#[test]
fn number_options_accept_a_member_and_reject_an_outsider() {
    let code = r#"
spec scale
data tier: number
  -> options 1, 2
rule picked:
  tier
"#;
    assert_eq!(eval_value(code, "scale", data! {"tier": 1}), "1");
    assert_eq!(
        violation(code, "scale", data! {"tier": 3}),
        Requirement::Options
    );
}

#[test]
fn number_with_outside_options_is_planning_error() {
    let err = document::load_err(
        r#"
spec scale
data tier: number
  -> options 1, 2
  -> default 3
rule picked:
  tier
"#,
    );
    assert_eq!(
        err.split_once(": ").unwrap().1,
        "fallback is outside the allowed options for tier"
    );
}

#[test]
fn number_option_of_the_wrong_type_is_planning_error() {
    let err = document::load_err(
        r#"
spec scale
data tier: number
  -> options "a"
rule picked:
  tier
"#,
    );
    assert_eq!(
        err.split_once(": ").unwrap().1,
        "Cannot compare number and text."
    );
}

#[test]
fn number_singular_option_appends() {
    let code = r#"
spec scale
data tier: number
  -> options 1, 2
  -> option 3
rule picked:
  tier
"#;
    assert_eq!(eval_value(code, "scale", data! {"tier": 3}), "3");
}

#[test]
fn number_option_below_minimum_is_planning_error() {
    let err = document::load_err(
        r#"
spec scale
data tier: number
  -> minimum 5
  -> options 0, 5, 10
rule picked:
  tier
"#,
    );
    assert_eq!(
        err.split_once(": ").unwrap().1,
        "option violates the minimum constraint"
    );
}

#[test]
fn number_options_respect_minimum_and_maximum() {
    let code = r#"
spec scale
data tier: number
  -> options 5, 10
  -> minimum 5
  -> maximum 10
rule picked:
  tier
"#;
    assert_plans(
        r#"
spec scale
data tier: number
  -> options 5, 10
  -> minimum 5
  -> maximum 10
  -> default 5
rule picked:
  tier
"#,
    );
    let outside = plan_err(
        r#"
spec scale
data tier: number
  -> options 5, 10
  -> minimum 5
  -> maximum 10
  -> default 7
rule picked:
  tier
"#,
    );
    assert_eq!(
        outside.split_once(": ").unwrap().1,
        "fallback is outside the allowed options for tier"
    );
    assert_eq!(eval_value(code, "scale", data! {"tier": 5}), "5");
    assert_eq!(
        violation(code, "scale", data! {"tier": 7}),
        Requirement::Options
    );
    let below = violation(code, "scale", data! {"tier": 4});
    assert_eq!(below, Requirement::Options);
    assert_plans(
        r#"
spec scale
data tier: number
  -> options 5, 10
  -> minimum 5
  -> maximum 10
  -> suggest 10
rule picked:
  tier
"#,
    );
    let suggest = plan_err(
        r#"
spec scale
data tier: number
  -> options 5, 10
  -> minimum 5
  -> maximum 10
  -> suggest 0
rule picked:
  tier
"#,
    );
    assert_eq!(
        suggest.split_once(": ").unwrap().1,
        "suggestion is outside the allowed options for tier"
    );
}

#[test]
fn number_child_minimum_rejects_inherited_option() {
    let err = document::load_err(
        r#"
spec scale
data tier: number
  -> options 5, 10
  -> minimum 0
data tight: tier
  -> minimum 10
  -> default 5
rule picked:
  tight
"#,
    );
    assert_eq!(
        err.split_once(": ").unwrap().1,
        "fallback violates the minimum constraint"
    );
}

#[test]
fn number_child_option_appends_to_the_parent_set() {
    let code = r#"
spec scale
data tier: number
  -> options 5, 10
  -> minimum 0
data tight: tier
  -> option 7
rule picked:
  tight
"#;
    assert_eq!(eval_value(code, "scale", data! {"tight": 10}), "10");
    assert_eq!(eval_value(code, "scale", data! {"tight": 5}), "5");
    assert_eq!(eval_value(code, "scale", data! {"tight": 7}), "7");
    let duplicate = plan_err(
        r#"
spec scale
data tier: number
  -> options 5, 10
  -> minimum 0
data tight: tier
  -> options 10
rule picked:
  tight
"#,
    );
    assert_eq!(
        duplicate.split_once(": ").unwrap().1,
        "duplicate option literal"
    );
}

#[test]
fn measure_options_combine_with_units_and_bounds() {
    let code = r#"
spec price_list
data money: measure
  -> unit eur: 1
  -> unit cent: 0.01
data price: money
  -> options 10 eur, 20 eur
  -> minimum 0 eur
  -> maximum 50 eur
rule picked:
  price
"#;
    assert_plans(
        r#"
spec price_list
data money: measure
  -> unit eur: 1
  -> unit cent: 0.01
data price: money
  -> options 10 eur, 20 eur
  -> minimum 0 eur
  -> maximum 50 eur
  -> default 10 eur
rule picked:
  price
"#,
    );
    let outside = plan_err(
        r#"
spec price_list
data money: measure
  -> unit eur: 1
data price: money
  -> options 10 eur, 20 eur
  -> default 5 eur
rule picked:
  price
"#,
    );
    assert_eq!(
        outside.split_once(": ").unwrap().1,
        "fallback is outside the allowed options for price"
    );
    assert_eq!(
        eval_value(code, "price_list", data! {"price": "10 eur"}),
        "10 eur"
    );
    assert_eq!(
        eval_value(code, "price_list", data! {"price": "1000 cent"}),
        "1000 cent"
    );
    assert_eq!(
        violation(code, "price_list", data! {"price": "11 eur"}),
        Requirement::Options
    );
    assert_eq!(
        violation(code, "price_list", data! {"price": "10.001 eur"}),
        Requirement::Options
    );
    let above = plan_err(
        r#"
spec price_list
data money: measure
  -> unit eur: 1
data price: money
  -> maximum 50 eur
  -> options 60 eur
rule picked:
  price
"#,
    );
    assert_eq!(
        above.split_once(": ").unwrap().1,
        "option violates the maximum constraint"
    );
}

#[test]
fn ratio_options_respect_minimum_and_maximum() {
    let code = r#"
spec rates
data rate: ratio
  -> options 10%, 20%
  -> minimum 0%
  -> maximum 100%
rule picked:
  rate
"#;
    assert_plans(
        r#"
spec rates
data rate: ratio
  -> options 10%, 20%
  -> minimum 0%
  -> maximum 100%
  -> default 10%
rule picked:
  rate
"#,
    );
    let outside = plan_err(
        r#"
spec rates
data rate: ratio
  -> options 10%, 20%
  -> default 15%
rule picked:
  rate
"#,
    );
    assert_eq!(
        outside.split_once(": ").unwrap().1,
        "fallback is outside the allowed options for rate"
    );
    let above = plan_err(
        r#"
spec rates
data rate: ratio
  -> maximum 100%
  -> options 200%
rule picked:
  rate
"#,
    );
    assert_eq!(
        above.split_once(": ").unwrap().1,
        "option violates the maximum constraint"
    );
    assert_eq!(eval_value(code, "rates", data! {"rate": "10%"}), "10%");
}

#[test]
fn date_options_respect_minimum_and_maximum() {
    let code = r#"
spec calendar
data day: date
  -> options 2024-01-01, 2024-06-01
  -> minimum 2024-01-01
  -> maximum 2024-12-31
rule picked:
  day
"#;
    assert_plans(
        r#"
spec calendar
data day: date
  -> options 2024-01-01, 2024-06-01
  -> minimum 2024-01-01
  -> maximum 2024-12-31
  -> default 2024-01-01
rule picked:
  day
"#,
    );
    let outside = plan_err(
        r#"
spec calendar
data day: date
  -> options 2024-01-01, 2024-06-01
  -> default 2024-03-01
rule picked:
  day
"#,
    );
    assert_eq!(
        outside.split_once(": ").unwrap().1,
        "fallback is outside the allowed options for day"
    );
    let before = plan_err(
        r#"
spec calendar
data day: date
  -> minimum 2024-01-01
  -> options 2023-12-31, 2024-01-01
rule picked:
  day
"#,
    );
    assert_eq!(
        before.split_once(": ").unwrap().1,
        "option violates the minimum constraint"
    );
    assert_eq!(
        eval_value(
            code,
            "calendar",
            data! {"day":InputValue::Date("2024-06-01".into())}
        ),
        "2024-06-01"
    );
}

#[test]
fn boolean_options_reject_the_other_value() {
    let code = r#"
spec flags
data open: boolean
  -> options true
rule picked:
  open
"#;
    assert_plans(
        r#"
spec flags
data open: boolean
  -> options true
  -> default true
rule picked:
  open
"#,
    );
    let committed = plan_err(
        r#"
spec flags
data open: boolean
  -> options true
  -> default false
rule picked:
  open
"#,
    );
    assert_eq!(
        committed.split_once(": ").unwrap().1,
        "fallback is outside the allowed options for open"
    );
    assert_eq!(
        violation(code, "flags", data! {"open": false}),
        Requirement::Options
    );
}

// --- specs and lists ---

fn drinks() -> &'static str {
    r#"
spec drink
data name: text
data price: measure
  -> unit eur: 1.00

spec order
uses espresso: drink
  -> with name: "espresso", price: 2.50 eur
uses latte: drink
  -> with name: "latte", price: 3.50 eur
uses mocha: drink
  -> with name: "mocha", price: 4.00 eur
"#
}

#[test]
fn spec_list_options_are_a_planning_error() {
    let imported = document::load_err(format!(
        r#"
{}
spec contest
uses person
data people: person list
  -> option name: "Ben", score: 54
rule picked:
  people -> count
"#,
        person()
    ));
    assert_eq!(
        imported.split_once(": ").unwrap().1,
        "options do not apply to a list of spec instances"
    );
    let nested = document::load_err(
        r#"
spec address
data city: text

spec person
data name: text
uses addr: address

spec contest
uses person
data people: person list
  -> option name: "Ben", addr.city: "Utrecht"
rule picked:
  people -> count
"#,
    );
    assert_eq!(
        nested.split_once(": ").unwrap().1,
        "options do not apply to a list of spec instances"
    );
    let self_list = document::load_err(
        r#"
spec person
data name: text
data score: number
data roster: person list
  -> option name: "Ben", score: 54
rule picked:
  roster -> count
"#,
    );
    assert_eq!(
        self_list.split_once(": ").unwrap().1,
        "options do not apply to a list of spec instances"
    );
    let rule = document::load_err(format!(
        r#"
{}
spec contest
uses person
data menu: person list
  -> add name: "Ben", score: 54
rule offered:
  menu
data people: person list
  -> options offered
rule picked:
  people -> count
"#,
        person()
    ));
    assert_eq!(
        rule.split_once(": ").unwrap().1,
        "options do not apply to a list of spec instances"
    );
    let aliases = document::load_err(format!(
        "{}\nuses drink\ndata rows: drink list\n  -> options espresso, latte\nrule picked:\n  rows -> count\n",
        drinks()
    ));
    assert_eq!(
        aliases.split_once(": ").unwrap().1,
        "options do not apply to a list of spec instances"
    );
    let wrong_spec = document::load_err(
        r#"
spec other
data x: number
spec drink
data name: text
spec order
uses other
uses drink
uses foreign: other
data aliens: other list
  -> add x: 1
rule offered:
  aliens
data rows: drink list
  -> options offered
rule picked:
  rows -> count
"#,
    );
    assert_eq!(
        wrong_spec.split_once(": ").unwrap().1,
        "options do not apply to a list of spec instances"
    );
}

#[test]
fn spec_options_parentheses_are_a_parse_error() {
    let err = document::load_parse_err(&format!(
        r#"
{}
spec contest
uses person
data people: person list
  -> options (name: "Ben", score: 54), (name: "Jack", score: 58)
rule picked:
  people -> count
"#,
        person()
    ));
    document::assert_contains(&err, "value");
}

#[test]
fn spec_list_checks_minimum_and_accepts_help() {
    let code = format!(
        r#"
{}
spec contest
uses person
data people: person list
  -> minimum 1
rule picked:
  people -> count
"#,
        person()
    );
    assert_eq!(
        violation(&code, "contest", Data::new()),
        Requirement::Minimum
    );
    assert_eq!(eval_value(&code, "contest", data! {"people":[{}]}), "1");
    document::load_ok(format!(
        r#"
{}
spec contest
uses person
data people: person list
  -> help "Contestants."
rule picked:
  people -> count
"#,
        person()
    ));
}

#[test]
fn number_list_options_check_each_row() {
    document::load_ok(
        r#"
spec scale
data order: number list
  -> options 1, 2
  -> add 1
rule picked:
  order -> sum
"#,
    );
    document::load_ok(
        r#"
spec scale
data order: number list
  -> options 1, 2
  -> add 1, 2
rule picked:
  order -> sum
"#,
    );
    let one_bad = document::load_err(
        r#"
spec scale
data order: number list
  -> options 1, 2
  -> add 3
rule picked:
  order -> sum
"#,
    );
    assert_eq!(
        one_bad.split_once(": ").unwrap().1,
        "list item is outside the allowed options for order"
    );
    let mixed = document::load_err(
        r#"
spec scale
data order: number list
  -> options 1, 2
  -> add 1, 3
rule picked:
  order -> sum
"#,
    );
    assert_eq!(
        mixed.split_once(": ").unwrap().1,
        "list item is outside the allowed options for order"
    );
}

#[test]
fn named_type_options_apply_to_its_list() {
    assert_plans(
        r#"
spec scale
data tier: number
  -> options 1, 2
  -> minimum 0
  -> maximum 10
data order: tier list
  -> add 1
rule picked:
  order -> sum
"#,
    );
    let err = plan_err(
        r#"
spec scale
data tier: number
  -> options 1, 2
  -> minimum 0
  -> maximum 10
data order: tier list
  -> add 3
rule picked:
  order -> sum
"#,
    );
    assert_eq!(
        err.split_once(": ").unwrap().1,
        "list item is outside the allowed options for order"
    );
    let code = r#"
spec scale
data tier: number
  -> options 1, 2
  -> minimum 0
  -> maximum 10
data order: tier list
rule picked:
  order -> sum
"#;
    assert_eq!(eval_value(code, "scale", data! {"order":[1, 2]}), "3");
    assert_eq!(
        violation(code, "scale", data! {"order":[1, 3]}),
        Requirement::Options
    );
}

#[test]
fn list_element_options_and_bounds_both_apply() {
    assert_plans(
        r#"
spec scale
data tier: number
  -> options 5, 10
  -> minimum 5
  -> maximum 10
data order: tier list
  -> add 5
rule picked:
  order -> sum
"#,
    );
    let below = plan_err(
        r#"
spec scale
data tier: number
  -> options 5, 10
  -> minimum 5
  -> maximum 10
data order: tier list
  -> add 0
rule picked:
  order -> sum
"#,
    );
    assert_eq!(
        below.split_once(": ").unwrap().1,
        "list item is outside the allowed options for order"
    );
    let code = r#"
spec scale
data tier: number
  -> options 5, 10
  -> minimum 5
  -> maximum 10
data order: tier list
rule picked:
  order -> sum
"#;
    assert_eq!(
        violation(code, "scale", data! {"order":[10, 4]}),
        Requirement::Options
    );
}

#[test]
fn measure_list_options_and_minimum() {
    document::load_ok(
        r#"
spec price_list
data money: measure
  -> unit eur: 1
  -> options 10 eur, 20 eur
  -> minimum 0 eur
data order: money list
  -> add 10 eur
rule picked:
  order -> sum
"#,
    );
    let err = document::load_err(
        r#"
spec price_list
data money: measure
  -> unit eur: 1
  -> options 10 eur, 20 eur
  -> minimum 0 eur
data order: money list
  -> add 15 eur
rule picked:
  order -> sum
"#,
    );
    assert_eq!(
        err.split_once(": ").unwrap().1,
        "list item is outside the allowed options for order"
    );
}

#[test]
fn text_key_outside_options_is_planning_error() {
    let err = document::load_err(
        r#"
spec item
data name: text
  -> options "espresso", "latte"
data price: number
spec menu
uses item
data rows: item list
  -> key name
  -> add name: "mocha", price: 1
rule picked:
  rows -> count
"#,
    );
    assert_eq!(
        err.split_once(": ").unwrap().1,
        "literal key is outside the declared options"
    );
}

#[test]
fn number_key_outside_options_is_planning_error() {
    let err = document::load_err(
        r#"
spec rate
data band: number
  -> options 1, 2
data price: number
spec table
uses rate
data rows: rate list
  -> key band
  -> add band: 3, price: 1
rule picked:
  rows -> count
"#,
    );
    assert_eq!(
        err.split_once(": ").unwrap().1,
        "literal key is outside the declared options"
    );
}

#[test]
fn list_help_plans_beside_options() {
    document::load_ok(
        r#"
spec scale
data order: number list
  -> help "Chosen tiers."
  -> options 1, 2
rule picked:
  order -> count
"#,
    );
}

// --- rules ---

#[test]
fn rule_options_use_the_list_from_this_run() {
    let code = r#"
spec scale
data numbers: number list
rule offered:
  numbers
data tier: number
  -> options offered
rule picked:
  tier
"#;
    assert_eq!(
        eval_value(code, "scale", data! {"numbers":[1,2],"tier":1}),
        "1"
    );
    assert_eq!(
        violation(code, "scale", data! {"numbers":[1,2],"tier":3}),
        Requirement::Options
    );
    assert_eq!(
        violation(
            code,
            "scale",
            data! {"numbers": InputValue::List(Vec::new()),"tier":1}
        ),
        Requirement::Options
    );
    assert_eq!(
        violation(code, "scale", data! {"tier":1}),
        Requirement::Options
    );
}

#[test]
fn rule_option_row_still_has_to_meet_minimum() {
    let code = r#"
spec scale
data numbers: number list
rule offered:
  numbers
data tier: number
  -> options offered
  -> minimum 5
  -> maximum 10
rule picked:
  tier
"#;
    let rows = [1, 5];
    assert_eq!(
        eval_value(code, "scale", data! {"numbers": rows, "tier": 5}),
        "5"
    );
    assert_eq!(
        violation(code, "scale", data! {"numbers": rows, "tier": 1}),
        Requirement::Minimum
    );
    assert_eq!(
        violation(code, "scale", data! {"numbers": rows, "tier": 6}),
        Requirement::Options
    );
}

#[test]
fn rule_options_of_the_wrong_shape_are_planning_errors() {
    let scalar = document::load_err(
        r#"
spec scale
rule offered:
  1
data tier: number
  -> options offered
rule picked:
  tier
"#,
    );
    assert_eq!(
        scalar.split_once(": ").unwrap().1,
        "Expected a list operand."
    );
    let other = document::load_err(
        r#"
spec scale
data names: text list
  -> add "a"
rule offered:
  names
data tier: number
  -> options offered
rule picked:
  tier
"#,
    );
    assert_eq!(
        other.split_once(": ").unwrap().1,
        "Cannot compare number and text."
    );
}

#[test]
fn literals_and_a_rule_together_are_a_planning_error() {
    let err = document::load_err(
        r#"
spec scale
data numbers: number list
rule offered:
  numbers
data tier: number
  -> options 1, offered
rule picked:
  tier
"#,
    );
    assert_eq!(
        err.split_once(": ").unwrap().1,
        "options requires either a list rule or literal values"
    );
}

#[test]
fn duplicate_option_literals_are_a_planning_error() {
    let err = document::load_err(
        r#"
spec scale
data tier: number
  -> options 1, 1
rule picked:
  tier
"#,
    );
    assert_eq!(err.split_once(": ").unwrap().1, "duplicate option literal");
}

#[test]
fn bare_option_name_selects_the_list_rule() {
    let code = r#"
spec menu
data names: text list
  -> add "ada"
rule offered:
  names
data drink: text
  -> options offered
rule picked:
  drink
"#;
    assert_eq!(eval_value(code, "menu", data! {"drink":"ada"}), "ada");
    assert_eq!(
        violation(code, "menu", data! {"drink":"offered"}),
        Requirement::Options
    );
}

#[test]
fn rule_options_add_to_literal_options() {
    let code = r#"
spec scale
data numbers: number list
rule offered:
  numbers
data tier: number
  -> options 1, 2
  -> options offered
rule picked:
  tier
"#;
    let numbers = [8, 9];
    assert_eq!(
        eval_value(code, "scale", data! {"numbers": numbers, "tier": 8}),
        "8"
    );
    assert_eq!(
        eval_value(code, "scale", data! {"numbers": numbers, "tier": 1}),
        "1"
    );
    assert_eq!(
        violation(code, "scale", data! {"numbers":[8],"tier":3}),
        Requirement::Options
    );
}

fn evaluate(code: &str, spec: &str, data: Data) -> lemma_engine::Answer {
    load_ok(code).evaluate(spec, "2026", "2026", data).unwrap()
}

fn choices(answer: &lemma_engine::Answer, rule: &str, key: &str) -> serde_json::Value {
    to_value(answer[rule].options(key).expect("input choices")).unwrap()
}

#[test]
fn show_text_options_stay_enum_beside_help() {
    let code = r#"
spec menu
data drink: text
  -> help "Which drink."
  -> options "espresso", "latte"
rule picked:
  drink
"#;
    let plan = load_ok(code).plan("menu").unwrap();
    assert_eq!(
        to_value(plan.options("2026", "drink")).unwrap(),
        json!(["espresso", "latte"])
    );
    assert_eq!(plan.help("2026", "drink"), Some("Which drink."));
}

#[test]
fn show_number_options_publish_the_set_beside_bounds() {
    let code = r#"
spec scale
data tier: number
  -> options 5, 10
  -> minimum 5
  -> maximum 10
rule picked:
  tier
"#;
    let plan = load_ok(code).plan("scale").unwrap();
    assert_eq!(
        to_value(plan.options("2026", "tier")).unwrap(),
        json!(["5", "10"])
    );
    assert_eq!(
        plan.bounds("2026", "tier")
            .unwrap()
            .iter()
            .map(ToString::to_string)
            .collect::<Vec<_>>(),
        ["minimum: 5", "maximum: 10"]
    );
}

#[test]
fn show_measure_options_publish_the_set_beside_units() {
    let code = r#"
spec price_list
data money: measure
  -> unit eur: 1
  -> unit cent: 0.01
data price: money
  -> options 10 eur, 20 eur
rule picked:
  price
"#;
    let plan = load_ok(code).plan("price_list").unwrap();
    assert_eq!(
        to_value(plan.options("2026", "price")).unwrap(),
        json!(["10 eur", "20 eur"])
    );
    assert_eq!(plan.units("2026", "price").unwrap(), ["eur", "cent"]);
    assert!(plan.bounds("2026", "price").unwrap().is_empty());
}

#[test]
fn show_number_list_options_publish_enum_on_items() {
    let code = r#"
spec scale
data order: number list
  -> options 1, 2
rule picked:
  order -> count
"#;
    let plan = load_ok(code).plan("scale").unwrap();
    assert_eq!(
        to_value(plan.options("2026", "order")).unwrap(),
        json!(["1", "2"])
    );
}

#[test]
fn show_rule_options_have_no_enum_and_keep_bounds() {
    let code = r#"
spec scale
data numbers: number list
rule offered:
  numbers
data tier: number
  -> options offered
  -> minimum 5
  -> maximum 10
rule picked:
  tier
"#;
    let plan = load_ok(code).plan("scale").unwrap();
    assert_eq!(to_value(plan.options("2026", "tier")).unwrap(), json!(null));
    assert_eq!(
        plan.bounds("2026", "tier")
            .unwrap()
            .iter()
            .map(ToString::to_string)
            .collect::<Vec<_>>(),
        ["minimum: 5", "maximum: 10"]
    );
}

#[test]
fn missing_data_options_lists_a_static_text_set() {
    let code = r#"
spec menu
data drink: text
  -> options "espresso", "latte"
rule picked:
  drink
"#;
    let a = evaluate(code, "menu", data! {});
    assert_eq!(present_paths(&a, "picked"), ["drink"]);
    assert_eq!(choices(&a, "picked", "drink"), json!(["espresso", "latte"]));
    assert_eq!(
        eval_value(code, "menu", data! {"drink":"espresso"}),
        "espresso"
    );
    assert_eq!(
        violation(code, "menu", data! {"drink":"mocha"}),
        Requirement::Options
    );
}

#[test]
fn missing_input_without_a_set_has_no_missing_data_options_entry() {
    let code = r#"
spec menu
data drink: text
rule picked:
  drink
"#;
    let a = evaluate(code, "menu", data! {});
    assert_eq!(present_paths(&a, "picked"), ["drink"]);
    assert!(a["picked"].options("drink").is_none());
}

#[test]
fn missing_data_options_appends_the_rule_list_after_static_options() {
    let code = r#"
spec scale
data low: number
data high: number
data base: number list
rule offered:
  base -> add low -> add high
data tier: number
  -> options 1, 2
  -> options offered
rule picked:
  tier
"#;

    let a = evaluate(code, "scale", data! {});
    let mut paths = present_paths(&a, "picked");
    paths.sort();
    assert_eq!(paths, ["high", "low", "tier"]);
    assert!(a["picked"].options("tier").is_none());
    for (low, high, expected) in [
        (8, 9, json!(["1", "2", "8", "9"])),
        (1, 8, json!(["1", "2", "8"])),
    ] {
        let a = evaluate(code, "scale", data! {"low":low,"high":high});
        assert_eq!(present_paths(&a, "picked"), ["tier"]);
        assert_eq!(choices(&a, "picked", "tier"), expected);
    }
    assert_eq!(
        eval_value(code, "scale", data! {"low":8,"high":9,"tier":8}),
        "8"
    );
}

#[test]
fn missing_data_options_is_empty_when_the_rule_returns_no_rows() {
    let code = r#"
spec scale
data numbers: number list
rule offered:
  numbers
data tier: number
  -> options offered
rule picked:
  tier
"#;

    let empty = || InputValue::List(vec![]);
    let a = evaluate(code, "scale", data! {"numbers":empty()});
    assert_eq!(present_paths(&a, "picked"), ["tier"]);
    assert_eq!(choices(&a, "picked", "tier"), json!([]));
    assert_eq!(
        violation(code, "scale", data! {"numbers":empty(),"tier":1}),
        Requirement::Options
    );
}

#[test]
fn missing_data_options_is_per_rule() {
    let code = r#"
spec menu
data drink: text
  -> options "espresso", "latte"
rule picked:
  drink
rule other:
  "ok"
"#;
    let a = evaluate(code, "menu", data! {});
    assert_eq!(present_paths(&a, "picked"), ["drink"]);
    assert_eq!(choices(&a, "picked", "drink"), json!(["espresso", "latte"]));
    assert!(a["other"].open().is_empty());
    assert!(a["other"].options("drink").is_none());
}

#[test]
fn spec_list_is_an_empty_list_not_missing_data() {
    let code = &format!(
        r#"
{}
spec contest
uses person
data guests: person list
rule picked:
  (guests -> first).name
"#,
        person()
    );
    let nested = &format!(
        r#"
{}
spec party
uses person
data guests: person list

spec contest
uses party
rule picked:
  (party.guests -> first).name
"#,
        person()
    );

    for src in [code, nested] {
        let a = evaluate(src, "contest", data! {});
        assert_eq!(a["picked"].violations().len(), 1);
        assert_eq!(
            a["picked"].violations()[0].requirement,
            Requirement::ListNotEmpty
        );
        assert!(a["picked"].options("guests").is_none());
    }
    assert_eq!(
        eval_value(
            code,
            "contest",
            data! {"guests":vec![data!{"name":"Ben","score":54}]}
        ),
        "Ben"
    );
}

#[test]
fn show_lists_an_options_rule_input_under_the_reading_rule() {
    let code = r#"
spec trip
data region: number list
rule offered:
  region
data destination: number
  -> option 1
  -> options offered
rule price:
  destination
"#;
    assert_eq!(
        load_ok(code)
            .plan("trip")
            .unwrap()
            .needed_by("2026", "region")
            .unwrap(),
        ["offered", "price"]
    );
}

#[test]
fn missing_data_options_of_a_uses_field_follow_its_options_rule() {
    let code = r#"
spec trip
data region: number list
data extra: number
rule offered:
  region -> add extra
data destination: number
  -> option 1
  -> options offered
rule price:
  destination

spec booking
uses t: trip
rule cost:
  t.price
"#;

    let a = evaluate(code, "booking", data! {"t.region":[2],"t.extra":3});
    assert_eq!(present_paths(&a, "cost"), ["t.destination"]);
    assert_eq!(choices(&a, "cost", "t.destination"), json!(["1", "2", "3"]));
    let a = evaluate(code, "booking", data! {});
    assert_eq!(present_paths(&a, "cost"), ["t.destination", "t.extra"]);
    assert!(a["cost"].options("t.destination").is_none());
}

#[test]
fn imported_options_rule_input_is_needed_by_the_reading_rule() {
    let code = r#"
spec trip
data region: number list
rule offered:
  region
data destination: number
  -> option 1
  -> options offered
rule price:
  destination

spec booking
uses t: trip
rule cost:
  t.price
rule offered:
  7
"#;
    assert_eq!(
        load_ok(code)
            .plan("booking")
            .unwrap()
            .needed_by("2026", "t.region")
            .unwrap(),
        ["cost"]
    );
    let a = evaluate(
        r#"
spec trip
data region: number list
rule offered:
  region
data destination: number
  -> option 1
  -> options offered
rule price:
  destination

spec booking
uses t: trip
rule cost:
  t.price
rule offered:
  cost + 1
"#,
        "booking",
        data! {"t.region":[2,3],"t.destination":3},
    );
    assert_eq!(a["cost"], 3);
    assert_eq!(a["offered"], 4);
}

#[test]
fn missing_data_options_for_a_measure_is_the_source_spelling() {
    let code = r#"
spec price_list
data money: measure
  -> unit eur: 1
data price: money
  -> options 10 eur, 20 eur
rule picked:
  price
"#;
    let a = evaluate(code, "price_list", data! {});
    assert_eq!(present_paths(&a, "picked"), ["price"]);
    assert_eq!(choices(&a, "picked", "price"), json!(["10 eur", "20 eur"]));
    assert_eq!(
        eval_value(code, "price_list", data! {"price":"10 eur"}),
        "10 eur"
    );
}

#[test]
fn missing_data_options_for_a_ratio_is_the_source_spelling() {
    let code = r#"
spec rates
data rate: ratio
  -> options 10%, 20%
rule picked:
  rate
"#;
    let a = evaluate(code, "rates", data! {});
    assert_eq!(present_paths(&a, "picked"), ["rate"]);
    assert_eq!(choices(&a, "picked", "rate"), json!(["10%", "20%"]));
    assert_eq!(eval_value(code, "rates", data! {"rate":"10%"}), "10%");
}

#[test]
fn missing_data_options_for_a_date_is_the_source_spelling() {
    let code = r#"
spec calendar
data day: date
  -> options 2024-01-01, 2024-06-01
rule picked:
  day
"#;
    let a = evaluate(code, "calendar", data! {});
    assert_eq!(present_paths(&a, "picked"), ["day"]);
    assert_eq!(
        choices(&a, "picked", "day"),
        json!(["2024-01-01", "2024-06-01"])
    );
    assert_eq!(
        eval_value(
            code,
            "calendar",
            data! {"day":InputValue::Date("2024-01-01".into())}
        ),
        "2024-01-01"
    );
}

#[test]
fn missing_data_options_for_a_boolean_is_a_boolean() {
    let code = r#"
spec flags
data open: boolean
  -> options true
rule picked:
  open
"#;
    let a = evaluate(code, "flags", data! {});
    assert_eq!(present_paths(&a, "picked"), ["open"]);
    assert_eq!(choices(&a, "picked", "open"), json!([true]));
    assert_eq!(eval_value(code, "flags", data! {"open":true}), "true");
}

#[test]
fn missing_data_options_is_the_same_array_on_every_rule_missing_the_key() {
    let code = r#"
spec menu
data drink: text
  -> options "espresso", "latte"
rule picked:
  drink
rule also:
  drink
"#;
    let a = evaluate(code, "menu", data! {});
    assert_eq!(present_paths(&a, "picked"), ["drink"]);
    assert_eq!(choices(&a, "picked", "drink"), json!(["espresso", "latte"]));
    assert_eq!(choices(&a, "also", "drink"), json!(["espresso", "latte"]));
}

#[test]
fn missing_data_options_of_a_uses_field_do_not_depend_on_other_requested_rules() {
    let code = r#"
spec trip
data region: number list
data extra: number
rule offered:
  region -> add extra
data destination: number
  -> option 1
  -> options offered
rule price:
  destination

spec booking
data go: boolean
uses t: trip
rule cost:
  0
  unless go then t.price
rule direct:
  t.price
"#;

    let engine = load_ok(code);
    let cost = |rules: &[&str]| {
        let answer = engine
            .evaluate(
                "booking",
                "2026",
                "2026",
                data! {"t.region":[2],"t.extra":3},
            )
            .unwrap();
        for &rule in rules {
            let _ = answer[rule].open();
        }
        (
            present_paths(&answer, "cost"),
            answer["cost"].options("t.destination"),
        )
    };
    let alone = cost(&["cost"]);
    assert_eq!(cost(&["cost", "direct"]), alone);
    assert_eq!(cost(&["direct", "cost"]), alone);
}
