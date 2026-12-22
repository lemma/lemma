#![cfg(feature = "compiler")]

#[path = "support/document.rs"]
pub mod document;
use lemma_engine::{data, Engine};
#[test]
fn hunt_compound_rate_times_hours_as_eur() {
    let mut engine = Engine::new();
    let code = r#"
spec as_prec
uses lemma std

data money: measure
  -> unit eur: 1.00

data wage: measure
  -> unit eur_per_hour: eur/hour

data hours_worked: 160 hour
data hourly_rate: wage -> suggest 50 eur_per_hour

rule total_pay: (hourly_rate * hours_worked) as eur
"#;
    engine.load(("as_prec.lemma", code)).unwrap();
    let resp = engine
        .evaluate(
            "as_prec",
            "2026",
            "2026",
            data! {"hourly_rate":lemma_engine::InputValue::Amount(50.into(),"eur_per_hour".into())},
        )
        .unwrap();
    let display = resp["total_pay"].format().unwrap();
    // 50 eur/hour * 160 hour = 8000 eur
    assert_eq!(display, "8000 eur", "50 eur/hour * 160 hour = 8000 eur");
}

// ===========================================================================
// BUG HUNT 1b: `as` binds tighter than `/`
// Docs: `balance / rate as month` means `balance / (rate as month)`.
// That form is a planning error; suggest `(balance / burn_rate) as month`.
// ===========================================================================

#[test]
fn hunt_as_precedence_with_division() {
    let mut engine = Engine::new();
    let code = r#"
spec burn
uses lemma std
data money: measure
  -> unit eur: 1
data rate: measure
  -> unit eur_per_month: eur/month
data balance: 120000 eur
data burn_rate: 10000 eur_per_month
rule runway: balance / burn_rate as month
"#;
    engine.load(("as_div_prec.lemma", code)).unwrap();
    let Err(lemma_engine::Error::Source { at, message }) = engine.plan("burn") else {
        panic!("expected a planning diagnostic")
    };
    assert_eq!(&code[at.start..at.end], "burn_rate as month");
    assert_eq!(message,"Cannot convert 'burn_rate as month': units belong to different measure families with incompatible unit dimensions");
}

#[test]
fn hunt_as_precedence_division_with_parentheses_evaluates() {
    let mut engine = Engine::new();
    let code = r#"
spec burn
uses lemma std
data money: measure
  -> unit eur: 1
data rate: measure
  -> unit eur_per_month: eur/month
data balance: 120000 eur
data burn_rate: 10000 eur_per_month
rule runway: (balance / burn_rate) as month
"#;
    engine.load(("as_div_ok.lemma", code)).unwrap();
    let resp = engine.evaluate("burn", "2026", "2026", data! {}).unwrap();
    let display = resp["runway"].format().unwrap();
    assert_eq!(
        display, "12 month",
        "120000 eur / 10000 eur/month = 12 month"
    );
}

// ===========================================================================
// BUG HUNT 2: Ratio compared to ratio
// 25% > 10% should be true
// ===========================================================================

#[test]
fn hunt_ratio_comparison() {
    let mut engine = Engine::new();
    let code = r#"
spec ratio_cmp

data discount: ratio

rule big_discount: discount > 20%
rule small_discount: discount < 5%
rule exact_ten: discount is 10%
"#;
    engine.load(("ratio_cmp.lemma", code)).unwrap();
    let resp = engine
        .evaluate(
            "ratio_cmp",
            "2026",
            "2026",
            data! {"discount":lemma_engine::InputValue::Percent(25.into())},
        )
        .unwrap();
    assert_eq!(resp["big_discount"].format().unwrap(), "true", "25% > 20%");
    assert_eq!(
        resp["small_discount"].format().unwrap(),
        "false",
        "25% not < 5%"
    );
    assert_eq!(
        resp["exact_ten"].format().unwrap(),
        "false",
        "25% is not 10%"
    );

    let resp = engine
        .evaluate(
            "ratio_cmp",
            "2026",
            "2026",
            data! {"discount":lemma_engine::InputValue::Percent(10.into())},
        )
        .unwrap();
    assert_eq!(resp["exact_ten"].format().unwrap(), "true", "10% is 10%");
}

// ===========================================================================
// BUG HUNT 3: Veto propagation through boolean check
// If rule A vetoes, and rule B says "A and something_else", does B veto or false?
// ===========================================================================

#[test]
fn hunt_veto_in_boolean_expression() {
    let mut engine = Engine::new();
    let code = r#"
spec veto_bool

data value: number
data flag: boolean

rule validated: value
  unless value < 0 then veto "negative"

rule combined: validated > 10 and flag
"#;
    engine.load(("veto_bool.lemma", code)).unwrap();
    let resp = engine
        .evaluate("veto_bool", "2026", "2026", data! {"value":-5,"flag":true})
        .unwrap();
    assert!(resp["validated"].value().is_none(), "negative value vetoes");
    assert!(
        resp["combined"].value().is_none(),
        "veto should propagate through comparison"
    );
}

// ===========================================================================
// BUG HUNT 4: Chained `is veto` on deeply nested veto
// ===========================================================================

#[test]
fn hunt_is_veto_on_transitive_veto() {
    let mut engine = Engine::new();
    let code = r#"
spec deep_veto

data input: number

rule step1: input
  unless input < 0 then veto "bad input"

rule step2: step1 * 2

rule step3: step2 + 1

rule check_step3: step3 is veto
"#;
    engine.load(("deep_veto.lemma", code)).unwrap();
    let Err(lemma_engine::Error::Source { at, message }) = engine.plan("deep_veto") else {
        panic!("expected a planning diagnostic")
    };
    assert_eq!(&code[at.start..at.end], "step3");
    assert_eq!(
        message,
        "state the condition that prevents the value and guard the read with unless"
    );
}

// ===========================================================================
// BUG HUNT 5: Comparison between measure and literal
// 5 kilogram > 3 kilogram (same unit) — should work
// ===========================================================================

#[test]
fn hunt_measure_comparison() {
    let mut engine = Engine::new();
    let code = r#"
spec quantity_cmp
uses lemma std

data weight: std.mass

rule over_five: weight > 5 kilogram
rule under_one: weight < 1 kilogram
rule exactly_three: weight is 3 kilogram
"#;
    engine.load(("quantity_cmp.lemma", code)).unwrap();
    let resp = engine
        .evaluate(
            "quantity_cmp",
            "2026",
            "2026",
            data! {"weight":lemma_engine::InputValue::Amount(3.into(),"kilogram".into())},
        )
        .unwrap();
    assert_eq!(resp["over_five"].format().unwrap(), "false");
    assert_eq!(resp["under_one"].format().unwrap(), "false");
    assert_eq!(resp["exactly_three"].format().unwrap(), "true");

    let resp = engine
        .evaluate(
            "quantity_cmp",
            "2026",
            "2026",
            data! {"weight":lemma_engine::InputValue::Amount(10.into(),"kilogram".into())},
        )
        .unwrap();
    assert_eq!(resp["over_five"].format().unwrap(), "true");
}

// ===========================================================================
// BUG HUNT 6: Money arithmetic with fractional amounts
// Ensure no floating point issues with currency
// ===========================================================================

#[test]
fn hunt_money_precision() {
    let mut engine = Engine::new();
    let code = r#"
spec money_test

data money: measure
  -> unit eur: 1.00

data price: money -> suggest 19.99 eur
data tax_rate: 21%

rule tax_amount: price * tax_rate
rule total: price + tax_amount
rule ten_items: price * 10
"#;
    engine.load(("money.lemma", code)).unwrap();
    let resp = engine
        .evaluate(
            "money_test",
            "2026",
            "2026",
            data! {"price":lemma_engine::InputValue::Amount("19.99".parse().unwrap(),"eur".into())},
        )
        .unwrap();
    let tax = resp["tax_amount"].format().unwrap();
    // 19.99 * 21% = 4.1979. A rule result is not rounded.
    assert_eq!(tax, "4.1979 eur", "19.99 * 21% = 4.1979 eur");

    // 19.99 * 10 = 199.9
    let ten = resp["ten_items"].format().unwrap();
    assert_eq!(ten, "199.9 eur", "19.99 * 10 = 199.9 eur");
}

// ===========================================================================
// BUG HUNT 7: Unless condition referencing a rule that vetoes
// Last-unless-first: `is veto` last wins; reverse order Propagates the veto.
// ===========================================================================

#[test]
fn hunt_unless_condition_with_veto_rule() {
    let mut engine = Engine::new();
    let code = r#"
spec unless_veto_cond

data input: number

rule validated: input
  unless input > 1000 then veto "too large"

rule result: 0
  unless validated > 50 then 100
  unless validated is veto then 0
"#;
    engine.load(("unless_veto.lemma", code)).unwrap();
    let Err(lemma_engine::Error::Source { at, message }) = engine.plan("unless_veto_cond") else {
        panic!("expected a planning diagnostic")
    };
    assert_eq!(&code[at.start..at.end], "validated");
    assert_eq!(
        message,
        "state the condition that prevents the value and guard the read with unless"
    );
}

#[test]
fn hunt_unless_compare_last_propagates_vetoed_condition() {
    let mut engine = Engine::new();
    let code = r#"
spec unless_veto_prop

data input: number

rule validated: input
  unless input > 1000 then veto "too large"

rule result: 0
  unless validated is veto then 0
  unless validated > 50 then 100
"#;
    engine.load(("unless_veto_prop.lemma", code)).unwrap();
    let Err(lemma_engine::Error::Source { at, message }) = engine.plan("unless_veto_prop") else {
        panic!("expected a planning diagnostic")
    };
    assert_eq!(&code[at.start..at.end], "validated");
    assert_eq!(
        message,
        "state the condition that prevents the value and guard the read with unless"
    );
}

// ===========================================================================
// BUG HUNT 8: Operator precedence: multiplication before addition
// rule: a + b * c should be a + (b * c), not (a + b) * c
// ===========================================================================

#[test]
fn hunt_operator_precedence() {
    let mut engine = Engine::new();
    let code = r#"
spec precedence

data a: number
data b: number
data c: number

rule add_then_mult: a + b * c
rule explicit_parens: a + (b * c)
rule mult_first: a * b + c
"#;
    engine.load(("precedence.lemma", code)).unwrap();
    let resp = engine
        .evaluate("precedence", "2026", "2026", data! {"a":2,"b":3,"c":4})
        .unwrap();
    let result = resp["add_then_mult"].format().unwrap();
    assert_eq!(
        result, "14",
        "2 + 3*4 = 14 (multiplication before addition)"
    );

    let explicit = resp["explicit_parens"].format().unwrap();
    assert_eq!(explicit, "14", "2 + (3*4) = 14");

    // mult_first: 2*3 + 4 = 10
    let mult = resp["mult_first"].format().unwrap();
    assert_eq!(mult, "10", "2*3 + 4 = 10");
}

// ===========================================================================
// BUG HUNT 9: Empty string handling in text option
// ===========================================================================

#[test]
fn hunt_text_empty_string() {
    let mut engine = Engine::new();
    let code = r#"
spec empty_text

data label: text
  -> option ""
  -> option "hello"

rule is_empty: label is ""
rule is_hello: label is "hello"
"#;
    engine.load(("empty.lemma", code)).unwrap();
    let resp = engine
        .evaluate("empty_text", "2026", "2026", data! {"label":""})
        .unwrap();
    assert_eq!(resp["is_empty"].format().unwrap(), "true");
    assert_eq!(resp["is_hello"].format().unwrap(), "false");
}

// ===========================================================================
// BUG HUNT 10: Very small decimal precision
// 0.0000001 * 10000000 should = 1
// ===========================================================================

#[test]
fn hunt_small_decimal_precision() {
    let mut engine = Engine::new();
    let code = r#"
spec precision

data tiny: number
data large: number

rule multiplied: tiny * large
rule added: tiny + tiny + tiny + tiny + tiny + tiny + tiny + tiny + tiny + tiny
"#;
    engine.load(("precision.lemma", code)).unwrap();
    let resp = engine.evaluate("precision","2026","2026", data!{"tiny":rust_decimal::Decimal::from_str_exact("0.0000001").unwrap(),"large":10000000}).unwrap();
    assert_eq!(
        resp["multiplied"].format().unwrap(),
        "1",
        "0.0000001 * 10000000 = 1 exactly"
    );

    // 0.0000001 * 10 = 0.000001
    let resp = engine
        .evaluate(
            "precision",
            "2026",
            "2026",
            data! {"tiny":rust_decimal::Decimal::from_str_exact("0.1").unwrap(),"large":3},
        )
        .unwrap();
    // sum = 0.1 * 10 = 1.0 (exact rational arithmetic, no float drift)
    let sum = resp["added"].format().unwrap();
    assert_eq!(sum, "1", "0.1 added 10 times = 1 (exact rational)");
}

// ===========================================================================
// BUG HUNT 11: Self-referential rule name collision
// A rule named same as a data field — which wins?
// ===========================================================================

#[test]
fn hunt_name_collision_data_rule() {
    let mut engine = Engine::new();
    let code = r#"
spec collision

data value: 10

rule value: value * 2
"#;
    let err = document::plan_all(&mut engine, ("collision.lemma", code)).unwrap_err();
    assert_eq!(
        err.to_string(),
        "collision.lemma:33..54: duplicate member value"
    );
}

// ===========================================================================
// BUG HUNT 12: Circular dependency detection
// ===========================================================================

#[test]
fn hunt_circular_dependency() {
    let code = r#"
spec circular

data seed: 1

rule a: b + 1
rule b: a + 1
"#;
    let cycle = document::planning_cycle(("circular.lemma", code));
    assert_eq!(cycle.rules, ["a", "b"]);
}

// ===========================================================================
// BUG HUNT 13: Unless with comparison to measure (mixed units)
// 5 kilogram > 3000 gram — cross-unit comparison
// ===========================================================================

#[test]
fn hunt_cross_unit_comparison_in_unless() {
    let mut engine = Engine::new();
    let code = r#"
spec cross_unit
uses lemma std

data weight: std.mass

rule category: "normal"
  unless weight > 5 kilogram then "heavy"
  unless weight < 100 gram then "tiny"
"#;
    engine.load(("cross_unit.lemma", code)).unwrap();
    let resp = engine
        .evaluate(
            "cross_unit",
            "2026",
            "2026",
            data! {"weight":lemma_engine::InputValue::Amount(3.into(),"kilogram".into())},
        )
        .unwrap();
    assert_eq!(resp["category"].format().unwrap(), "normal");

    // 50 gram < 100 gram → "tiny" (last matching)
    let resp = engine
        .evaluate(
            "cross_unit",
            "2026",
            "2026",
            data! {"weight":lemma_engine::InputValue::Amount(50.into(),"gram".into())},
        )
        .unwrap();
    assert_eq!(resp["category"].format().unwrap(), "tiny");

    // 10 kilogram > 5 kilogram → "heavy"
    // But also 10kg > 100g so "tiny" would NOT match (10kg is NOT < 100g)
    let resp = engine
        .evaluate(
            "cross_unit",
            "2026",
            "2026",
            data! {"weight":lemma_engine::InputValue::Amount(10.into(),"kilogram".into())},
        )
        .unwrap();
    assert_eq!(resp["category"].format().unwrap(), "heavy");
}
