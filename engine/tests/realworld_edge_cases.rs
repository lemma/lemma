#![cfg(feature = "compiler")]

use lemma_engine::{data, Engine};
#[test]
fn edge_large_exponentiation() {
    let mut engine = Engine::new();
    let code = r#"
spec big_math

data base: number
data exponent: number

rule result: base ^ exponent
"#;
    engine.load(("big.lemma", code)).unwrap();
    let resp = engine
        .evaluate("big_math", "2026", "2026", data! {"base":2,"exponent":10})
        .unwrap();
    let display = resp["result"].format().unwrap();
    assert_eq!(display, "1024", "2^10 = 1024");

    // 10^0 = 1
    let resp = engine
        .evaluate("big_math", "2026", "2026", data! {"base":10,"exponent":0})
        .unwrap();
    let display = resp["result"].format().unwrap();
    assert_eq!(display, "1", "10^0 = 1");
}

// ===========================================================================
// EDGE CASE 2: Negative number arithmetic
// ===========================================================================

#[test]
fn edge_negative_arithmetic() {
    let mut engine = Engine::new();
    let code = r#"
spec negatives

data a: number
data b: number

rule added: a + b
rule diff: a - b
rule multiplied: a * b
rule negated: 0 - a
"#;
    engine.load(("neg.lemma", code)).unwrap();
    let resp = engine
        .evaluate("negatives", "2026", "2026", data! {"a":-5,"b":3})
        .unwrap();
    let sum = resp["added"].format().unwrap();
    assert_eq!(sum, "-2", "-5 + 3 = -2");

    let diff = resp["diff"].format().unwrap();
    assert_eq!(diff, "-8", "-5 - 3 = -8");

    let product = resp["multiplied"].format().unwrap();
    assert_eq!(product, "-15", "-5 * 3 = -15");

    let negated = resp["negated"].format().unwrap();
    assert_eq!(negated, "5", "0 - (-5) = 5");
}

// ===========================================================================
// EDGE CASE 3: Deeply nested cross-spec references
// ===========================================================================

#[test]
fn edge_three_level_spec_composition() {
    let mut engine = Engine::new();
    let code = r#"
spec base
data factor: 2

spec middle
uses b: base
rule doubled: b.factor * 3

spec root_spec
uses m: middle
rule final: m.doubled + 1
"#;
    engine.load(("nested.lemma", code)).unwrap();
    let resp = engine
        .evaluate("root_spec", "2026", "2026", data! {})
        .unwrap();
    let display = resp["final"].format().unwrap();
    assert_eq!(display, "7", "2 * 3 + 1 = 7");
}

// ===========================================================================
// EDGE CASE 4: Chained percentage operations (explicit scaling)
// ===========================================================================

#[test]
fn edge_chained_percentage_reduction() {
    let mut engine = Engine::new();
    let code = r#"
spec chain_pct

data amount: 1000

rule half: amount - 50% * amount
rule quarter: half - 50% * half
rule eighth: quarter - 50% * quarter
"#;
    engine.load(("chain.lemma", code)).unwrap();
    let resp = engine
        .evaluate("chain_pct", "2026", "2026", data! {})
        .unwrap();
    assert_eq!(resp["half"].format().unwrap(), "500");
    assert_eq!(resp["quarter"].format().unwrap(), "250");
    assert_eq!(resp["eighth"].format().unwrap(), "125");
}

// ===========================================================================
// EDGE CASE 5: Veto in one unless arm, value in another — last wins
// If veto arm matches AND a later non-veto arm matches, the veto is overridden
// ===========================================================================

#[test]
fn edge_veto_overridden_by_later_clause() {
    let mut engine = Engine::new();
    let code = r#"
spec veto_override

data value: number
data override_flag: boolean

rule result: 0
  unless value > 100 then veto "Too large"
  unless override_flag then 999
"#;
    engine.load(("veto_override.lemma", code)).unwrap();
    let resp = engine
        .evaluate(
            "veto_override",
            "2026",
            "2026",
            data! {"value":200,"override_flag":true},
        )
        .unwrap();
    // Last matching clause wins: override_flag is true → 999
    assert!(
        resp["result"].value().is_some(),
        "later clause should override veto"
    );
    assert_eq!(resp["result"].format().unwrap(), "999");

    // value=200 (triggers veto), override_flag=false (veto is last match)
    let resp = engine
        .evaluate(
            "veto_override",
            "2026",
            "2026",
            data! {"value":200,"override_flag":false},
        )
        .unwrap();
    assert!(
        resp["result"].value().is_none(),
        "veto should win when no later clause matches"
    );
}

// ===========================================================================
// EDGE CASE 6: Zero multiplied by anything
// ===========================================================================

#[test]
fn edge_zero_multiplication() {
    let mut engine = Engine::new();
    let code = r#"
spec zero_mult

data quantity: number
data price: number

rule total: quantity * price
rule zero_check: 0 * price
"#;
    engine.load(("zero.lemma", code)).unwrap();
    let resp = engine
        .evaluate(
            "zero_mult",
            "2026",
            "2026",
            data! {"quantity":0,"price":9999},
        )
        .unwrap();
    assert_eq!(resp["total"].format().unwrap(), "0", "0 * anything = 0");
    assert_eq!(
        resp["zero_check"].format().unwrap(),
        "0",
        "literal 0 * price = 0"
    );
}

// ===========================================================================
// EDGE CASE 7: Text comparison edge cases
// ===========================================================================

#[test]
fn edge_text_comparison() {
    let mut engine = Engine::new();
    let code = r#"
spec text_cmp

data status: text
  -> option "active"
  -> option "inactive"
  -> option "pending"

rule is_active: status is "active"
rule is_not_pending: status is not "pending"
"#;
    engine.load(("text.lemma", code)).unwrap();
    let resp = engine
        .evaluate("text_cmp", "2026", "2026", data! {"status":"active"})
        .unwrap();
    assert_eq!(resp["is_active"].format().unwrap(), "true");
    assert_eq!(resp["is_not_pending"].format().unwrap(), "true");

    let resp = engine
        .evaluate("text_cmp", "2026", "2026", data! {"status":"pending"})
        .unwrap();
    assert_eq!(resp["is_active"].format().unwrap(), "false");
    assert_eq!(resp["is_not_pending"].format().unwrap(), "false");
}

// ===========================================================================
// EDGE CASE 8: Unless with complex boolean AND condition
// ===========================================================================

#[test]
fn edge_unless_complex_and() {
    let mut engine = Engine::new();
    let code = r#"
spec complex_and

data a: boolean
data b: boolean
data c: boolean

rule result: "none"
  unless a and b then "a_and_b"
  unless a and b and c then "all_three"
"#;
    engine.load(("complex.lemma", code)).unwrap();
    let resp = engine
        .evaluate(
            "complex_and",
            "2026",
            "2026",
            data! {"a":true,"b":true,"c":true},
        )
        .unwrap();
    assert_eq!(resp["result"].format().unwrap(), "all_three");

    // a=true, b=true, c=false → only "a_and_b" matches
    let resp = engine
        .evaluate(
            "complex_and",
            "2026",
            "2026",
            data! {"a":true,"b":true,"c":false},
        )
        .unwrap();
    assert_eq!(resp["result"].format().unwrap(), "a_and_b");

    // a=true, b=false, c=true → no unless matches → "none"
    let resp = engine
        .evaluate(
            "complex_and",
            "2026",
            "2026",
            data! {"a":true,"b":false,"c":true},
        )
        .unwrap();
    assert_eq!(resp["result"].format().unwrap(), "none");
}

// ===========================================================================
// EDGE CASE 9: Ratio type with custom constraints — multiply only
// ===========================================================================

#[test]
fn edge_ratio_operations() {
    let mut engine = Engine::new();
    let code = r#"
spec ratio_math

data discount: ratio -> minimum 0% -> maximum 100%
data base: number

rule raw_mult: base * discount
"#;
    engine.load(("ratio.lemma", code)).unwrap();
    let resp = engine
        .evaluate(
            "ratio_math",
            "2026",
            "2026",
            data! {"discount":lemma_engine::InputValue::Percent(25.into()),"base":400},
        )
        .unwrap();
    assert_eq!(resp["raw_mult"].format().unwrap(), "100", "400 * 25% = 100");
}

#[test]
fn edge_ratio_add_subtract_rejected() {
    let mut engine = Engine::new();
    let code = r#"
spec ratio_math
data discount: ratio
data base: number
rule bad: base - discount
"#;
    engine.load(("ratio.lemma", code)).unwrap();
    let Err(lemma_engine::Error::Source(issue)) = engine.plan("ratio_math") else {
        panic!("expected a planning diagnostic")
    };
    let at = issue.source.as_ref().unwrap();
    let message = issue.summary();
    assert_eq!(&code[at.start..at.end], "base - discount");
    assert_eq!(
        message,
        "Cannot apply '-' to number and ratio. To apply a ratio, scale explicitly with multiplication."
    );
}

// ===========================================================================
// EDGE CASE 10: Multiple specs same name different effective dates
// with unpinned import (temporal slicing)
// ===========================================================================

#[test]
fn edge_temporal_before_any_version() {
    let mut engine = Engine::new();
    let code = r#"
spec rates 2024-01-01
data rate: 5%

spec rates 2025-01-01
data rate: 7%

spec calculator 2024-01-01
uses r: rates
data amount: number
rule result: amount * r.rate
"#;
    engine.load(("temporal2.lemma", code)).unwrap();
    for (date, expected) in [("2024-06-01", 50), ("2025-06-01", 70)] {
        let answer = engine
            .evaluate("calculator", date, date, data! {"amount":1000})
            .unwrap();
        assert_eq!(answer["result"], expected);
    }
}

// ===========================================================================
// EDGE CASE 11: sqrt of perfect square
// ===========================================================================

#[test]
fn edge_sqrt_operations() {
    let mut engine = Engine::new();
    let code = r#"
spec sqrt_test

data value: number -> minimum 0

rule root: sqrt(value)
rule root_of_zero: sqrt(0)
rule root_of_one: sqrt(1)
"#;
    engine.load(("sqrt.lemma", code)).unwrap();
    let resp = engine
        .evaluate("sqrt_test", "2026", "2026", data! {"value":144})
        .unwrap();
    assert_eq!(resp["root"].format().unwrap(), "12", "sqrt(144) = 12");
    assert_eq!(resp["root_of_zero"].format().unwrap(), "0", "sqrt(0) = 0");
    assert_eq!(resp["root_of_one"].format().unwrap(), "1", "sqrt(1) = 1");
}

// ===========================================================================
// EDGE CASE 12: Division yielding non-terminating decimal
// 1/3 should display cleanly
// ===========================================================================

#[test]
fn edge_non_terminating_division() {
    let mut engine = Engine::new();
    let code = r#"
spec repeating

data a: number
data b: number

rule third: a / b
"#;
    engine.load(("repeating.lemma", code)).unwrap();
    let resp = engine
        .evaluate("repeating", "2026", "2026", data! {"a":1,"b":3})
        .unwrap();
    // Should display with reasonable precision, not crash or produce infinite string
    let display = resp["third"].format().unwrap();
    assert_eq!(display, "0.3333333333333333333333333333");
    // The exact format depends on engine precision handling
}

// ===========================================================================
// EDGE CASE 13: Multiple unless clauses where NONE match
// ===========================================================================

#[test]
fn edge_no_unless_matches() {
    let mut engine = Engine::new();
    let code = r#"
spec fallthrough

data x: number

rule category: "default"
  unless x > 100 then "high"
  unless x < 0 then "negative"
"#;
    engine.load(("fallthrough.lemma", code)).unwrap();
    let resp = engine
        .evaluate("fallthrough", "2026", "2026", data! {"x":50})
        .unwrap();
    assert_eq!(resp["category"].format().unwrap(), "default");
}

// ===========================================================================
// EDGE CASE 14: Rule referencing another rule that references another rule
// (Deep dependency chain)
// ===========================================================================

#[test]
fn edge_deep_rule_chain() {
    let mut engine = Engine::new();
    let code = r#"
spec chain

data input: number

rule step1: input + 1
rule step2: step1 * 2
rule step3: step2 - 3
rule step4: step3 / 2
rule step5: step4 + 10
"#;
    engine.load(("chain.lemma", code)).unwrap();
    let resp = engine
        .evaluate("chain", "2026", "2026", data! {"input":5})
        .unwrap();
    assert_eq!(
        resp["step5"].format().unwrap(),
        "14.5",
        "(((5+1)*2)-3)/2+10 = 14.5"
    );
}

// ===========================================================================
// EDGE CASE 15: Unit conversion chain: measure -> as unit -> as number
// ===========================================================================

#[test]
fn edge_measure_to_number_conversion() {
    let mut engine = Engine::new();
    let code = r#"
spec unit_strip
uses lemma units

data weight: 5 kilogram

rule kg_value: weight as kilogram as number
rule gram_value: weight as gram as number
"#;
    engine.load(("strip.lemma", code)).unwrap();
    let resp = engine
        .evaluate("unit_strip", "2026", "2026", data! {})
        .unwrap();
    assert_eq!(
        resp["kg_value"].format().unwrap(),
        "5",
        "5kg as kg as number = 5"
    );
    assert_eq!(
        resp["gram_value"].format().unwrap(),
        "5000",
        "5kg as g as number = 5000"
    );
}

// ===========================================================================
// EDGE CASE 16: `not` operator on comparison
// ===========================================================================

#[test]
fn edge_not_operator() {
    let mut engine = Engine::new();
    let code = r#"
spec not_test

data active: boolean
data score: number

rule is_inactive: not active
rule below_threshold: not(score >= 70)
"#;
    engine.load(("not.lemma", code)).unwrap();
    let resp = engine
        .evaluate("not_test", "2026", "2026", data! {"active":true,"score":80})
        .unwrap();
    assert_eq!(
        resp["is_inactive"].format().unwrap(),
        "false",
        "not true = false"
    );
    assert_eq!(
        resp["below_threshold"].format().unwrap(),
        "false",
        "not (80>=70) = false"
    );

    let resp = engine
        .evaluate(
            "not_test",
            "2026",
            "2026",
            data! {"active":false,"score":50},
        )
        .unwrap();
    assert_eq!(
        resp["is_inactive"].format().unwrap(),
        "true",
        "not false = true"
    );
    assert_eq!(
        resp["below_threshold"].format().unwrap(),
        "true",
        "not (50>=70) = true"
    );
}

// ===========================================================================
// EDGE CASE 17: With binding + overriding data from parent
// ===========================================================================

#[test]
fn edge_with_binding_override() {
    let mut engine = Engine::new();
    let code = r#"
spec config
data tax_rate: 10%
data base_price: 100
rule tax_amount: base_price * tax_rate
rule total: base_price + tax_amount

spec custom
uses c: config
  -> with tax_rate: 25%
rule custom_total: c.total
"#;
    engine.load(("with.lemma", code)).unwrap();
    let resp = engine.evaluate("custom", "2026", "2026", data! {}).unwrap();
    // c.total should use overridden tax_rate of 25%
    // tax_amount = 100 * 0.25 = 25, total = 100 + 25 = 125
    assert_eq!(
        resp["custom_total"].format().unwrap(),
        "125",
        "with override: 100 + 100*25% = 125"
    );
}
