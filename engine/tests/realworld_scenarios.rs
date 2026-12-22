#![cfg(feature = "compiler")]

use lemma_engine::{data, Engine};
#[test]
fn scenario_insurance_premium_basic() {
    let mut engine = Engine::new();
    let code = r#"
spec insurance_premium

data age: number -> minimum 18 -> maximum 99
data smoker: boolean
data coverage_amount: number -> minimum 10000 -> maximum 1000000
data pre_existing_condition: boolean

rule base_rate: 0.5%
  unless age >= 30 then 0.8%
  unless age >= 40 then 1.2%
  unless age >= 50 then 1.8%
  unless age >= 60 then 2.5%
  unless age >= 70 then 4.0%

rule smoker_surcharge: 0%
  unless smoker then 50%

rule condition_surcharge: 0%
  unless pre_existing_condition then 25%

rule effective_rate: base_rate + smoker_surcharge + condition_surcharge

rule annual_premium: coverage_amount * effective_rate

rule monthly_premium: annual_premium / 12

rule is_high_risk: age >= 60 and smoker

rule coverage_check: yes
  unless coverage_amount > 500000 and age >= 70
    then veto "Coverage exceeds limit for age group"
"#;
    engine.load(("insurance.lemma", code)).unwrap();
    let resp = engine
        .evaluate(
            "insurance_premium",
            "2026",
            "2026",
            data! {"age":25,"smoker":false,"coverage_amount":100000,"pre_existing_condition":false},
        )
        .unwrap();

    // base_rate = 0.5% (age < 30)
    // effective_rate = 0.5% + 0% + 0% = 0.5%
    // annual = 100000 * 0.5% = 500
    // monthly = 500 / 12 ≈ 41.666...
    assert!(resp["annual_premium"].value().is_some());
    assert!(resp["coverage_check"].value().is_some());

    let display = resp["annual_premium"].format().unwrap();
    assert_eq!(display, "500", "annual premium for young non-smoker");
}

#[test]
fn scenario_insurance_veto_propagation() {
    let mut engine = Engine::new();
    let code = r#"
spec insurance_premium

data age: number -> minimum 18 -> maximum 99
data smoker: boolean
data coverage_amount: number -> minimum 10000 -> maximum 1000000
data pre_existing_condition: boolean

rule base_rate: 0.5%
  unless age >= 30 then 0.8%
  unless age >= 40 then 1.2%
  unless age >= 50 then 1.8%
  unless age >= 60 then 2.5%
  unless age >= 70 then 4.0%

rule smoker_surcharge: 0%
  unless smoker then 50%

rule condition_surcharge: 0%
  unless pre_existing_condition then 25%

rule effective_rate: base_rate + smoker_surcharge + condition_surcharge

rule annual_premium: coverage_amount * effective_rate

rule monthly_premium: annual_premium / 12

rule coverage_check: yes
  unless coverage_amount > 500000 and age >= 70
    then veto "Coverage exceeds limit for age group"
"#;
    engine.load(("insurance.lemma", code)).unwrap();
    let resp = engine
        .evaluate(
            "insurance_premium",
            "2026",
            "2026",
            data! {"age":75,"smoker":false,"coverage_amount":600000,"pre_existing_condition":false},
        )
        .unwrap();

    assert!(
        resp["coverage_check"].value().is_none(),
        "should veto for high coverage + old age"
    );
}

// ===========================================================================
// SCENARIO 2: Compound interest with exponentiation
// Tests: ^ operator, division, mathematical functions
// ===========================================================================

#[test]
fn scenario_compound_interest() {
    let mut engine = Engine::new();
    let code = r#"
spec compound_interest

data principal: number -> minimum 0
data annual_rate: ratio -> minimum 0% -> maximum 100%
data year: number -> minimum 1 -> maximum 50

rule growth_factor: (100% + annual_rate) ^ year

rule future_value: principal * growth_factor

rule total_interest: future_value - principal
"#;
    engine.load(("interest.lemma", code)).unwrap();
    let resp = engine.evaluate("compound_interest","2026","2026", data!{"principal":1000,"annual_rate":lemma_engine::InputValue::Percent(10.into()),"year":3}).unwrap();

    let display = resp["future_value"].format().unwrap();
    assert_eq!(display, "1331", "1000 * 1.1^3 = 1331");
}

// ===========================================================================
// SCENARIO 3: Cross-spec composition with data binding
// Tests: uses, with, qualified references
// ===========================================================================

#[test]
fn scenario_cross_spec_order_composition() {
    let mut engine = Engine::new();
    let code = r#"
spec tax_rates

data rate: 21%

rule effective_tax: rate


spec product_pricing

data base_price: number -> minimum 0
data quantity: number -> minimum 1

rule subtotal: base_price * quantity


spec invoice

uses tax: tax_rates
uses items: product_pricing
  -> with base_price: 50
  -> with quantity: 10

rule net_total: items.subtotal
rule tax_amount: net_total * tax.effective_tax
rule gross_total: net_total + tax_amount
"#;
    engine.load(("invoice.lemma", code)).unwrap();
    let resp = engine
        .evaluate("invoice", "2026", "2026", data! {})
        .unwrap();

    // items.subtotal = 50 * 10 = 500
    // tax = 500 * 21% = 105
    // gross = 500 + 105 = 605
    let display = resp["gross_total"].format().unwrap();
    assert_eq!(display, "605", "50*10 + 21% tax = 605");
}

// ===========================================================================
// SCENARIO 4: Veto as default with exhaustive unless (lookup table)
// Tests: veto default, text comparison, last-wins semantics
// ===========================================================================

#[test]
fn scenario_veto_lookup_table() {
    let mut engine = Engine::new();
    let code = r#"
spec tax_lookup

data country: text
  -> option "NL"
  -> option "BE"
  -> option "DE"
  -> option "FR"
  -> option "US"

rule vat_rate: veto "Unknown country for VAT"
  unless country is "NL" then 21%
  unless country is "BE" then 21%
  unless country is "DE" then 19%
  unless country is "FR" then 20%
  unless country is "US" then 0%

rule has_vat: vat_rate is not veto
"#;
    engine.load(("tax.lemma", code)).unwrap();
    let Err(lemma_engine::Error::Source { at, message }) = engine.plan("tax_lookup") else {
        panic!("expected a planning diagnostic")
    };
    assert_eq!(&code[at.start..at.end], "vat_rate");
    assert_eq!(
        message,
        "state the condition that prevents the value and guard the read with unless"
    );
}

// ===========================================================================
// SCENARIO 5: Percentage of a percentage (ratio arithmetic)
// Tests: ratio * ratio, percentage subtraction from value
// ===========================================================================

#[test]
fn scenario_stacked_discounts() {
    let mut engine = Engine::new();
    let code = r#"
spec stacked_discounts

data price: number -> minimum 0
data member_discount: 10%
data seasonal_discount: 20%
data coupon_discount: 5%

rule after_member: price - member_discount * price
rule after_seasonal: after_member - seasonal_discount * after_member
rule final_price: after_seasonal - coupon_discount * after_seasonal
"#;
    engine.load(("discounts.lemma", code)).unwrap();
    let resp = engine
        .evaluate("stacked_discounts", "2026", "2026", data! {"price":1000})
        .unwrap();
    let display = resp["final_price"].format().unwrap();
    assert_eq!(display, "684", "1000 * 0.9 * 0.8 * 0.95 = 684");
}

// ===========================================================================
// SCENARIO 6: SI units and conversion
// Tests: uses lemma std, unit conversion with `as`, compound units
// ===========================================================================

#[test]
fn scenario_si_unit_conversion() {
    let mut engine = Engine::new();
    let code = r#"
spec logistics
uses lemma std

data package_weight: 2500 gram
data distance: 150 kilometer
data speed: 60 kilometer

rule weight_kg: package_weight as kilogram
rule is_heavy: package_weight > 20 kilogram
rule is_light: package_weight < 1 kilogram
"#;
    engine.load(("logistics.lemma", code)).unwrap();
    let resp = engine
        .evaluate("logistics", "2026", "2026", data! {})
        .unwrap();
    let display = resp["weight_kg"].format().unwrap();
    assert_eq!(display, "2.5 kilogram", "2500g = 2.5kg");

    let heavy = resp["is_heavy"].format().unwrap();
    assert_eq!(heavy, "false", "2.5kg is not > 20kg");

    let light = resp["is_light"].format().unwrap();
    assert_eq!(light, "false", "2.5kg is not < 1kg");
}

// ===========================================================================
// SCENARIO 7: Date ranges and membership
// Tests: date range, `in` operator, span calculation
// ===========================================================================

#[test]
fn scenario_date_range_membership() {
    let mut engine = Engine::new();
    let code = r#"
spec employment
uses lemma std

data hire_date: 2023-03-15
data review_date: 2024-03-15

rule tenure_days: (hire_date...review_date) as day
rule in_first_year: hire_date in 2023-01-01...2024-01-01
rule in_q1_2023: hire_date in 2023-01-01...2023-04-01
"#;
    engine.load(("employment.lemma", code)).unwrap();
    let resp = engine
        .evaluate("employment", "2026", "2026", data! {})
        .unwrap();

    // 2023-03-15 is in Q1 2023 (Jan 1 - Apr 1)
    let in_q1 = resp["in_q1_2023"].format().unwrap();
    assert_eq!(in_q1, "true", "March 15 is in Q1 2023");

    let in_first = resp["in_first_year"].format().unwrap();
    assert_eq!(in_first, "true", "hire_date is in first year");

    // tenure: 2023-03-15 to 2024-03-15 = 366 day (2024 is leap year)
    let tenure = resp["tenure_days"].format().unwrap();
    assert_eq!(tenure, "366 day", "one year including leap day");
}

// ===========================================================================
// SCENARIO 8: Boolean logic combinations
// Tests: and, not, complex boolean expressions in unless
// ===========================================================================

#[test]
fn scenario_boolean_logic() {
    let mut engine = Engine::new();
    let code = r#"
spec access_control

data is_admin: boolean
data is_verified: boolean
data account_age_days: number -> minimum 0
data has_2fa: boolean

rule is_trusted: is_verified and account_age_days >= 30

rule can_post: yes
  unless not is_verified then no
  unless account_age_days < 7 then no

rule can_moderate: no
  unless is_admin then yes
  unless is_trusted and has_2fa then yes

rule access_level: 0
  unless is_verified then 1
  unless is_trusted then 2
  unless is_admin then 3
"#;
    engine.load(("access.lemma", code)).unwrap();
    let resp = engine
        .evaluate(
            "access_control",
            "2026",
            "2026",
            data! {"is_admin":false,"is_verified":true,"account_age_days":60,"has_2fa":true},
        )
        .unwrap();

    let can_mod = resp["can_moderate"].format().unwrap();
    assert_eq!(can_mod, "true", "trusted + 2FA can moderate");

    let level = resp["access_level"].format().unwrap();
    assert_eq!(level, "2", "trusted user gets level 2");
}

// ===========================================================================
// SCENARIO 9: Division by zero → veto
// Tests: runtime veto from impossible arithmetic
// ===========================================================================

#[test]
fn scenario_division_by_zero_vetoes() {
    let mut engine = Engine::new();
    let code = r#"
spec division_test

data numerator: number
data denominator: number

rule division_ratio: numerator / denominator
rule double_ratio: division_ratio * 2
"#;
    engine.load(("division.lemma", code)).unwrap();
    let resp = engine
        .evaluate(
            "division_test",
            "2026",
            "2026",
            data! {"numerator":100,"denominator":0},
        )
        .unwrap();

    assert!(
        resp["division_ratio"].value().is_none(),
        "division by zero should veto"
    );
    assert!(
        resp["double_ratio"].value().is_none(),
        "dependent rule should also veto"
    );
}

// ===========================================================================
// SCENARIO 10: Modulo and floor/ceil/round
// Tests: mathematical operations, integer behavior
// ===========================================================================

#[test]
fn scenario_math_operations() {
    let mut engine = Engine::new();
    let code = r#"
spec math_ops

data value: number

rule remainder: value mod 7
rule rounded: value / 3 -> round
rule floored: value / 3 -> floor
rule ceiled: value / 3 -> ceil
rule absolute: abs(0 - value)
"#;
    engine.load(("math.lemma", code)).unwrap();
    let resp = engine
        .evaluate("math_ops", "2026", "2026", data! {"value":20})
        .unwrap();

    let rem = resp["remainder"].format().unwrap();
    assert_eq!(rem, "6", "20 mod 7 = 6");

    let rounded = resp["rounded"].format().unwrap();
    assert_eq!(rounded, "7", "round(20/3) = round(6.666) = 7");

    let floored = resp["floored"].format().unwrap();
    assert_eq!(floored, "6", "floor(20/3) = 6");

    let ceiled = resp["ceiled"].format().unwrap();
    assert_eq!(ceiled, "7", "ceil(20/3) = 7");

    let abs_val = resp["absolute"].format().unwrap();
    assert_eq!(abs_val, "20", "abs(-20) = 20");
}

// ===========================================================================
// SCENARIO 11: Number ranges with `in`
// Tests: number range type, in operator with number ranges
// ===========================================================================

#[test]
fn scenario_number_range_bands() {
    let mut engine = Engine::new();
    let code = r#"
spec grading

data score: number -> minimum 0 -> maximum 100

rule grade: "F"
  unless score in 60...70 then "D"
  unless score in 70...80 then "C"
  unless score in 80...90 then "B"
  unless score in 90...101 then "A"

rule is_passing: score >= 60
"#;
    engine.load(("grading.lemma", code)).unwrap();
    let resp = engine
        .evaluate("grading", "2026", "2026", data! {"score":85})
        .unwrap();
    let grade = resp["grade"].format().unwrap();
    assert_eq!(grade, "B", "score 85 is in [80,90) = B");

    // Score of 90 should be "A" (90 is inclusive lower bound of 90...101)
    let resp = engine
        .evaluate("grading", "2026", "2026", data! {"score":90})
        .unwrap();
    let grade = resp["grade"].format().unwrap();
    assert_eq!(grade, "A", "score 90 is in [90,101) = A");

    // Score of 59 should be "F" (below all bands)
    let resp = engine
        .evaluate("grading", "2026", "2026", data! {"score":59})
        .unwrap();
    let grade = resp["grade"].format().unwrap();
    assert_eq!(grade, "F", "score 59 is below all bands = F");

    // Boundary: score of 70 is in [70,80) = "C", not "D"
    let resp = engine
        .evaluate("grading", "2026", "2026", data! {"score":70})
        .unwrap();
    let grade = resp["grade"].format().unwrap();
    assert_eq!(grade, "C", "score 70 is at boundary [70,80) = C");
}

// ===========================================================================
// SCENARIO 12: Temporal spec versions
// Tests: effective dates, version resolution
// ===========================================================================

#[test]
fn scenario_temporal_spec_versions() {
    let mut engine = Engine::new();
    let code = r#"
spec vat_rates

data rate: 19%


spec vat_rates 2024-01-01

data rate: 21%


spec invoice_calc

uses vat: vat_rates

data amount: number -> minimum 0

rule tax: amount * vat.rate
rule total: amount + tax
"#;
    engine.load(("temporal.lemma", code)).unwrap();
    for (date, expected) in [("2024-06-15", 210), ("2023-06-15", 190)] {
        let answer = engine
            .evaluate("invoice_calc", date, date, data! {"amount":1000})
            .unwrap();
        assert_eq!(answer["tax"], expected);
    }
}

// ===========================================================================
// SCENARIO 13: Veto `is veto` check (testing without propagation)
// Tests: is veto operator, boolean result from veto check
// ===========================================================================

#[test]
fn scenario_is_veto_check() {
    let mut engine = Engine::new();
    let code = r#"
spec validation

data input_value: number

rule validated: input_value
  unless input_value < 0 then veto "Negative values not allowed"
  unless input_value > 1000 then veto "Value too large"

rule is_valid: validated is not veto
rule is_invalid: validated is veto

rule safe_value: validated
  unless is_invalid then 0
"#;
    engine.load(("validation.lemma", code)).unwrap();
    let Err(lemma_engine::Error::Source { at, message }) = engine.plan("validation") else {
        panic!("expected a planning diagnostic")
    };
    assert_eq!(&code[at.start..at.end], "validated");
    assert_eq!(
        message,
        "state the condition that prevents the value and guard the read with unless"
    );
}

// ===========================================================================
// SCENARIO 14: Percentage arithmetic semantics
// Tests: number ± ratio is rejected; multiplication stays
// ===========================================================================

#[test]
fn scenario_percentage_subtract_rejected() {
    let mut engine = Engine::new();
    let code = r#"
spec percent_ops
data amount: number
rule bad: amount - 10%
"#;
    engine.load(("pct_ops.lemma", code)).unwrap();
    let Err(lemma_engine::Error::Source { at, message }) = engine.plan("percent_ops") else {
        panic!("expected a planning diagnostic")
    };
    assert_eq!(&code[at.start..at.end], "amount - 10%");
    assert_eq!(
        message,
        "Cannot apply '-' to number and ratio. To apply a ratio, scale explicitly with multiplication."
    );
}

#[test]
fn scenario_percentage_multiply() {
    let mut engine = Engine::new();
    let code = r#"
spec percent_ops
data amount: number
rule times_fifty_pct: amount * 50%
"#;
    engine.load(("pct_ops.lemma", code)).unwrap();
    let resp = engine
        .evaluate("percent_ops", "2026", "2026", data! {"amount":200})
        .unwrap();
    let times = resp["times_fifty_pct"].format().unwrap();
    assert_eq!(times, "100", "200 * 50% = 100");
}

// ===========================================================================
// SCENARIO 15: Deep unless chain — last wins verification
// Tests: unless ordering semantics with overlapping conditions
// ===========================================================================

#[test]
fn scenario_unless_last_wins() {
    let mut engine = Engine::new();
    let code = r#"
spec priority_rules

data urgency: number -> minimum 1 -> maximum 10
data is_vip: boolean
data is_internal: boolean

rule priority: "low"
  unless urgency >= 3 then "medium"
  unless urgency >= 5 then "high"
  unless urgency >= 8 then "critical"
  unless is_vip then "critical"
  unless is_internal then "internal"
"#;
    engine.load(("priority.lemma", code)).unwrap();
    let resp = engine
        .evaluate(
            "priority_rules",
            "2026",
            "2026",
            data! {"urgency":9,"is_vip":true,"is_internal":true},
        )
        .unwrap();
    let priority = resp["priority"].format().unwrap();
    assert_eq!(priority, "internal", "last matching clause wins: internal");

    // urgency=9, vip=true, internal=false → last match is "critical" (is_vip)
    let resp = engine
        .evaluate(
            "priority_rules",
            "2026",
            "2026",
            data! {"urgency":9,"is_vip":true,"is_internal":false},
        )
        .unwrap();
    let priority = resp["priority"].format().unwrap();
    assert_eq!(
        priority, "critical",
        "VIP with urgency 9 but not internal = critical"
    );

    // urgency=2, vip=false, internal=false → no unless matches → "low"
    let resp = engine
        .evaluate(
            "priority_rules",
            "2026",
            "2026",
            data! {"urgency":2,"is_vip":false,"is_internal":false},
        )
        .unwrap();
    let priority = resp["priority"].format().unwrap();
    assert_eq!(priority, "low", "nothing matches = low");
}
