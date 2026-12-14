include!("support/unavailable.rs");

use lemma_engine::{data, Engine, Value};
#[test]
fn test_employee_contract_comprehensive() {
    let mut engine = Engine::new();

    let base_contract = r#"
spec base_contract
uses lemma std
data min_salary: 30000
data max_salary: 200000
data standard_vacation_days: 20 day
data probation_period: 90 day
data min_age: 18 year
"#;

    let employment_terms = r#"
spec employment_terms
uses lemma std
uses base: base_contract
data salary: 75000
data bonus_percentage: 10%
data start_date: 2024-01-15
data vacation_days: 20 day
data employee_age: 28 year

rule total_compensation: salary + (salary * bonus_percentage)
rule is_salary_valid: salary >= base.min_salary and salary <= base.max_salary
rule vacation_days_ok: vacation_days >= base.standard_vacation_days
rule is_adult: employee_age >= base.min_age
rule probation_end_date: start_date + base.probation_period

rule contract_valid: is_salary_valid and vacation_days_ok and is_adult
    unless not is_adult then veto "Employee must be 18 or older"
"#;

    engine.load(base_contract).unwrap();
    engine.load(employment_terms).unwrap();
    let answer = engine
        .evaluate("employment_terms", "2026", data! {})
        .unwrap();
    assert!(
        answer["total_compensation"]
            .explain()
            .root()
            .unwrap()
            .value()
            .unwrap()
            == rust_decimal::Decimal::from(82500)
    );
    assert!(matches!(
        answer["contract_valid"].value(),
        Some(Value::Boolean(true))
    ));
}

#[test]
fn test_tax_calculation_with_percentages() {
    let mut engine = Engine::new();

    let tax_spec = r#"
spec tax_calculation
data income: 80000
data deductions: 10000
data tax_rate_low: 10%
data tax_rate_mid: 20%
data tax_rate_high: 30%
data bracket_low: 40000
data bracket_mid: 80000

rule taxable_income: income - deductions
rule in_low_bracket: taxable_income <= bracket_low
rule in_mid_bracket: taxable_income > bracket_low and taxable_income <= bracket_mid
rule in_high_bracket: taxable_income > bracket_mid

rule tax_rate: tax_rate_low
  unless in_mid_bracket then tax_rate_mid
  unless in_high_bracket then tax_rate_high

rule tax_amount: taxable_income * tax_rate
rule net_income: income - tax_amount
rule effective_rate: (tax_amount / income) * 100%
"#;

    engine.load(tax_spec).unwrap();
    let answer = engine
        .evaluate("tax_calculation", "2026", data! {})
        .unwrap();
    assert!(
        answer["taxable_income"]
            .explain()
            .root()
            .unwrap()
            .value()
            .unwrap()
            == rust_decimal::Decimal::from(70000)
    );
    assert!(matches!(
        answer["in_mid_bracket"].value(),
        Some(Value::Boolean(true))
    ));
    let Some(Value::Ratio(rate)) = answer["tax_rate"].explain().root().unwrap().value() else {
        panic!("expected a ratio")
    };
    assert!(!rate.is_negative());
    assert_eq!(rate.numerator().limbs, [1]);
    assert_eq!(rate.denominator().limbs, [5]);
}
unavailable! { "Removing or replacing loaded source documents";
#[test]
fn test_cli_data_values_integration() {
    let mut engine = Engine::new();

    let config_spec = r#"
spec dynamic_config
data threshold: number
data multiplier: number
data base_value: 100

rule calculated_value: base_value * multiplier
rule exceeds_threshold: calculated_value > threshold
rule status: "LOW"
  unless exceeds_threshold then "HIGH"
"#;

    engine
        .load([(lemma::SourceType::Volatile, config_spec.to_string())])
        .unwrap();

    let mut data = IndexMap::new();
    data.insert("threshold".to_string(), "500".into());
    data.insert("multiplier".to_string(), "2".into());

    let now = DateTimeValue::now();
    let response = engine
        .evaluate(None, "dynamic_config", Some(&now), data, None, true)
        .unwrap();

    let calculated = response
        .results
        .values()
        .find(|r| r.rule.name == "calculated_value")
        .unwrap();
    assert_eq!(calculated.result().expect("result").to_string(), "200");

    let status = response
        .results
        .values()
        .find(|r| r.rule.name == "status")
        .unwrap();
    assert_eq!(status.result().expect("result").to_string(), "LOW");

    let mut data2 = IndexMap::new();
    data2.insert("threshold".to_string(), "150".into());
    data2.insert("multiplier".to_string(), "2".into());
    let response2 = engine
        .evaluate(None, "dynamic_config", Some(&now), data2, None, true)
        .unwrap();

    let status2 = response2
        .results
        .values()
        .find(|r| r.rule.name == "status")
        .unwrap();
    assert_eq!(status2.result().expect("result").to_string(), "HIGH");

    engine
        .remove(None, "dynamic_config", Some(&now))
        .expect("BUG: dynamic_config loaded in this test");
}
}

unavailable! { "Removing or replacing loaded source documents";
#[test]
fn test_date_arithmetic_comprehensive() {
    let mut engine = Engine::new();

    let timeline_spec = r#"
spec project_timeline
uses lemma std
data project_start: 2024-01-15
data phase1_duration: 30 day
data phase2_duration: 45 day
data phase3_duration: 60 day
data today: 2024-02-15

rule phase1_end: project_start + phase1_duration
rule phase2_end: phase1_end + phase2_duration
rule phase3_end: phase2_end + phase3_duration

rule project_duration: phase1_duration + phase2_duration + phase3_duration
rule elapsed_time: project_start...today as day
rule days_remaining: today...phase3_end as day

rule is_phase1_complete: today > phase1_end
rule is_phase2_complete: today > phase2_end
rule is_on_schedule: elapsed_time <= phase1_duration + phase2_duration
"#;

    engine
        .load([(lemma::SourceType::Volatile, timeline_spec.to_string())])
        .unwrap();

    let now = DateTimeValue::now();
    let response = engine
        .evaluate(
            None,
            "project_timeline",
            Some(&now),
            IndexMap::new(),
            None,
            true,
        )
        .unwrap();

    let phase1_complete = response
        .results
        .values()
        .find(|r| r.rule.name == "is_phase1_complete")
        .unwrap();
    assert_eq!(
        phase1_complete.result().expect("result").to_string(),
        "true"
    );

    let phase2_complete = response
        .results
        .values()
        .find(|r| r.rule.name == "is_phase2_complete")
        .unwrap();
    assert_eq!(
        phase2_complete
            .result
            .as_ref()
            .expect("rule result value")
            .boolean,
        Some(false)
    );

    engine
        .remove(None, "project_timeline", Some(&now))
        .expect("BUG: project_timeline loaded in this test");
}
}

// ============================================================================
// Spec reference field access tests
// ============================================================================

unavailable! { "Formatted rule result strings";
#[test]
fn test_spec_ref_field_access_with_units() {
    let mut engine = Engine::new();

    let base_spec = r#"
spec base
data min_salary: 30000
data max_salary: 200000
"#;

    let child_spec = r#"
spec child
uses base_contract: base
data salary: 75000

rule is_valid: salary >= base_contract.min_salary and salary <= base_contract.max_salary
"#;

    engine
        .load([(lemma::SourceType::Volatile, base_spec.to_string())])
        .unwrap();
    engine
        .load([(lemma::SourceType::Volatile, child_spec.to_string())])
        .unwrap();

    let now = DateTimeValue::now();
    let response = engine
        .evaluate(None, "child", Some(&now), IndexMap::new(), None, true)
        .unwrap();

    let is_valid = response
        .results
        .values()
        .find(|r| r.rule.name == "is_valid")
        .unwrap();
    assert_eq!(
        is_valid.result.as_ref().expect("rule result value").boolean,
        Some(true)
    );
}
}

unavailable! { "Veto status and formatted veto reasons";
#[test]
fn test_spec_ref_field_access_arithmetic() {
    let mut engine = Engine::new();

    let base_spec = r#"
spec base
uses lemma std
data project_start: 2024-01-15
data probation_period: 90 day
"#;

    let child_spec = r#"
spec child
uses lemma std
uses base_contract: base

rule probation_end: base_contract.project_start + base_contract.probation_period
"#;

    engine
        .load([(lemma::SourceType::Volatile, base_spec.to_string())])
        .unwrap();
    engine
        .load([(lemma::SourceType::Volatile, child_spec.to_string())])
        .unwrap();

    let now = DateTimeValue::now();
    let response = engine
        .evaluate(None, "child", Some(&now), IndexMap::new(), None, true)
        .unwrap();

    let probation_end = response
        .results
        .values()
        .find(|r| r.rule.name == "probation_end")
        .unwrap();

    assert!(!probation_end.vetoed);
    let date = probation_end
        .result
        .as_ref()
        .expect("rule result value")
        .date
        .as_ref()
        .expect("date");
    assert_eq!(date.year, 2024);
    assert_eq!(date.month, 4);
    assert_eq!(date.day, 14);
}
}
