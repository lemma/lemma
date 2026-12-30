#![cfg(feature = "compiler")]

use lemma_engine::{data, Engine, Value};
#[test]
fn test_employee_contract_comprehensive() {
    let mut engine = Engine::new();

    let base_contract = r#"
spec base_contract
uses lemma units
data min_salary: 30000
data max_salary: 200000
data standard_vacation_days: 20 day
data probation_period: 90 day
data min_age: 18 year
"#;

    let employment_terms = r#"
spec employment_terms
uses lemma units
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
        .evaluate("employment_terms", "2026", "2026", data! {})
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
        .evaluate("tax_calculation", "2026", "2026", data! {})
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

    engine.load(("dynamic_config.lemma", config_spec)).unwrap();
    for (threshold, status) in [(500, "LOW"), (150, "HIGH")] {
        let a = engine
            .evaluate(
                "dynamic_config",
                "2026",
                "2026",
                data! {"threshold":threshold,"multiplier":2},
            )
            .unwrap();
        assert_eq!(a["calculated_value"], 200);
        assert!(matches!(a["status"].value(),Some(Value::Text(s)) if s==status));
    }
    engine.remove("dynamic_config.lemma").unwrap();
    assert!(engine.specs().next().is_none());
}

#[test]
fn test_date_arithmetic_comprehensive() {
    let mut engine = Engine::new();

    let timeline_spec = r#"
spec project_timeline
uses lemma units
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
        .load(("project_timeline.lemma", timeline_spec))
        .unwrap();
    let a = engine
        .evaluate("project_timeline", "2026", "2026", data! {})
        .unwrap();
    assert_eq!(a["is_phase1_complete"].format(), Some("true"));
    assert!(matches!(
        a["is_phase2_complete"].value(),
        Some(Value::Boolean(false))
    ));
    engine.remove("project_timeline.lemma").unwrap();
    assert!(engine.specs().next().is_none());
}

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

    engine.load(("base.lemma", base_spec)).unwrap();
    engine.load(("child.lemma", child_spec)).unwrap();
    let a = engine.evaluate("child", "2026", "2026", data! {}).unwrap();
    assert!(matches!(a["is_valid"].value(), Some(Value::Boolean(true))));
}

#[test]
fn test_spec_ref_field_access_arithmetic() {
    let mut engine = Engine::new();

    let base_spec = r#"
spec base
uses lemma units
data project_start: 2024-01-15
data probation_period: 90 day
"#;

    let child_spec = r#"
spec child
uses lemma units
uses base_contract: base

rule probation_end: base_contract.project_start + base_contract.probation_period
"#;

    engine.load(("base.lemma", base_spec)).unwrap();
    engine.load(("child.lemma", child_spec)).unwrap();
    let a = engine.evaluate("child", "2026", "2026", data! {}).unwrap();
    assert_eq!(a["probation_end"].format(), Some("2024-04-14"));
}
