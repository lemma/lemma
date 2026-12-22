#![cfg(feature = "compiler")]

use lemma_engine::{data, parsing::DataValue, Engine, Plan};

fn plan(code: &str, spec: &str) -> Plan {
    let mut engine = Engine::new();
    engine.load(code).unwrap();
    engine.plan(spec).unwrap()
}
fn assert_literal(plan: &Plan, name: &str) {
    let entry = plan
        .show("2026")
        .unwrap()
        .declaration
        .data
        .iter()
        .find(|d| d.reference.name == name)
        .unwrap();
    assert!(matches!(
        entry.value,
        DataValue::Definition { value: Some(_), .. }
    ));
}
const PRICING_SPEC: &str = r#"
spec pricing
data base_price: 100
data is_member: false
data quantity: number
rule discount: 0%
  unless quantity >= 10 then 10%
  unless quantity >= 50 then 15%
  unless is_member then 20%
rule discount_amount: base_price * discount
rule discounted_price: base_price - discount_amount
rule vat: discounted_price * 21%
rule total: discounted_price + vat
"#;

#[test]
fn show_includes_prefilled_value_in_live_unless() {
    let plan = plan(PRICING_SPEC, "pricing");
    assert_literal(&plan, "is_member");
    assert_eq!(
        plan.evaluate("2026", "2026", data! {}).unwrap()["is_member"].format(),
        Some("false")
    );
}

#[test]
fn show_includes_overridable_prefilled_value_in_live_unless() {
    let code = r#"
spec t
data base_price: 100
data quantity: number
rule discount: 0%
  unless base_price < 100 then 10%
rule total: quantity
"#;

    let plan = plan(code, "t");
    assert_literal(&plan, "base_price");
    assert_eq!(
        plan.evaluate("2026", "2026", data! {}).unwrap()["base_price"],
        100
    );
    assert_eq!(
        plan.evaluate("2026", "2026", data! {"base_price":90})
            .unwrap()["discount"]
            .format(),
        Some("10%")
    );
}

#[test]
fn show_and_run_omit_flag_when_unless_and_is_statically_false() {
    // Catalog keeps declared data; statically dead unless arms leave needed_by_rules
    // empty and omit the name from missing_data (see show_only_rule_used_data).
    let code = r#"
spec t
data flag: boolean
rule discount: 0%
  unless flag and (1 > 2) then 20%
rule total: 1
"#;

    let plan = plan(code, "t");
    assert!(plan
        .show("2026")
        .unwrap()
        .declaration
        .data
        .iter()
        .any(|d| d.reference.name == "flag"));
    let answer = plan.evaluate("2026", "2026", data! {}).unwrap();
    for rule in ["discount", "total"] {
        assert!(answer[rule].needed().is_empty());
    }
    assert_eq!(answer["discount"].format(), Some("0%"));
}

#[test]
fn prefilled_is_member_bound_not_in_missing_data() {
    let plan = plan(PRICING_SPEC, "pricing");
    assert_literal(&plan, "is_member");
    let answer = plan.evaluate("2026", "2026", data! {"quantity":5}).unwrap();
    assert!(answer["discount"].needed().is_empty());
    assert_eq!(answer["discount"].format(), Some("0%"));
}

#[test]
fn eval_honors_supplied_override_for_unless_arm() {
    let plan = plan(PRICING_SPEC, "pricing");
    assert_literal(&plan, "is_member");
    let answer = plan
        .evaluate("2026", "2026", data! {"quantity":5,"is_member":true})
        .unwrap();
    assert_eq!(answer["discount"].format(), Some("20%"));
}
