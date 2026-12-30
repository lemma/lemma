#![cfg(feature = "compiler")]

#[path = "support/document.rs"]
pub mod document;
use lemma_engine::{Data, Engine, InputValue};
const UNITS_SPEC: &str = r#"
spec units
uses lemma units
data money: measure
  -> unit eur: 1"#;
const WAREHOUSING_SPEC: &str = r#"
spec warehousing
uses units
uses si: lemma units

data units_per_pallet: number
  -> minimum 1
  -> suggest 1

data storage_duration: si.duration
  -> minimum 0 week
  -> suggest 10 day

data interbranch_transport_per_pallet: units.money
  -> minimum 0 eur
  -> suggest 0 eur

data inbound_handling_per_pallet: units.money
  -> minimum 0 eur
  -> suggest 0 eur

data storage_per_pallet_per_week: units.money
  -> minimum 0 eur
  -> suggest 10 eur

data labeling_per_pallet: units.money
  -> minimum 0 eur
  -> suggest 0 eur

data outbound_handling_per_pallet: units.money
  -> minimum 0 eur
  -> suggest 0 eur

rule storage_cost_per_pallet:
  storage_per_pallet_per_week
  * (storage_duration as week as number -> ceil)

rule total_logistics_per_pallet:
  interbranch_transport_per_pallet
  + inbound_handling_per_pallet
  + storage_cost_per_pallet
  + labeling_per_pallet
  + outbound_handling_per_pallet

rule total_logistics_per_ce:
  total_logistics_per_pallet / units_per_pallet
"#;
const QUOTATION_SPEC: &str = r#"
spec quotation
uses wh: warehousing
rule total: wh.total_logistics_per_ce
"#;
const QUOTATION_MINUTE_SPEC: &str = r#"
spec quotation_minute
uses wh: warehousing
rule via_alias: 5 wh.minute
rule bare: 5 minute
"#;
fn load_specs() -> Engine {
    let mut engine = Engine::new();
    engine.load(UNITS_SPEC).unwrap();
    engine.load(WAREHOUSING_SPEC).unwrap();
    engine
}
fn warehousing_default_inputs(prefix: &str) -> Data {
    let key = |name: &str| {
        if prefix.is_empty() {
            name.to_string()
        } else {
            format!("{prefix}.{name}")
        }
    };
    let mut data = Data::new();
    data.insert(key("units_per_pallet"), 1);
    data.insert(
        key("storage_duration"),
        InputValue::Amount(10.into(), "day".into()),
    );
    data.insert(
        key("interbranch_transport_per_pallet"),
        InputValue::Amount(0.into(), "eur".into()),
    );
    data.insert(
        key("inbound_handling_per_pallet"),
        InputValue::Amount(0.into(), "eur".into()),
    );
    data.insert(
        key("storage_per_pallet_per_week"),
        InputValue::Amount(10.into(), "eur".into()),
    );
    data.insert(
        key("labeling_per_pallet"),
        InputValue::Amount(0.into(), "eur".into()),
    );
    data.insert(
        key("outbound_handling_per_pallet"),
        InputValue::Amount(0.into(), "eur".into()),
    );
    data
}
#[test]
fn warehousing_plans_alone() {
    let plan = load_specs().plan("warehousing").unwrap();
    let a = plan
        .evaluate("2026", "2026", warehousing_default_inputs(""))
        .unwrap();
    assert_eq!(a["storage_cost_per_pallet"].format(), Some("20 eur"));
}

#[test]
fn quotation_evaluates_cross_spec_duration_conversion() {
    let mut engine = load_specs();
    engine.load(QUOTATION_SPEC).unwrap();
    let a = engine
        .evaluate(
            "quotation",
            "2026",
            "2026",
            warehousing_default_inputs("wh"),
        )
        .unwrap();
    assert_eq!(a["total"].format(), Some("20 eur"));
}

#[test]
fn quotation_local_rule_can_use_minutes_via_import_scope() {
    let mut engine = load_specs();
    engine.load(QUOTATION_MINUTE_SPEC).unwrap();
    let a = engine
        .evaluate("quotation_minute", "2026", "2026", Data::new())
        .unwrap();
    assert_eq!(a["via_alias"].format(), Some("5 minute"));
    assert_eq!(a["bare"].format(), Some("5 minute"));
}
