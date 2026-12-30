#![cfg(feature = "compiler")]

//! A row key field bound to a rule that itself scans the same list's keys is a cycle.
//! Planning must reject it; a valid acyclic spec must evaluate to the defined value.

use lemma_engine::{data, Engine, Error, Outcome, Plan};

fn plan(code: &str, spec: &str) -> Result<Plan, Error> {
    let mut engine = Engine::new();
    engine.load(code)?;
    engine.plan(spec)
}

fn assert_cycle(code: &str) {
    assert_cycle_in(code, "shop");
}

fn assert_cycle_in(code: &str, spec: &str) {
    let err = plan(code, spec)
        .err()
        .expect("planning accepted a cycle through the key scan");
    assert!(
        matches!(err, Error::Cycle(_)),
        "expected circular dependency error, got: {err}"
    );
}

#[test]
fn key_field_bound_to_rule_counting_keyed_list_is_a_cycle() {
    assert_cycle(
        r#"
spec item
data code: text
data price: number

spec shop
uses item
data items: item list
  -> add code: r, price: 1
rule r: "a"
  unless (items -> key code -> count) > 5 then "b"
"#,
    );
}

#[test]
fn key_field_bound_to_rule_with_keyed_find_is_a_cycle() {
    assert_cycle(
        r#"
spec item
data code: text
data price: number

spec shop
uses item
data items: item list
  -> add code: r, price: 1
rule r: "a"
  unless (items -> key code -> find "b").price > 0 then "b"
"#,
    );
}

#[test]
fn declared_key_field_bound_to_a_rule_reading_the_same_key_is_a_cycle() {
    assert_cycle(
        r#"
spec item
data code: text
data price: number

spec shop
uses item
data items: item list
  -> key code
  -> add code: r, price: 1
rule r: "a"
  unless (items -> find "b").price > 0 then "b"
"#,
    );
}

/// A `find` reads the key of every row, so a rule that fills a key cannot use one.
#[test]
fn a_key_that_reads_a_find_over_its_own_list_is_a_cycle() {
    let error = plan(
        r#"
spec item
data code: text
data price: number

spec shop
uses item
data items: item list
  -> key code
  -> add code: r, price: 1
rule r: "a"
  unless (items -> find "b").price > 0 then "b"
"#,
        "shop",
    )
    .err()
    .expect("a key that reads its own list must fail planning")
    .to_string();
    assert!(
        error.starts_with("source-1.lemma:108..119: Circular dependency (rules: r)"),
        "got: {error}"
    );
}

fn value(code: &str, spec: &str, rule: &str) -> Outcome {
    let answer = plan(code, spec)
        .expect("valid plan")
        .evaluate("2026", "2026", data! {})
        .expect("evaluate");
    let result = answer.get(rule).expect("rule");
    assert!(result.violations().is_empty());
    result
}

/// A key bound to a rule the scan does not depend on is no cycle: the scan forces that
/// rule and the find reads the row it keys.
#[test]
fn key_field_bound_to_another_rule_scans_and_finds() {
    let code = r#"
spec item
data code: text
data price: number

spec shop
uses item
data items: item list
  -> add code: second_code, price: 4
  -> add code: "c", price: 7
rule second_code: "b"
rule found: (items -> key code -> find "b").price
"#;
    assert_eq!(value(code, "shop", "found"), 4);
    let declared = code
        .replace(
            "  -> add code: second_code",
            "  -> key code\n  -> add code: second_code",
        )
        .replace("items -> key code -> find", "items -> find");
    assert_eq!(value(&declared, "shop", "found"), 4);
}

/// A key scan in a row spec's own rule, over rows that spec writes, read from the
/// evaluated spec: the cycle is the row spec's, and planning rejects it there.
#[test]
fn key_scan_in_a_row_spec_rule_is_a_cycle() {
    assert_cycle_in(
        r#"
spec item
data code: text
data price: number

spec catalog
uses item
data items: item list
  -> add code: r, price: 1
rule r: "a"
  unless (items -> key code -> count) > 5 then "b"

spec shop
uses c: catalog
rule label: c.r
"#,
        "shop",
    );
}

/// `top` drops the index `-> key` built, so the find scans the kept rows' keys: a key
/// bound to the finding rule is a cycle.
#[test]
fn find_after_top_scans_keys_and_is_a_cycle() {
    assert_cycle(
        r#"
spec item
data code: text
data price: number

spec shop
uses item
data items: item list
  -> add code: r, price: 1
rule r: "a"
  unless (items -> key code -> top 5 -> find "b").price > 0 then "b"
"#,
    );
}

/// A lookup uses the band and fee. The unused GBP scale may depend on the result.
#[test]
fn find_over_a_declared_key_reads_no_key_field() {
    let code = r#"
spec tier
data gbp_rate: number
data money: measure
  -> unit eur: 1
  -> unit gbp: gbp_rate
data band: money range
data fee: number

spec shop
uses tier
data tiers: tier list
  -> key band
  -> add band: 0 eur...10 eur, fee: 2, gbp_rate: s
  -> add band: 10 eur...20 eur, fee: 3, gbp_rate: s
rule s: (tiers -> find 5 eur).fee
"#;
    let plan = plan(code, "shop").unwrap();
    let answer = plan.evaluate("2026", "2026", data! {}).unwrap();
    assert_eq!(answer["s"], 2);
    assert_eq!(answer.get("tiers.1.gbp_rate").unwrap(), 2);
    assert_eq!(answer.get("tiers.2.gbp_rate").unwrap(), 2);
    assert_eq!(answer.get("tiers.2.fee").unwrap(), 3);
    let supplied = plan
        .evaluate("2026", "2026", data! {"tiers.1.gbp_rate":99})
        .unwrap();
    assert_eq!(supplied.get("tiers.1.gbp_rate").unwrap(), 99);
    assert_eq!(supplied["s"], 2);
    assert_eq!(supplied.get("tiers.2.gbp_rate").unwrap(), 2);
    let eur = |n: i64| lemma_engine::InputValue::Amount(n.into(), "eur".into());
    let replacement = plan
        .evaluate(
            "2026",
            "2026",
            data! {"tiers":[{"band": (eur(0)..eur(10)), "fee": 7, "gbp_rate": 11}]},
        )
        .unwrap();
    assert_eq!(replacement["s"], 7);
    assert_eq!(replacement.get("tiers.1.gbp_rate").unwrap(), 11);
    let empty = plan
        .evaluate(
            "2026",
            "2026",
            data! {"tiers": Vec::<lemma_engine::Data>::new()},
        )
        .unwrap();
    assert_eq!(empty["s"].violations().len(), 1);
    assert_eq!(
        empty["s"].violations()[0].requirement,
        lemma_engine::Requirement::Match
    );
    let overlapping = plan
        .evaluate(
            "2026",
            "2026",
            data! {"tiers":[
                {"band": (eur(0)..eur(10)), "fee": 7},
                {"band": (eur(4)..eur(12)), "fee": 8}
            ]},
        )
        .unwrap();
    assert_eq!(overlapping["s"].violations().len(), 1);
    assert_eq!(
        overlapping["s"].violations()[0].requirement,
        lemma_engine::Requirement::Stated
    );
}

/// A key scan in a used spec's rule over rows the evaluated spec hands it, whose key is
/// bound to an evaluated-spec rule that reads the scanning rule: the cycle closes
/// through the used spec, and planning of the evaluated spec rejects it.
#[test]
fn key_scan_in_a_used_spec_over_handed_rows_is_a_cycle() {
    assert_cycle(
        r#"
spec item
data code: text
data price: number

spec catalog
uses item
data items: item list
rule keyed: items -> key code -> count

spec shop
uses item
data mine: item list
  -> add code: r, price: 1
uses c: catalog
  -> with items: mine
rule r: "a"
  unless c.keyed > 5 then "b"
"#,
    );
}

#[test]
fn a_forwarded_key_scan_keeps_the_callers_numbered_lookup() {
    let code = r#"
spec item
data code: text
data price: number

spec catalog
uses item
data items: item list
rule selected: items -> key code -> find "b"
rule fee: selected.price

spec shop
uses item
data mine: item list
  -> add code: "a", price: 4
  -> add code: second_code, price: 7
uses c: catalog
  -> with items: mine
rule second_code: "b"
rule quoted: c.fee
rule first_price: (mine -> find 1).price
"#;
    let answer = plan(code, "shop")
        .expect("forwarded rows")
        .evaluate("2026", "2026", data! {})
        .expect("shop");
    assert_eq!(answer["quoted"], 7);
    assert_eq!(answer["first_price"], 4);
}

#[test]
fn keyed_projection_keeps_open_inputs_on_the_complete_row() {
    let code = r#"
spec tier
data code: text
data fee: number
data rebate: number
data minimum: number
rule net: fee - rebate

spec shop
uses tier
data tiers: tier list
  -> key code
  -> add code: "gold", fee: 6, minimum: selected
rule selected: (tiers -> find "gold").fee
rule due: (tiers -> first).net
"#;
    let plan = plan(code, "shop").unwrap();
    let open = plan.evaluate("2026", "2026", data! {}).unwrap();
    assert_eq!(open["selected"], 6);
    assert_eq!(open["due"].violations()[0].path, "tiers.1.rebate");
    let supplied = plan
        .evaluate("2026", "2026", data! {"tiers.1.rebate": 2})
        .unwrap();
    assert_eq!(supplied["due"], 4);
    assert_eq!(supplied.get("tiers.1.minimum").unwrap(), 6);
}
