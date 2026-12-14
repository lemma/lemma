//! A row key field bound to a rule that itself scans the same list's keys is a cycle.
//! Planning must reject it; a valid acyclic spec must evaluate to the defined value.

use lemma::{DateTimeValue, Engine, SourceType};

fn load(code: &str) -> Result<Engine, String> {
    let mut engine = Engine::new();
    match engine.load([(SourceType::Volatile, code.to_string())]) {
        Ok(()) => Ok(engine),
        Err(errs) => Err(errs
            .iter()
            .map(|e| e.to_string())
            .collect::<Vec<_>>()
            .join("\n")),
    }
}

fn assert_cycle(code: &str) {
    assert_cycle_in(code, "shop");
}

fn assert_cycle_in(code: &str, spec: &str) {
    match load(code) {
        Err(msg) => assert!(
            msg.contains("Circular dependency"),
            "expected circular dependency error, got: {msg}"
        ),
        Ok(engine) => {
            let response = engine
                .evaluate(
                    None,
                    spec,
                    Some(&DateTimeValue::now()),
                    Default::default(),
                    None,
                    false,
                )
                .expect("evaluate");
            panic!(
                "planning accepted a cycle through the key scan; results: {:?}",
                response
                    .results
                    .iter()
                    .map(|(k, v)| (k.clone(), v.vetoed, v.veto_reason.clone()))
                    .collect::<Vec<_>>()
            );
        }
    }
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
  -> with code: r, price: 1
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
  -> with code: r, price: 1
rule r: "a"
  unless (items -> key code -> find "b").price > 0 then "b"
"#,
    );
}

/// A declared `-> key` closes the path: key fields must be written as literal values.
#[test]
fn declared_key_field_bound_to_rule_is_rejected_as_non_literal_key() {
    let msg = load(
        r#"
spec item
data code: text
data price: number

spec shop
uses item
data items: item list
  -> key code
  -> with code: r, price: 1
rule r: "a"
  unless (items -> find "b").price > 0 then "b"
"#,
    )
    .err()
    .expect("declared key bound to a rule must fail planning");
    assert!(
        msg.contains("key values must be written as values"),
        "got: {msg}"
    );
}

/// The value of rule `rule` of `spec` with no data, which must not veto.
fn value(code: &str, spec: &str, rule: &str) -> String {
    let engine = load(code).unwrap_or_else(|msg| panic!("planning rejected a valid spec: {msg}"));
    let response = engine
        .evaluate(
            None,
            spec,
            Some(&DateTimeValue::now()),
            Default::default(),
            None,
            false,
        )
        .expect("evaluate");
    let result = &response.results[rule];
    assert!(!result.vetoed, "{rule} vetoed: {:?}", result.veto_reason);
    result.result().expect("a value").to_string()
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
  -> with code: second_code, price: 4
  -> with code: "c", price: 7
rule second_code: "b"
rule found: (items -> key code -> find "b").price
"#;
    assert_eq!(value(code, "shop", "found"), "4");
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
  -> with code: r, price: 1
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
  -> with code: r, price: 1
rule r: "a"
  unless (items -> key code -> top 5 -> find "b").price > 0 then "b"
"#,
    );
}

/// A find over a list with a declared key probes the store's index and reads no key
/// field, so a key whose unit scale is bound to the finding rule is no cycle.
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
  -> with band: 0 eur...10 eur, fee: 2, gbp_rate: s
  -> with band: 10 eur...20 eur, fee: 3, gbp_rate: s
rule s: (tiers -> find 5 eur).fee
"#;
    assert_eq!(value(code, "shop", "s"), "2");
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
  -> with code: r, price: 1
uses c: catalog
  -> with items: mine
rule r: "a"
  unless c.keyed > 5 then "b"
"#,
    );
}
