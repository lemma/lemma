#![cfg(feature = "compiler")]

#[path = "support/document.rs"]
pub mod document;

#[test]
fn local_fill_literal_rejected_at_parse() {
    assert_eq!(document::load_err(r#"spec s
with x: 42"#),"source-1.lemma:2:1: Standalone `with alias.field: value` is not allowed Use `uses alias: spec -> with field: value`");
}

#[test]
fn local_fill_import_reference_rejected_at_parse() {
    assert_eq!(document::load_err(r#"spec inner
data v: number

spec outer
uses i: inner
with copy: i.v"#),"source-1.lemma:6:1: Standalone `with alias.field: value` is not allowed Use `uses alias: spec -> with field: value`");
}

#[test]
fn binding_reference_copies_cross_spec_target_value() {
    let code = r#"
spec law
data other: number -> suggest 99

spec inner
uses l: law
data slot: number

spec root_spec
uses lic: inner
  -> with slot: lw.other
uses lw: law
rule answer: lic.slot
"#;

    let engine = document::load_ok(code);
    let data = lemma_engine::data! {"lw.other":99};
    let result = engine
        .evaluate("root_spec", "2026", "2026", data)
        .expect("should run");

    assert_eq!(result["answer"], 99);
}

#[test]
fn closed_reference_cycle_is_rejected() {
    let code = r#"
spec inner
data a: number
data b: number

spec outer
uses i: inner
  -> with a: i.b
  -> with b: i.a
"#;
    let cycle = document::planning_cycle(("reference.lemma", code));
    assert_eq!(cycle.data, ["i.a", "i.b"]);
}

#[test]
fn self_referential_binding_reference_is_rejected() {
    let code = r#"
spec inner
data x: number

spec outer
uses i: inner
  -> with x: i.x
"#;
    let cycle = document::planning_cycle(("reference.lemma", code));
    assert_eq!(cycle.data, ["i.x"]);
}

#[test]
fn binding_reference_target_type_incompatible_with_child_declared_type_is_rejected() {
    assert_eq!(
        document::load_err(
            r#"
spec inner
data n: number

spec source_spec
data s: text -> suggest "hello"

spec outer
uses i: inner
  -> with n: src.s
uses src: source_spec
rule r: i.n
"#
        ),
        "source-1.lemma:108..121: binding data type mismatch: expected a number"
    );
}

#[test]
fn rule_target_binding_reference_cycle_through_self_is_rejected() {
    let code = r#"
spec inner
data slot: number

spec outer
uses i: inner
  -> with slot: r
rule r: i.slot
"#;
    let cycle = document::planning_cycle(("reference.lemma", code));
    assert_eq!(cycle.rules, ["r"]);
}

#[test]
fn rule_target_binding_reference_lhs_type_mismatch_is_rejected() {
    assert_eq!(
        document::load_err(
            r#"
spec inner
data v: number

spec source_spec
rule greeting: "hello"

spec outer
uses i: inner
  -> with v: src.greeting
uses src: source_spec
rule r: i.v
"#
        ),
        "source-1.lemma:99..119: binding data type mismatch: expected a number"
    );
}

#[test]
fn reference_value_violating_child_declared_max_is_rejected() {
    let a = document::load_ok(
        r#"
spec inner
data limited: number -> maximum 5

spec source_spec
data v: number -> suggest 10

spec outer
uses i: inner
  -> with limited: src.v
uses src: source_spec
rule r: i.limited
"#,
    )
    .evaluate("outer", "2026", "2026", lemma_engine::data! {"src.v":10})
    .unwrap();
    let v = a["r"].violations();
    assert_eq!(v.len(), 1);
    assert_eq!(v[0].path, "i.limited");
    assert_eq!(v[0].requirement, lemma_engine::Requirement::Maximum);
    assert!(a["r"].value().is_none());
}

#[test]
fn direct_read_of_rule_bound_import_slot_enforces_target_maximum_as_veto() {
    let a = document::load_ok(
        r#"
spec inner
data slot: number -> maximum 100
rule doubled: slot * 2

spec outer
rule big: 150
uses i: inner
  -> with slot: big
rule via_inner: i.doubled
rule direct_read: i.slot
"#,
    )
    .evaluate("outer", "2026", "2026", lemma_engine::data! {})
    .unwrap();
    let v = a["via_inner"].violations();
    assert_eq!(v.len(), 1);
    assert_eq!(v[0].path, "i.slot");
    assert_eq!(v[0].requirement, lemma_engine::Requirement::Maximum);
    assert!(a["via_inner"].value().is_none());
    let v = a["direct_read"].violations();
    assert_eq!(v.len(), 1);
    assert_eq!(v[0].path, "i.slot");
    assert_eq!(v[0].requirement, lemma_engine::Requirement::Maximum);
    assert!(a["direct_read"].value().is_none());
}

#[test]
fn direct_read_of_rule_bound_import_slot_rejects_runtime_override() {
    let code = r#"
spec inner
data slot: number -> maximum 100

spec outer
rule big: 42
uses i: inner
  -> with slot: big
rule direct_read: i.slot
"#;

    let engine = document::load_ok(code);
    let without = engine
        .evaluate("outer", "2026", "2026", lemma_engine::data! {})
        .expect("evaluate");
    assert_eq!(without["direct_read"], 42);

    let data = lemma_engine::data! {"i.slot":50};
    let err = engine
        .evaluate("outer", "2026", "2026", data)
        .err()
        .expect("sealed uses key is a request error");
    assert!(
        matches!(
            err,
            lemma_engine::Error::Input(lemma_engine::runtime::RequestError::Intake)
        ),
        "{err:?}"
    );
}

#[test]
fn local_non_dotted_rhs_stays_definition() {
    let code = r#"
spec s
data age: number -> suggest 30
data person: age
rule r: person
"#;

    let engine = document::load_ok(code);
    let data = lemma_engine::data! {"person":30};
    let result = engine
        .evaluate("s", "2026", "2026", data)
        .expect("evaluates; `person` is typed 'age' and uses supplied value");

    assert_eq!(result["r"], 30);
}

#[test]
fn binding_non_dotted_rhs_resolves_in_enclosing_spec() {
    let code = r#"
spec inner
data slot: number

spec outer
uses i: inner
  -> with slot: src
data src: number -> suggest 123
rule r: i.slot
"#;

    let engine = document::load_ok(code);
    let data = lemma_engine::data! {"src":123};
    let result = engine
        .evaluate("outer", "2026", "2026", data)
        .expect("evaluates");
    assert_eq!(result["r"], 123);
}

#[test]
fn reference_with_its_own_value_keeps_it_when_other_data_is_bound() {
    let code = r#"
spec rates
data base: number

spec shop
uses r: rates
data fee: r.base -> default 7
data discount: number
rule total: fee + discount
"#;

    let engine = document::load_ok(code);
    let data = lemma_engine::data! {"discount":5};
    let result = engine
        .evaluate("shop", "2026", "2026", data)
        .expect("evaluates");
    assert_eq!(result["total"], 12);
}

#[test]
fn a_row_reference_copies_the_target_its_consumer_binds() {
    let code = r#"
spec inner
data slot: number
rule doubled: slot * 2

spec shop
data src: 3
uses i: inner
  -> with slot: src
rule total: i.doubled

spec till
uses bound: shop
  -> with src: 10
uses defaulted: shop
rule bound_total: bound.total
rule defaulted_total: defaulted.total
"#;

    let engine = document::load_ok(code);
    let result = engine
        .evaluate("till", "2026", "2026", lemma_engine::data! {})
        .expect("evaluates");
    assert_eq!(result["bound_total"], 20);
    assert_eq!(result["defaulted_total"], 6);
}

#[test]
fn binding_reference_measure_family_mismatch_is_rejected() {
    assert_eq!(
        document::load_err(
            r#"
spec inner
data money: measure -> unit eur: 1.00
data payment: money

spec source_spec
data temp_unit: measure -> unit celsius: 1.0
data temperature: temp_unit

spec outer
uses i: inner
  -> with payment: src.temperature
uses src: source_spec
rule r: i.payment
"#
        ),
        "source-1.lemma:192..221: binding data type mismatch: expected a compatible measure unit"
    );
}
