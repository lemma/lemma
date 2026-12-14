#[path = "support/document.rs"]
pub mod document;
include!("support/unavailable.rs");

unavailable! { fixtures;
use indexmap::IndexMap;
/// Integration tests for `with` bindings (import-path LHS) and local-with rejection.
use lemma::DateTimeValue;
use lemma::Engine;

fn rule_value(result: &lemma::Response, rule_name: &str) -> String {
    let rr = result
        .results
        .get(rule_name)
        .unwrap_or_else(|| panic!("rule '{}' not found", rule_name));
    if rr.vetoed {
        return format!("VETO({})", rr.veto_reason.as_deref().unwrap_or("Vetoed"));
    }
    rr.result().expect("result").to_string()
}

fn load_err_joined(engine_res: Result<(), lemma::Errors>) -> String {
    let err = engine_res.expect_err("expected load to fail");
    err.iter()
        .map(|e| e.to_string())
        .collect::<Vec<_>>()
        .join("\n")
}
}
unavailable! { "Document loading with aggregate planning diagnostics";
#[test]
fn local_fill_literal_rejected_at_parse() {
    let mut engine = Engine::new();
    let joined = load_err_joined(
        engine.load([(
            lemma::SourceType::Path(std::sync::Arc::new(std::path::PathBuf::from(
                "reference.lemma",
            ))),
            r#"spec s
with x: 42"#
                .to_string(),
        )]),
    );
    assert!(
        joined.contains("Standalone") || joined.contains("uses"),
        "local with must be rejected at parse, got: {joined}"
    );
}
}

unavailable! { "Document loading with aggregate planning diagnostics";
#[test]
fn local_fill_import_reference_rejected_at_parse() {
    let mut engine = Engine::new();
    let joined = load_err_joined(
        engine.load([(
            lemma::SourceType::Path(std::sync::Arc::new(std::path::PathBuf::from(
                "reference.lemma",
            ))),
            r#"spec inner
data v: number

spec outer
uses i: inner
with copy: i.v"#
                .to_string(),
        )]),
    );
    assert!(
        joined.contains("Standalone") || joined.contains("uses"),
        "local with must be rejected at parse, got: {joined}"
    );
}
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
        .evaluate("root_spec", "2026", data)
        .expect("should run");

    assert_eq!(result["answer"], 99);
}

unavailable! { "Document loading with aggregate planning diagnostics";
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

    let mut engine = Engine::new();
    let joined = load_err_joined(engine.load([(
        lemma::SourceType::Path(std::sync::Arc::new(std::path::PathBuf::from(
            "reference.lemma",
        ))),
        code.to_string(),
    )]));

    assert!(
        joined.contains("Circular data reference"),
        "closed reference cycle must be reported as a circular data reference, got: {joined}"
    );
}
}

unavailable! { "Document loading with aggregate planning diagnostics";
#[test]
fn self_referential_binding_reference_is_rejected() {
    let code = r#"
spec inner
data x: number

spec outer
uses i: inner
  -> with x: i.x
"#;

    let mut engine = Engine::new();
    let joined = load_err_joined(engine.load([(
        lemma::SourceType::Path(std::sync::Arc::new(std::path::PathBuf::from(
            "reference.lemma",
        ))),
        code.to_string(),
    )]));

    assert!(
        joined.contains("Circular data reference"),
        "self-referential binding reference must be reported as a circular data reference, got: {joined}"
    );
}
}

unavailable! { "Document loading with aggregate planning diagnostics";
#[test]
fn binding_reference_target_type_incompatible_with_child_declared_type_is_rejected() {
    let code = r#"
spec inner
data n: number

spec source_spec
data s: text -> suggest "hello"

spec outer
uses i: inner
  -> with n: src.s
uses src: source_spec
rule r: i.n
"#;

    let mut engine = Engine::new();
    let joined = load_err_joined(engine.load([(
        lemma::SourceType::Path(std::sync::Arc::new(std::path::PathBuf::from(
            "reference.lemma",
        ))),
        code.to_string(),
    )]));

    assert!(
        joined.contains("type mismatch"),
        "binding reference with target of a different base kind must be rejected, got: {joined}"
    );
}
}

unavailable! { "Document loading with aggregate planning diagnostics";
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

    let mut engine = Engine::new();
    let joined = load_err_joined(engine.load([(
        lemma::SourceType::Path(std::sync::Arc::new(std::path::PathBuf::from(
            "reference.lemma",
        ))),
        code.to_string(),
    )]));

    assert!(
        joined.to_lowercase().contains("circular") || joined.to_lowercase().contains("cycle"),
        "rule-target binding forming a cycle must be rejected, got: {joined}"
    );
}
}

unavailable! { "Document loading with aggregate planning diagnostics";
#[test]
fn rule_target_binding_reference_lhs_type_mismatch_is_rejected() {
    let code = r#"
spec inner
data v: number

spec source_spec
rule greeting: "hello"

spec outer
uses i: inner
  -> with v: src.greeting
uses src: source_spec
rule r: i.v
"#;

    let mut engine = Engine::new();
    let joined = load_err_joined(engine.load([(
        lemma::SourceType::Path(std::sync::Arc::new(std::path::PathBuf::from(
            "reference.lemma",
        ))),
        code.to_string(),
    )]));

    assert!(
        joined.contains("type mismatch"),
        "rule-target binding with type kind mismatch must be rejected, got: {joined}"
    );
}
}

unavailable! { "Veto status and formatted veto reasons";
#[test]
fn reference_value_violating_child_declared_max_is_rejected() {
    let code = r#"
spec inner
data limited: number -> maximum 5

spec source_spec
data v: number -> suggest 10

spec outer
uses i: inner
  -> with limited: src.v
uses src: source_spec
rule r: i.limited
"#;

    let mut engine = Engine::new();
    engine
        .load([(
            lemma::SourceType::Path(std::sync::Arc::new(std::path::PathBuf::from(
                "reference.lemma",
            ))),
            code.to_string(),
        )])
        .expect("plan must succeed; constraint failure is a runtime veto");

    let now = DateTimeValue::now();
    let mut data = IndexMap::new();
    data.insert("src.v".to_string(), "10".into());
    let resp = engine
        .evaluate(None, "outer", Some(&now), data, None, false)
        .expect("evaluate must complete with veto, not Error");
    let rr = resp.results.get("r").expect("rule 'r'");
    assert!(
        rr.vetoed,
        "expected max-constraint veto; got {:?}",
        rr.result()
    );
    let s = rr.veto_reason.as_deref().expect("veto reason");
    assert!(
        s.contains("maximum") || s.contains("exceeds"),
        "expected max-constraint veto, got: {s}"
    );
}
}

unavailable! { "Veto status and formatted veto reasons";
#[test]
fn direct_read_of_rule_bound_import_slot_enforces_target_maximum_as_veto() {
    let code = r#"
spec inner
data slot: number -> maximum 100
rule doubled: slot * 2

spec outer
rule big: 150
uses i: inner
  -> with slot: big
rule via_inner: i.doubled
rule direct_read: i.slot
"#;

    let mut engine = Engine::new();
    engine
        .load([(
            lemma::SourceType::Path(std::sync::Arc::new(std::path::PathBuf::from(
                "reference.lemma",
            ))),
            code.to_string(),
        )])
        .expect("plan must succeed; constraint failure is a runtime veto");

    let now = DateTimeValue::now();
    let resp = engine
        .evaluate(None, "outer", Some(&now), IndexMap::new(), None, false)
        .expect("evaluate must complete with veto, not Error");

    for rule_name in ["via_inner", "direct_read"] {
        let rr = resp
            .results
            .get(rule_name)
            .unwrap_or_else(|| panic!("rule '{rule_name}' missing"));
        assert!(
            rr.vetoed,
            "expected max-constraint veto on '{rule_name}'; got {:?}",
            rr.result()
        );
        let s = rr.veto_reason.as_deref().expect("veto reason");
        assert!(
            s.contains("maximum")
                || s.contains("exceeds")
                || s.contains("above the maximum")
                || s.contains("violates its declared constraint"),
            "expected max-constraint veto on '{rule_name}', got: {s}"
        );
    }
}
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
        .evaluate("outer", "2026", lemma_engine::data! {})
        .expect("evaluate");
    assert_eq!(without["direct_read"], 42);

    let data = lemma_engine::data! {"i.slot":50};
    let err = engine
        .evaluate("outer", "2026", data)
        .err()
        .expect("sealed uses key is a request error");
    let text = err.to_string();
    assert!(
        text.contains("slot") || matches!(err, lemma_engine::Error::Input(..)),
        "expected request Error, got: {text}"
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
        .evaluate("s", "2026", data)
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
    let result = engine.evaluate("outer", "2026", data).expect("evaluates");
    assert_eq!(result["r"], 123);
}

#[test]
fn reference_with_its_own_value_keeps_it_when_other_data_is_bound() {
    let code = r#"
spec rates
data base: number

spec shop
uses r: rates
data fee: r.base -> with 7
data discount: number
rule total: fee + discount
"#;

    let engine = document::load_ok(code);
    let data = lemma_engine::data! {"discount":5};
    let result = engine.evaluate("shop", "2026", data).expect("evaluates");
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
        .evaluate("till", "2026", lemma_engine::data! {})
        .expect("evaluates");
    assert_eq!(result["bound_total"], 20);
    assert_eq!(result["defaulted_total"], 6);
}

unavailable! { "Document loading with aggregate planning diagnostics";
#[test]
fn binding_reference_measure_family_mismatch_is_rejected() {
    let code = r#"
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
"#;

    let mut engine = Engine::new();
    let res = engine.load([(
        lemma::SourceType::Path(std::sync::Arc::new(std::path::PathBuf::from(
            "reference.lemma",
        ))),
        code.to_string(),
    )]);
    let joined = load_err_joined(res);
    assert!(
        joined.contains("measure family")
            || joined.contains("measure_family")
            || joined.contains("family")
            || joined.contains("type mismatch"),
        "expected measure-family-mismatch error, got: {joined}"
    );
}
}
