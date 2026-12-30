#![cfg(feature = "compiler")]

#[path = "support/document.rs"]
pub mod document;

#[test]
fn unknown_key_is_rejected() {
    let code = r#"
spec s
data x: number
rule r: x
"#;
    let engine = document::load_ok(code);

    let mut data = lemma_engine::Data::new();
    data.insert("x", 1);
    data.insert("does_not_exist", 42);

    let Err(lemma_engine::Error::UnknownInput {
        path,
        suggestion: None,
    }) = engine.evaluate("s", "2026", "2026", data)
    else {
        panic!("expected invalid path")
    };
    assert_eq!(path, "does_not_exist");
    let response = engine
        .evaluate("s", "2026", "2026", lemma_engine::data! {"x":1})
        .unwrap();
    assert_eq!(response["r"], 1);
}

#[test]
fn override_spec_reference_completes_evaluation() {
    let engine = document::load_ok(
        r#"
spec inner
data x: number -> suggest 1

spec outer
uses i: inner
rule r: i.x
"#,
    );
    assert!(matches!(
        engine.evaluate("outer", "2026", "2026", lemma_engine::data! {"i":42}),
        Err(lemma_engine::Error::Input(
            lemma_engine::runtime::RequestError::Intake
        ))
    ));
    let a = engine
        .evaluate("outer", "2026", "2026", lemma_engine::data! {})
        .unwrap();
    let v = a["r"].violations();
    assert_eq!(v.len(), 1);
    assert_eq!(v[0].path, "i.x");
    assert_eq!(v[0].requirement, lemma_engine::Requirement::Present);
    assert!(a["r"].value().is_none());
}

#[test]
fn local_typedef_data_x_y_is_evaluate_key() {
    let code = r#"
spec s
data age: number
data person: age
rule r: person
"#;
    let engine = document::load_ok(code);

    let mut data = lemma_engine::Data::new();
    data.insert("person", 30);

    let resp = engine
        .evaluate("s", "2026", "2026", data)
        .expect("typedef data x: y is an evaluate key");
    assert_eq!(resp["r"], 30);
}

#[test]
fn local_typedef_supply_does_not_emit_bound_to_cannot_be_supplied() {
    let a = document::load_ok(
        r#"
spec s
data age: number
data person: age
rule r: person
"#,
    )
    .evaluate("s", "2026", "2026", lemma_engine::data! {"person":30})
    .unwrap();
    assert_eq!(a["r"], 30);
}

#[test]
fn uses_wire_to_rule_is_sealed_request_error() {
    let code = r#"
spec source_spec
data x: number
rule computed: x * 2

spec inner
data slot: number

spec outer
uses src: source_spec
uses i: inner
  -> with slot: src.computed
rule r: i.slot
"#;
    let engine = document::load_ok(code);

    let mut data = lemma_engine::Data::new();
    data.insert("i.slot", 10);

    let err = engine
        .evaluate("outer", "2026", "2026", data)
        .err()
        .expect("sealed uses wire is a request error");
    assert!(
        matches!(
            err,
            lemma_engine::Error::Input(lemma_engine::runtime::RequestError::Intake)
        ),
        "{err:?}"
    );
}

#[test]
fn uses_wire_to_rule_without_override_uses_wire() {
    let code = r#"
spec source_spec
data x: number
rule computed: x * 2

spec inner
data slot: number

spec outer
uses src: source_spec
  -> with x: 5
uses i: inner
  -> with slot: src.computed
rule r: i.slot
"#;
    let engine = document::load_ok(code);

    let resp = engine
        .evaluate("outer", "2026", "2026", lemma_engine::data! {})
        .expect("wire evaluates");
    assert_eq!(resp["r"], 10);
}

#[test]
fn override_of_type_declaration_succeeds() {
    let code = r#"
spec s
data x: number
rule r: x
"#;
    let engine = document::load_ok(code);

    let mut data = lemma_engine::Data::new();
    data.insert("x", 42);

    let resp = engine
        .evaluate("s", "2026", "2026", data)
        .expect("evaluates");
    assert_eq!(resp["r"], 42);
}

#[test]
fn override_of_literal_value_replaces() {
    let code = r#"
spec s
data x: 10
rule r: x
"#;
    let engine = document::load_ok(code);

    let mut data = lemma_engine::Data::new();
    data.insert("x", 99);

    let resp = engine
        .evaluate("s", "2026", "2026", data)
        .expect("evaluates");
    assert_eq!(resp["r"], 99);
}

#[test]
fn override_wrong_primitive_kind_fails_with_related_data() {
    let engine = document::load_ok(
        r#"
spec s
data age: number
rule r: age
"#,
    );
    let a = engine
        .evaluate("s", "2026", "2026", lemma_engine::data! {"age":"thirty"})
        .unwrap();
    let v = a["r"].violations();
    assert_eq!(v.len(), 1);
    assert_eq!(v[0].path, "age");
    assert_eq!(v[0].requirement, lemma_engine::Requirement::Shape);
    assert!(a["r"].value().is_none());
}

#[test]
fn override_violating_minimum_fails() {
    let a = document::load_ok(
        r#"
spec s
data n: number -> minimum 10
rule r: n
"#,
    )
    .evaluate("s", "2026", "2026", lemma_engine::data! {"n":5})
    .unwrap();
    let v = a["r"].violations();
    assert_eq!(v.len(), 1);
    assert_eq!(v[0].path, "n");
    assert_eq!(v[0].requirement, lemma_engine::Requirement::Minimum);
    assert!(a["r"].value().is_none());
}

#[test]
fn override_violating_maximum_fails() {
    let a = document::load_ok(
        r#"
spec s
data n: number -> maximum 5
rule r: n
"#,
    )
    .evaluate("s", "2026", "2026", lemma_engine::data! {"n":10})
    .unwrap();
    let v = a["r"].violations();
    assert_eq!(v.len(), 1);
    assert_eq!(v[0].path, "n");
    assert_eq!(v[0].requirement, lemma_engine::Requirement::Maximum);
    assert!(a["r"].value().is_none());
}

#[test]
fn override_violating_length_fails() {
    let a = document::load_ok(
        r#"
spec s
data msg: text -> length 3
rule r: msg
"#,
    )
    .evaluate(
        "s",
        "2026",
        "2026",
        lemma_engine::data! {"msg":"way too long"},
    )
    .unwrap();
    let v = a["r"].violations();
    assert_eq!(v.len(), 1);
    assert_eq!(v[0].path, "msg");
    assert_eq!(v[0].requirement, lemma_engine::Requirement::Length);
    assert!(a["r"].value().is_none());
}

#[test]
fn override_violating_options_fails() {
    let a = document::load_ok(
        r#"
spec s
data color: text -> options "red", "green", "blue"
rule r: color
"#,
    )
    .evaluate("s", "2026", "2026", lemma_engine::data! {"color":"purple"})
    .unwrap();
    let v = a["r"].violations();
    assert_eq!(v.len(), 1);
    assert_eq!(v[0].path, "color");
    assert_eq!(v[0].requirement, lemma_engine::Requirement::Options);
    assert!(a["r"].value().is_none());
}

#[test]
fn empty_override_map_is_noop() {
    let code = r#"
spec s
data x: 10
rule r: x
"#;
    let engine = document::load_ok(code);

    let resp = engine
        .evaluate("s", "2026", "2026", lemma_engine::data! {})
        .expect("evaluates");
    assert_eq!(resp["r"], 10);
}

#[test]
fn override_on_sealed_uses_literal_is_request_error() {
    let code = r#"
spec inner
data v: number -> suggest 1

spec outer
uses i: inner
  -> with v: 42
rule r: i.v
"#;
    let engine = document::load_ok(code);

    let without = engine
        .evaluate("outer", "2026", "2026", lemma_engine::data! {})
        .expect("evaluates");
    assert_eq!(without["r"], 42);

    let mut data = lemma_engine::Data::new();
    data.insert("i.v", 500);
    let err = engine
        .evaluate("outer", "2026", "2026", data)
        .err()
        .expect("sealed uses literal is a request error");
    assert!(
        matches!(
            err,
            lemma_engine::Error::Input(lemma_engine::runtime::RequestError::Intake)
        ),
        "{err:?}"
    );
}

#[test]
fn evaluate_data_cannot_override_slot_bound_to_data() {
    let engine = document::load_ok(
        r#"
spec inner
data n: number -> maximum 5
data v: number

spec outer
uses i: inner
  -> with n: i.v
rule r: i.n
"#,
    );
    let key = "i.n";
    let mut inputs = lemma_engine::Data::new();
    inputs.insert(key, 4);
    let err = engine
        .evaluate("outer", "2026", "2026", inputs)
        .err()
        .expect("sealed uses binding is a request error");
    assert!(
        matches!(
            err,
            lemma_engine::Error::Input(lemma_engine::runtime::RequestError::Intake)
        ),
        "{err:?}"
    );
}

#[test]
fn evaluate_data_cannot_override_wired_slot_alone() {
    let engine = document::load_ok(
        r#"
spec inner
data n: number
data v: number

spec outer
uses i: inner
  -> with n: i.v
rule r: i.n
"#,
    );
    let key = "i.n";
    let mut inputs = lemma_engine::Data::new();
    inputs.insert(key, 10);
    let err = engine
        .evaluate("outer", "2026", "2026", inputs)
        .err()
        .expect("sealed uses binding is a request error");
    assert!(
        matches!(
            err,
            lemma_engine::Error::Input(lemma_engine::runtime::RequestError::Intake)
        ),
        "{err:?}"
    );
}

#[test]
fn evaluate_data_wire_source_wins_sealed_lhs_is_request_error() {
    let engine = document::load_ok(
        r#"
spec inner
data n: number
data v: number

spec outer
uses i: inner
  -> with n: i.v
rule r: i.n
"#,
    );
    assert!(matches!(
        engine.evaluate(
            "outer",
            "2026",
            "2026",
            lemma_engine::data! {"i.v":3,"i.n":10}
        ),
        Err(lemma_engine::Error::Input(
            lemma_engine::runtime::RequestError::Intake
        ))
    ));
}

#[test]
fn copied_value_still_validates_against_merged_type() {
    let a = document::load_ok(
        r#"
spec inner
data n: number -> maximum 5
data v: number

spec outer
uses i: inner
  -> with n: i.v
rule r: i.n
"#,
    )
    .evaluate("outer", "2026", "2026", lemma_engine::data! {"i.v":10})
    .unwrap();
    let v = a["r"].violations();
    assert_eq!(v.len(), 1);
    assert_eq!(v[0].path, "i.n");
    assert_eq!(v[0].requirement, lemma_engine::Requirement::Maximum);
    assert!(a["r"].value().is_none());
}

#[test]
fn evaluate_data_cannot_override_slot_bound_to_rule() {
    let engine = document::load_ok(
        r#"
spec source_spec
data x: number
rule computed: x * 2

spec inner
data slot: number

spec outer
uses src: source_spec
uses i: inner
  -> with slot: src.computed
rule r: i.slot
"#,
    );
    let key = "i.slot";
    let mut inputs = lemma_engine::Data::new();
    inputs.insert(key, 10);
    let err = engine
        .evaluate("outer", "2026", "2026", inputs)
        .err()
        .expect("sealed uses binding is a request error");
    assert!(
        matches!(
            err,
            lemma_engine::Error::Input(lemma_engine::runtime::RequestError::Intake)
        ),
        "{err:?}"
    );
}

#[test]
fn evaluate_data_cannot_override_row_field_bound_in_row_spec() {
    let engine = document::load_ok(
        r#"
spec rate
data base: number
data amount: number

spec line
data price: number
uses r: rate
  -> with amount: price
rule total: r.amount

spec order
uses line
data lines: line list
rule all_totals: lines -> sum total
"#,
    );
    assert!(matches!(
        engine.evaluate(
            "order",
            "2026",
            "2026",
            lemma_engine::data! {"lines":[{"price":4,"r.amount":9}]}
        ),
        Err(lemma_engine::Error::Input(
            lemma_engine::runtime::RequestError::Intake
        ))
    ));
}
