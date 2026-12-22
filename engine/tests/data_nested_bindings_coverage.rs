#![cfg(feature = "compiler")]

//! Nested bindings are legal only for open inputs. Each use retains the original RHS scope.
#[path = "support/document.rs"]
pub mod document;

#[test]
fn nested_binding_depth_2_literal() {
    let code = r#"
spec inner
data x: number

spec outer
uses i: inner
  -> with x: 42
rule r: i.x
"#;
    let engine = document::load_ok(code);
    let resp = engine
        .evaluate("outer", "2026", "2026", lemma_engine::data! {})
        .expect("evaluates");
    assert_eq!(resp["r"], 42);
}

#[test]
fn nested_binding_depth_3_literal() {
    let code = r#"
spec leaf
data v: number

spec middle
uses l: leaf

spec outer
uses m: middle
  -> with l.v: 7
rule r: m.l.v
"#;
    let engine = document::load_ok(code);
    let resp = engine
        .evaluate("outer", "2026", "2026", lemma_engine::data! {})
        .expect("evaluates");
    assert_eq!(resp["r"], 7);
}

#[test]
fn nested_binding_depth_3_data_target_reference_through_imported_spec() {
    let plan = document::load_ok(
        r#"
spec zones
data dest_zip3: text
rule zone: dest_zip3

spec quote
uses z: zones
  -> with dest_zip3: dest_zip3
data dest_zip3: text
rule zone: z.zone

spec shop
uses q: quote
  -> with dest_zip3: dest_zip3
data dest_zip3: text
rule zone: q.zone

spec wrap
uses r: shop
  -> with dest_zip3: dest_zip3
data dest_zip3: text
rule answer: r.zone
"#,
    )
    .plan("wrap")
    .unwrap();
    let missing = plan
        .evaluate("2026", "2026", lemma_engine::data! {})
        .unwrap();
    assert_eq!(document::present_paths(&missing, "answer"), ["dest_zip3"]);
    let a = plan
        .evaluate("2026", "2026", lemma_engine::data! {"dest_zip3":"100"})
        .unwrap();
    assert_eq!(a["answer"].format(), Some("100"));
    assert_eq!(plan.needed_by("2026", "dest_zip3"), Some(vec!["answer"]));
}

#[test]
fn nested_binding_depth_3_rule_target_reference_through_imported_spec() {
    let code = r#"
spec inner
data slot: text

spec mid
uses i: inner
  -> with slot: computed
rule computed: "ok"

spec shop
uses m: mid
rule through: m.i.slot

spec wrap
uses s: shop
rule answer: s.through
"#;
    let engine = document::load_ok(code);
    let resp = engine
        .evaluate("wrap", "2026", "2026", lemma_engine::data! {})
        .expect("evaluates");
    assert!(matches!(resp["answer"].value(),Some(lemma_engine::Value::Text(s)) if s=="ok"));
}

#[test]
fn binding_where_first_segment_is_not_spec_ref_is_rejected() {
    let code = r#"
spec s
data x: number -> suggest 1
with x.y: 42
rule r: x
"#;
    assert_eq!(
        document::load_err(code),
        "source-1.lemma:4:1: Standalone `with alias.field: value` is not allowed Use `uses alias: spec -> with field: value`");
}

#[test]
fn stdlib_units_with_missing_with_target_is_rejected() {
    let code = r#"
spec outer
uses lemma std
  -> with non_existing_data: 1
rule r: 1
"#;
    assert_eq!(
        document::load_err(code),
        "source-1.lemma:32..57: unknown input non_existing_data"
    );
}

#[test]
fn stdlib_units_with_typo_with_target_suggests_did_you_mean() {
    let code = r#"
spec outer
uses lemma std
  -> with durration: 1
rule r: 1
"#;
    assert_eq!(
        document::load_err(code),
        "source-1.lemma:32..49: unknown input durration. Did you mean `duration`?"
    );
}

#[test]
fn binding_targeting_nonexistent_child_data_is_rejected() {
    let code = r#"
spec inner
data x: number

spec outer
uses i: inner
  -> with nonexistent: 42
rule r: i.x
"#;
    assert_eq!(
        document::load_err(code),
        "source-1.lemma:58..78: unknown input nonexistent"
    );
}

#[test]
fn duplicate_binding_is_rejected_with_previous_location() {
    let code = r#"
spec inner
data x: number

spec outer
uses i: inner
  -> with x: 1
  -> with x: 2
rule r: i.x
"#;
    assert_eq!(
        document::load_err(code),
        "source-1.lemma:73..82: duplicate binding for x (previously bound at source-1.lemma:58..67)");
}

#[test]
fn binding_rhs_as_definition_is_rejected() {
    let code = r#"
spec inner
data x: number

spec outer
uses i: inner
data i.x: number
rule r: i.x
"#;
    assert_eq!(
        document::load_err(code),
        "source-1.lemma:7:11: Dotted paths require `uses` with `-> with`; `data` declares types and values on local names only. Use `uses alias: spec` with `  -> with path.to.slot: <value or reference>`.");
}

#[test]
fn binding_rhs_as_spec_reference_is_rejected() {
    // `with i.x: spec …` cannot use `spec` as the start of a reference (structural keyword).
    let code = r#"
spec other
data y: number -> suggest 1

spec inner
data x: number

spec outer
uses i: inner
  -> with x: spec other
uses o: other
rule r: i.x
"#;
    assert_eq!(
        document::load_err(code),
        "source-1.lemma:10:14: Expected a reference or literal after `-> with ...:`, found 'spec'"
    );
}

#[test]
fn sending_sealed_nested_binding_is_request_error() {
    let code = r#"
spec inner
data x: number

spec outer
uses i: inner
  -> with x: 42
rule r: i.x
"#;
    let engine = document::load_ok(code);
    let sealed = engine
        .evaluate("outer", "2026", "2026", lemma_engine::data! {})
        .expect("evaluates");
    assert_eq!(sealed["r"], 42);

    let data = lemma_engine::data! {"i.x":99};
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
fn sending_sealed_depth_3_binding_is_request_error() {
    let code = r#"
spec leaf
data v: number

spec middle
uses l: leaf

spec outer
uses m: middle
  -> with l.v: 5
rule r: m.l.v
"#;
    let engine = document::load_ok(code);
    let sealed = engine
        .evaluate("outer", "2026", "2026", lemma_engine::data! {})
        .expect("evaluates");
    assert_eq!(sealed["r"], 5);

    let data = lemma_engine::data! {"m.l.v":123};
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
fn user_override_key_is_case_insensitive() {
    let code = r#"
spec s
data x: number -> suggest 1
rule r: x
"#;
    let engine = document::load_ok(code);
    let data = lemma_engine::data! {"X":99};

    let resp = engine
        .evaluate("s", "2026", "2026", data)
        .expect("evaluates");
    assert_eq!(resp["r"], 99);
}
