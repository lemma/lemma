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
uses lemma units
  -> with non_existing_data: 1
rule r: 1
"#;
    assert_eq!(
        document::load_err(code),
        "source-1.lemma:34..59: unknown input non_existing_data"
    );
}

#[test]
fn stdlib_units_with_typo_with_target_suggests_did_you_mean() {
    let code = r#"
spec outer
uses lemma units
  -> with durration: 1
rule r: 1
"#;
    assert_eq!(
        document::load_err(code),
        "source-1.lemma:34..51: unknown input durration. Did you mean `duration`?"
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

// ─── A value is filled once ───────────────────────────────────────────

fn assert_filled_once(code: &str, expected: &str) {
    assert_eq!(document::load_planning_err(code), expected);
}

#[test]
fn binding_a_value_a_used_spec_binds_is_planning_error() {
    assert_filled_once(
        r#"
spec stap
data bedrag: number

spec template
uses a: stap
  -> with bedrag: 5

spec probe
uses t: template
  -> with a.bedrag: 9
rule uitkomst: t.a.bedrag
"#,
        "source-1.lemma:64..78: duplicate binding for bedrag",
    );
}

#[test]
fn binding_a_value_bound_two_uses_down_is_planning_error() {
    assert_filled_once(
        r#"
spec stap
data bedrag: number

spec template
uses a: stap
  -> with bedrag: 5

spec midden
uses t: template

spec probe
uses m: midden
  -> with t.a.bedrag: 9
rule uitkomst: m.t.a.bedrag
"#,
        "source-1.lemma:64..78: duplicate binding for bedrag",
    );
}

#[test]
fn binding_a_value_bound_by_the_spec_between_is_planning_error() {
    assert_filled_once(
        r#"
spec stap
data bedrag: number

spec template
uses a: stap

spec midden
uses t: template
  -> with a.bedrag: 5

spec probe
uses m: midden
  -> with t.a.bedrag: 9
rule uitkomst: m.t.a.bedrag
"#,
        "source-1.lemma:94..110: duplicate binding for bedrag",
    );
}

#[test]
fn binding_a_value_a_spec_wires_is_planning_error() {
    assert_filled_once(
        r#"
spec eenheid
data gewicht: number

spec bewerking
data gewicht: number
uses eenheid
  -> with gewicht: gewicht

spec probe
uses b: bewerking
  -> with eenheid.gewicht: 7
rule uitkomst: b.eenheid.gewicht
"#,
        "source-1.lemma:90..111: duplicate binding for gewicht",
    );
}

#[test]
fn binding_a_list_a_used_spec_binds_is_planning_error() {
    assert_filled_once(
        r#"
spec blad
data q: number

spec knoop
uses blad
data bladen: blad list

spec template
uses blad
uses een: blad
  -> with q: 1
uses k: knoop
  -> with bladen: een

spec probe
uses blad
uses twee: blad
  -> with q: 2
uses t: template
  -> with k.bladen: twee
rule uitkomst: t.k.bladen -> sum t.k.bladen.q
"#,
        "source-1.lemma:145..161: duplicate list binding",
    );
}

#[test]
fn binding_replaces_a_default_the_used_spec_declares() {
    let code = r#"
spec stap
data bedrag: number
  -> default 0

spec template
uses a: stap

spec probe
uses t: template
  -> with a.bedrag: 9
rule uitkomst: t.a.bedrag
"#;
    let response = document::load_ok(code)
        .evaluate("probe", "2026", "2026", lemma_engine::data! {})
        .expect("evaluates");
    assert_eq!(response["uitkomst"], 9);
}
