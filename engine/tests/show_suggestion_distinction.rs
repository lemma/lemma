//! Spec-declared suggestions stay on [`DataDefinition::TypeDeclaration`] in the plan;
//! show/response expose them as suggestions only — the evaluator never commits them.

include!("support/unavailable.rs");

unavailable! { fixtures;
use indexmap::IndexMap;
use lemma::DateTimeValue;
use lemma::Engine;
}
unavailable! { "Per-rule missing input enumeration";
#[test]
fn evaluate_plan_does_not_commit_typedecl_suggestion() {
    let mut engine = Engine::new();
    engine
        .load([(
            lemma::SourceType::Path(std::sync::Arc::new(std::path::PathBuf::from("raw.lemma"))),
            r#"
        spec s
        data n: number -> suggest 42
        rule r: n
    "#
            .to_string(),
        )])
        .expect("load");

    let now = DateTimeValue::now();
    let response = engine
        .evaluate(None, "s", Some(&now), IndexMap::new(), None, false)
        .expect("response");

    assert!(
        response
            .results
            .get("r")
            .expect("rule r")
            .missing_data()
            .iter()
            .any(|p| p == "n"),
        "suggestion does not commit; n remains missing until supplied: {:?}",
        response.results.get("r").map(|r| r.missing_data())
    );

    let rule = response.results.get("r").expect("rule r");
    assert!(
        rule.vetoed,
        "suggest must not commit; unbound n must veto MissingData, got: {:?}",
        rule.veto_reason
    );

    let mut supplied = IndexMap::new();
    supplied.insert("n".to_string(), "42".into());
    let response = engine
        .evaluate(None, "s", Some(&now), supplied, None, false)
        .expect("response with n supplied");
    assert!(
        response
            .results
            .get("r")
            .expect("rule r")
            .missing_data()
            .is_empty(),
        "n must not be missing once supplied in run data"
    );
    let rule = response.results.get("r").expect("rule r");
    assert!(!rule.vetoed, "rule r must succeed once n is supplied");
    assert_eq!(rule.result(), Some("42"));
}
}

unavailable! { "Resolved spec, dependency and constraint inspection";
#[test]
fn show_shows_suggestion_not_prefilled_without_overlay() {
    let mut engine = Engine::new();
    engine
        .load([(
            lemma::SourceType::Path(std::sync::Arc::new(std::path::PathBuf::from("s.lemma"))),
            r#"
        spec s
        data n: number -> suggest 42
        rule r: n
    "#
            .to_string(),
        )])
        .expect("load");

    let now = DateTimeValue::now();
    let entry = engine
        .show(None, "s", Some(&now))
        .expect("show")
        .data
        .get("n")
        .expect("n in show")
        .clone();

    assert!(
        entry.value.is_none(),
        "suggestion is not value until caller supplies"
    );
    let suggestion = entry.suggestion.expect("show must expose suggestion");
    assert_eq!(
        suggestion.number,
        Some(rust_decimal::Decimal::from(42)),
        "suggestion magnitude must be the declared 42"
    );
    assert_eq!(
        suggestion.result.as_deref(),
        Some("42"),
        "suggestion must carry engine-rendered display from LiteralValue::display_value"
    );
}
}

unavailable! { "Resolved spec, dependency and constraint inspection";
#[test]
fn template_literal_with_prefills_nested_slot_not_suggestion() {
    let code = r#"
spec a
data x: number -> minimum 0 -> suggest 1
rule r: x

spec a/template
uses a
  -> with x: 2
rule r: a.r
"#;

    let mut engine = Engine::new();
    engine
        .load([(lemma::SourceType::Volatile, code.to_string())])
        .expect("load");

    let now = DateTimeValue::now();
    let base = engine.show(None, "a", Some(&now)).expect("base show");
    let base_x = base.data.get("x").expect("x in base show");
    assert!(
        base_x.suggestion.is_some(),
        "base spec exposes suggestion on x"
    );
    assert!(base_x.value.is_none(), "base spec has no value x");

    let template = engine
        .show(None, "a/template", Some(&now))
        .expect("template show");
    assert!(
        !template.data.contains_key("a.x"),
        "sealed uses key must not be an input: {:?}",
        template.data.keys().collect::<Vec<_>>()
    );
    let response = engine
        .evaluate(None, "a/template", Some(&now), IndexMap::new(), None, false)
        .expect("evaluate");
    assert_eq!(response.results.get("r").expect("r").result(), Some("2"));
}
}

// Inner `uses a -> with x: 6` is sealed. Show omits `b.a.x`. Evaluation reads 6.
unavailable! { "Resolved spec, dependency and constraint inspection";
#[test]
fn show_omits_inner_with_literal_through_uses_chain() {
    let code = r#"
spec a
data x: number
  -> minimum 4

spec b
uses a
  -> with x: 6

spec c
uses b
rule z: b.a.x
"#;
    let mut engine = Engine::new();
    engine
        .load([(lemma::SourceType::Volatile, code.to_string())])
        .expect("load");
    let now = DateTimeValue::now();
    let show = engine.show(None, "c", Some(&now)).expect("show c");
    assert!(
        !show.data.contains_key("b.a.x"),
        "sealed uses key must not be an input: {:?}",
        show.data.keys().collect::<Vec<_>>()
    );
    let response = engine
        .evaluate(None, "c", Some(&now), IndexMap::new(), None, false)
        .expect("evaluate");
    assert_eq!(response.results.get("z").expect("z").result(), Some("6"));
}
}

unavailable! { "Resolved spec, dependency and constraint inspection";
#[test]
fn show_inner_with_overrides_leaf_data_literal() {
    let code = r#"
spec a
data x: 1

spec b
uses a
  -> with x: 2

spec c
uses b
rule z: b.a.x
"#;
    let mut engine = Engine::new();
    engine
        .load([(lemma::SourceType::Volatile, code.to_string())])
        .expect("load");
    let now = DateTimeValue::now();
    let show = engine.show(None, "c", Some(&now)).expect("show c");
    assert!(
        !show.data.contains_key("b.a.x"),
        "sealed uses key must not be an input: {:?}",
        show.data.keys().collect::<Vec<_>>()
    );
    let response = engine
        .evaluate(None, "c", Some(&now), IndexMap::new(), None, false)
        .expect("evaluate");
    assert_eq!(response.results.get("z").expect("z").result(), Some("2"));
}
}

unavailable! { "Resolved spec, dependency and constraint inspection";
#[test]
fn show_inner_with_through_three_uses_hops() {
    let code = r#"
spec a
data x: number
  -> minimum 4

spec b
uses a
  -> with x: 6

spec c
uses b

spec d
uses c
rule z: c.b.a.x
"#;
    let mut engine = Engine::new();
    engine
        .load([(lemma::SourceType::Volatile, code.to_string())])
        .expect("load");
    let now = DateTimeValue::now();
    let show = engine.show(None, "d", Some(&now)).expect("show d");
    assert!(
        !show.data.contains_key("c.b.a.x"),
        "sealed uses key must not be an input: {:?}",
        show.data.keys().collect::<Vec<_>>()
    );
    let response = engine
        .evaluate(None, "d", Some(&now), IndexMap::new(), None, false)
        .expect("evaluate");
    assert_eq!(response.results.get("z").expect("z").result(), Some("6"));
}
}

unavailable! { "Resolved spec, dependency and constraint inspection";
#[test]
fn show_outer_deep_with_wins_over_inner_with() {
    let code = r#"
spec a
data x: number

spec b
uses a
  -> with x: 6

spec c
uses b
  -> with a.x: 9
rule z: b.a.x
"#;
    let mut engine = Engine::new();
    engine
        .load([(lemma::SourceType::Volatile, code.to_string())])
        .expect("load");
    let now = DateTimeValue::now();
    let show = engine.show(None, "c", Some(&now)).expect("show c");
    assert!(
        !show.data.contains_key("b.a.x"),
        "sealed uses key must not be an input: {:?}",
        show.data.keys().collect::<Vec<_>>()
    );
    let response = engine
        .evaluate(None, "c", Some(&now), IndexMap::new(), None, false)
        .expect("evaluate");
    assert_eq!(response.results.get("z").expect("z").result(), Some("9"));
}
}

unavailable! { "Resolved spec, dependency and constraint inspection";
#[test]
fn evaluate_cannot_override_inner_with_listed_on_show() {
    let code = r#"
spec a
data x: number
  -> minimum 4

spec b
uses a
  -> with x: 6

spec c
uses b
rule z: b.a.x
"#;
    let mut engine = Engine::new();
    engine
        .load([(lemma::SourceType::Volatile, code.to_string())])
        .expect("load");
    let now = DateTimeValue::now();
    let without = engine
        .evaluate(None, "c", Some(&now), IndexMap::new(), None, false)
        .expect("evaluate");
    assert_eq!(without.results.get("z").expect("z").result(), Some("6"));

    let mut data = IndexMap::new();
    data.insert("b.a.x".to_string(), "8".into());
    let err = engine
        .evaluate(None, "c", Some(&now), data, None, false)
        .expect_err("sealed uses key is a request error");
    let text = err.to_string();
    assert!(
        text.contains("x") || matches!(err, lemma::Error::Request { .. }),
        "expected request Error, got: {text}"
    );
}
}
