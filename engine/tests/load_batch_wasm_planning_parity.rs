#![cfg(feature = "compiler")]

//! Dependency bundles and workspace declarations at the selection instants used by browser clients.
use jiff::Timestamp;
use lemma_engine::Engine;
fn wasm_style_instants() -> [Timestamp; 4] {
    [
        Timestamp::from_microsecond(Timestamp::now().as_microsecond()).unwrap(),
        "2026-01-01T00:00:00Z".parse().unwrap(),
        "2024-01-01T00:00:00Z".parse().unwrap(),
        "2020-06-15T12:00:00Z".parse().unwrap(),
    ]
}

#[test]
fn dependency_batch_show_via_book_qualifier() {
    let mut engine = Engine::new();
    engine
        .load_in(
            "@iso/countries",
            r#"
spec alpha2
data code: text
  -> option "NL"

spec cashier
uses C: alpha2
  -> with code: "NL"
rule country: C.code
"#,
        )
        .unwrap();
    for instant in wasm_style_instants() {
        for name in ["cashier", "alpha2"] {
            let plan = engine.plan(("@iso/countries", name)).unwrap();
            let show = plan.show(instant).unwrap();
            assert_eq!(show.declaration.name, name);
            assert_eq!(show.dependency.as_deref(), Some("@iso/countries"));
            assert_eq!(show.book.as_deref(), Some("@iso/countries"));
        }
    }
}

#[test]
fn workspace_consumer_after_dependency_batch_resolves_country_type() {
    let mut engine = Engine::new();
    engine
        .load_in(
            "@iso/countries",
            r#"spec alpha2
data code: text
  -> option "NL"
  -> option "BE"
"#,
        )
        .unwrap();
    engine
        .load((
            "kiosk.lemma",
            r#"spec kiosk
uses @iso/countries alpha2
data country: alpha2.code
rule tally: country
"#,
        ))
        .unwrap();
    for instant in wasm_style_instants() {
        let plan = engine.plan("kiosk").unwrap();
        assert_eq!(
            plan.primitive(instant, "country"),
            Some(lemma_engine::parsing::PrimitiveKind::Text)
        );
        let answer = plan
            .evaluate(instant, instant, lemma_engine::data! {"country":"BE"})
            .unwrap();
        assert!(matches!(answer["tally"].value(), Some(lemma_engine::Value::Text(s)) if s=="BE"));
    }
}

#[test]
fn duplicate_named_finance_across_named_books_plan_without_panic() {
    let mut engine = Engine::new();
    engine
        .load((
            "a.lemma",
            r#"book tier_a

spec finance
data x: number
rule gross: x
"#,
        ))
        .unwrap();
    engine
        .load_in(
            "tier_b_dep",
            r#"book tier_b

spec finance
data y: number
rule gross: y
"#,
        )
        .unwrap();
    let specs = engine
        .specs()
        .map(|s| {
            (
                s.book.as_deref(),
                s.dependency.as_deref(),
                s.declaration.name.as_str(),
            )
        })
        .collect::<Vec<_>>();
    assert_eq!(
        specs,
        [
            (Some("tier_a"), None, "finance"),
            (Some("tier_b"), Some("tier_b_dep"), "finance")
        ]
    );
    let now = Timestamp::from_microsecond(Timestamp::now().as_microsecond()).unwrap();
    for (book, input) in [("tier_a", "x"), ("tier_b", "y")] {
        let plan = engine.plan((book, "finance")).unwrap();
        assert_eq!(
            plan.show(now).unwrap().declaration.data[0].reference.name,
            input
        );
    }
}
