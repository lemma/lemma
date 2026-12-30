#![cfg(feature = "compiler")]
use lemma_engine::{formatting::format_source, parsing::source::SourceType, Engine, Requirement};

const SHIPPING: &str = r#"spec shipping
data weight: number
rule cost: 5 unless weight > 10 then 12

test spec shipping_tests
uses light: shipping
  -> with weight: 2
rule expected: 5
test light_shipping: light.cost is expected
test wrong_price: light.cost is 12
"#;

#[test]
fn runs_only_assertions_with_source_positions_and_explanations() {
    let mut engine = Engine::with_tests();
    engine.load(("rates/shipping.lemma", SHIPPING)).unwrap();
    let results = engine.run_tests(None).unwrap();
    assert_eq!(results.len(), 2);
    assert_eq!(results[0].name, "light_shipping");
    assert_eq!(results[0].source, "rates/shipping.lemma");
    assert_eq!((results[0].line, results[0].column), (9, 1));
    assert!(results[0].failure.is_none());
    let failure = results[1].failure.as_ref().unwrap();
    assert!(failure.violations.is_empty());
    assert!(!failure.explanation.is_empty());
    assert_eq!(engine.specs().count(), 1);
    assert_eq!(engine.test_specs().count(), 1);
    assert!(engine.plan("shipping_tests").is_err());
    assert_eq!(engine.run_tests(Some("SHIPPING_TESTS")).unwrap().len(), 2);
    assert!(engine.run_tests(Some("shipping")).unwrap().is_empty());
}

#[test]
fn failures_preserve_missing_and_final_causes_and_can_assert_veto() {
    let mut engine = Engine::with_tests();
    engine
        .load(
            r#"test spec validation
data address: text
rule rejected: false unless true then veto "Invalid order"
test complete: address is "Utrecht"
test valid: rejected
test blocked: rejected is veto
test last_check: true"#,
        )
        .unwrap();
    let r = engine.run_tests(None).unwrap();
    assert_eq!(r.len(), 4);
    assert_eq!(
        r[0].failure.as_ref().unwrap().violations[0].requirement,
        Requirement::Present
    );
    assert_eq!(
        r[1].failure.as_ref().unwrap().violations[0]
            .message
            .as_deref(),
        Some("Invalid order")
    );
    assert!(r[2].failure.is_none());
    assert!(r[3].failure.is_none());
}

#[test]
fn suites_run_at_each_declared_boundary() {
    let mut engine = Engine::with_tests();
    engine
        .load(
            "spec tariff 2025
rule fee: 5
spec tariff 2026
rule fee: 6
test spec rates 2025
uses tariff
test winter: tariff.fee is 5
test spec rates 2026
uses tariff
test spring: tariff.fee is 6",
        )
        .unwrap();
    let r = engine.run_tests(None).unwrap();
    assert_eq!(
        r.iter().map(|t| t.name.as_str()).collect::<Vec<_>>(),
        ["winter", "spring"]
    );
    assert_ne!(r[0].effective_from, r[1].effective_from);
    assert!(r.iter().all(|t| t.failure.is_none()));
}

#[test]
fn tests_are_local_and_boolean() {
    for text in [
        "spec app\ntest active: true",
        "test spec empty\nrule active: true",
        "test spec wrong\ntest amount: 5",
        "test spec suite\ntest active: true\nspec app\nuses suite\nrule active: suite.active",
    ] {
        let mut engine = Engine::with_tests();
        assert!(
            engine.load(text).is_err() || engine.validate().is_err(),
            "{text}"
        );
    }
    let mut engine = Engine::with_tests();
    engine.load_in("shop", SHIPPING).unwrap();
    assert_eq!(engine.specs_in("shop").count(), 1);
    assert!(engine.run_tests(None).unwrap().is_empty());
}

#[test]
fn formatter_keeps_test_declarations_and_test_remains_a_name() {
    let source = "spec test\nrule test: true\ntest spec checks\nrule test: true\ntest works: test";
    let formatted = format_source(source, SourceType::Volatile).unwrap();
    assert_eq!(
        formatted,
        format_source(&formatted, SourceType::Volatile).unwrap()
    );
    let mut engine = Engine::with_tests();
    engine.load(&formatted).unwrap();
    assert!(engine.plan("test").is_ok());
    assert!(engine.run_tests(None).unwrap()[0].failure.is_none());
}

#[test]
fn replacing_a_fixture_or_its_dependency_replans_only_current_tests() {
    let mut engine = Engine::with_tests();
    engine
        .load(("rates.lemma", "spec tariff\nrule price: 5"))
        .unwrap();
    engine
        .load((
            "checks.lemma",
            "test spec rates\nuses tariff\ntest current: tariff.price is 5",
        ))
        .unwrap();
    assert!(engine.run_tests(None).unwrap()[0].failure.is_none());
    engine
        .replace("rates.lemma", "spec tariff\nrule price: 6")
        .unwrap();
    assert!(engine.run_tests(None).unwrap()[0].failure.is_some());
    engine
        .replace(
            "checks.lemma",
            "test spec rates\nuses tariff\ntest updated: tariff.price is 6",
        )
        .unwrap();
    let results = engine.run_tests(None).unwrap();
    assert_eq!(results.len(), 1);
    assert_eq!(results[0].name, "updated");
    assert!(results[0].failure.is_none());
    engine.remove("checks.lemma").unwrap();
    assert!(engine.test_specs().next().is_none());
}

#[test]
fn clock_uses_the_declared_instant_in_each_book() {
    let mut engine = Engine::with_tests();
    engine
        .load(
            "book west
test spec rates 2026-03-15T00:00+02:00
test fixed: now is 2026-03-14T22:00Z
book east
test spec rates 2025
test fixed: now is 2025-01-01",
        )
        .unwrap();
    let results = engine.run_tests(Some("rates")).unwrap();
    assert_eq!(
        results
            .iter()
            .map(|t| t.book.as_deref())
            .collect::<Vec<_>>(),
        [Some("east"), Some("west")]
    );
    assert!(results.iter().all(|t| t.failure.is_none()), "{results:?}");
}

#[test]
fn an_unconditional_veto_is_a_failed_test_and_keeps_its_reason() {
    let mut engine = Engine::with_tests();
    engine
        .load(
            r#"test spec orders
test denied: veto "Order cancelled"
test handled: denied is veto"#,
        )
        .unwrap();
    let results = engine.run_tests(None).unwrap();
    assert_eq!(results.len(), 2);
    assert_eq!(
        results[0].failure.as_ref().unwrap().violations[0]
            .message
            .as_deref(),
        Some("Order cancelled")
    );
    assert!(results[1].failure.is_none());
}

#[test]
fn production_skips_broken_suites_before_parsing_or_resolving_them() {
    use lemma_engine::{compile_plan, ResourceLimits, Selection};
    for body in [
        "test bad: 123",
        "uses absent\ntest bad: absent.amount is 5",
        "test bad: 1 +",
        "test bad: $",
        "test bad: true\ntest bad: false",
        "test bad: true\ntest spec broken\ntest bad: false",
        "",
    ] {
        let text=format!("spec prices\nrule amount: 5\ntest spec broken\n{body}\nspec delivery\nuses prices\nrule free: prices.amount is 0");
        let mut engine = Engine::new();
        engine.load(("rates.lemma", text.as_str())).unwrap();
        engine.validate().unwrap();
        assert_eq!(engine.specs().count(), 2);
        assert_eq!(engine.test_specs().count(), 0);
        assert!(engine.plan("broken").is_err());
        assert!(engine.plan("delivery").is_ok());
        compile_plan(
            "rates.lemma",
            &text,
            Selection {
                book: None,
                name: "delivery",
                instant: 0,
            },
            &ResourceLimits::representation(),
        )
        .unwrap();
        let mut development = Engine::with_tests();
        assert!(
            development.load(&text).is_err() || development.validate().is_err(),
            "{body}"
        );
    }
}

#[test]
fn production_resumes_at_real_headers_and_keeps_locations() {
    let source = r#"test spec broken
"""spec hidden
book hidden"""
data vehicles: spec list -> options van, bike
uses global settings
test invalid: "spec ignored"
spec settings
data vat: 0.21
book shop
spec prices
rule amount: 5"#;
    let mut engine = Engine::new();
    engine.load(("shop.lemma", source)).unwrap();
    engine.validate().unwrap();
    assert_eq!(engine.specs().count(), 2);
    let price = engine.specs_in("shop").next().unwrap();
    assert_eq!(price.provenance().start.line, 10);
    assert_eq!(price.declaration.name, "prices");
}

#[test]
fn production_still_diagnoses_errors_after_a_suite() {
    let mut engine = Engine::new();
    engine
        .load("test spec broken\ntest bad: $\nspec prices\nrule fee: missing")
        .unwrap();
    assert!(engine.validate().is_err());
}

#[test]
fn dependency_tests_are_excluded_even_in_development() {
    let mut engine = Engine::with_tests();
    engine
        .load_in(
            "shipping",
            "test spec broken\ntest invalid: $\nspec delivery\nrule fee: 5",
        )
        .unwrap();
    engine
        .load("test spec checks\nuses shipping delivery\ntest fee: delivery.fee is 5")
        .unwrap();
    let results = engine.run_tests(None).unwrap();
    assert_eq!(results.len(), 1);
    assert!(results[0].failure.is_none());
}
