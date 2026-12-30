#![cfg(feature = "compiler")]

//! Case-insensitive logical identifiers: parse canonicalization and API boundaries.

#[path = "support/document.rs"]
pub mod document;

#[test]
fn parse_lowercases_data_and_reference_names() {
    let code = r#"
spec s
data Price: number -> suggest 10
rule r: price
"#;
    let engine = document::load_ok(code);
    let data = lemma_engine::data! {"price":10};
    let resp = engine
        .evaluate("s", "2026", "2026", data)
        .expect("evaluates");
    assert_eq!(resp["r"], 10);
}

#[test]
fn measure_unit_literal_matches_declared_unit_case() {
    let code = r#"
spec s
data mass: measure -> unit gram: 1
rule r: 500 Gram
"#;
    let answer = document::evaluate(code, "s");
    assert_eq!(answer["r"].format(), Some("500 gram"));
}

#[test]
fn get_spec_accepts_mixed_case_api_name() {
    let code = r#"
spec myspec
data x: number -> suggest 7
rule r: x
"#;
    let plan = document::load_ok(code).plan("MySpec").unwrap();
    assert_eq!(plan.show("2026").unwrap().declaration.name, "myspec");
}

#[test]
fn duplicate_data_names_differing_only_by_case_rejected() {
    let code = r#"
spec s
data age: number
data Age: number
"#;
    let mut engine = lemma_engine::Engine::new();
    let msg = document::plan_all(&mut engine, code)
        .expect_err("expected failure")
        .to_string();
    assert!(
        msg.to_lowercase().contains("duplicate") || msg.to_lowercase().contains("already used"),
        "expected duplicate data error, got: {msg}"
    );
}

#[test]
fn format_source_lowercases_identifiers() {
    let source = r#"spec Test
data Price: number -> suggest 1
rule Total: price
"#;
    let formatted = lemma_engine::formatting::format_source(
        source,
        lemma_engine::parsing::source::SourceType::Volatile,
    )
    .expect("format succeeds");
    assert!(formatted.contains("spec test"));
    assert!(formatted.contains("data price"));
    assert!(formatted.contains("rule total"));
}

#[test]
fn conversion_target_matches_declared_unit_case() {
    let answer = document::evaluate(
        "spec parcel
data mass: measure -> unit gram: 1
data weight: 500 gram
rule total: weight as Gram",
        "parcel",
    );
    assert_eq!(answer["total"].format(), Some("500 gram"));
}

#[test]
fn both_literal_range_endpoints_match_declared_unit_case() {
    let answer = document::evaluate(
        "spec parcel
data mass: measure -> unit gram: 1
data band: 1 Gram...5 GRAM
rule light: lower band
rule heavy: upper band",
        "parcel",
    );
    assert_eq!(answer["light"].format(), Some("1 gram"));
    assert_eq!(answer["heavy"].format(), Some("5 gram"));
}

#[test]
fn declaration_spelling_survives_references_and_case_only_edits() {
    let source = "spec Mortgage
data AnnualIncome: number
data Energy: measure -> unit kWh: 1
rule MaximumLoan: annualincome * 4.5
rule Eligible: MAXIMUMLOAN >= 500000
rule Usage: 5 KWH";
    let mut engine = lemma_engine::Engine::new();
    engine.load(("loans.lemma", source)).unwrap();
    let original = engine.plan("MORTGAGE").unwrap();
    let spec = original.show("2026").unwrap();
    assert_eq!(
        serde_json::to_value(spec).unwrap()["declared"],
        serde_json::json!({
            "name":"Mortgage", "data":{"annualincome":"AnnualIncome","energy":"Energy"},
            "rules":{"maximumloan":"MaximumLoan","eligible":"Eligible","usage":"Usage"},
            "units":{"energy":{"kwh":"kWh"}}
        })
    );
    for key in ["AnnualIncome", "annualincome", "ANNUALINCOME"] {
        let mut data = lemma_engine::Data::new();
        data.extend([(key, 120000.into())]);
        let answer = engine.evaluate("Mortgage", "2026", "2026", data).unwrap();
        assert_eq!(answer["maximumloan"], 540000);
        assert_eq!(answer["eligible"].format(), Some("true"));
    }
    engine
        .replace("loans.lemma", &source.to_ascii_lowercase())
        .unwrap();
    let revised = engine.plan("Mortgage").unwrap();
    let version = revised.show("2026").unwrap();
    assert_eq!(version.declaration.name, "mortgage");
    assert!(version.declared_names().is_empty());
    assert_eq!(spec.declared_names().name.as_deref(), Some("Mortgage"));
    let data = lemma_engine::data! {"AnnualIncome":120000};
    let answer = engine.evaluate("Mortgage", "2026", "2026", data).unwrap();
    assert_eq!(answer["maximumloan"], 540000);
}
