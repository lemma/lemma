#![cfg(feature = "compiler")]

#[path = "support/document.rs"]
pub mod document;

#[test]
fn test_missing_uses_for_data_reference_fails() {
    let mut engine = lemma_engine::Engine::new();
    engine
        .load((
            "money.lemma",
            r#"
spec money
data salary: number
"#,
        ))
        .unwrap();
    let e = engine
        .load(
            r#"
spec test
with salary: money.salary
rule total: salary
"#,
        )
        .unwrap_err();
    assert_eq!(e.to_string(),"source-2.lemma:3:1: Standalone `with alias.field: value` is not allowed Use `uses alias: spec -> with field: value`");
}

#[test]
fn test_type_system_with_imports_and_extensions() {
    let mut engine = lemma_engine::Engine::new();
    engine
        .load((
            "age.lemma",
            r#"
spec age
data age: number
  -> minimum 0
  -> maximum 150
"#,
        ))
        .unwrap();
    engine
        .load((
            "test_types.lemma",
            r#"
spec test_types

uses age_spec: age
data age: age_spec.age

data adult_age: age
  -> minimum 21

data twenties: adult_age -> maximum 30

rule total: age + adult_age + twenties
"#,
        ))
        .unwrap();
    let plan = engine.plan("test_types").unwrap();
    assert_eq!(plan.show("2026").unwrap().declaration.name, "test_types");
    let a = plan
        .evaluate(
            "2026",
            "2026",
            lemma_engine::data! {"age":25,"adult_age":30,"twenties":25},
        )
        .unwrap();
    assert_eq!(a["total"], 80);
}

#[test]
fn test_import_literal_number_via_from_dependency_spec() {
    let a = document::load_ok(
        r#"
spec constants
data pi: 3.14

spec finance
uses constants
data pi: constants.pi
rule x: pi
"#,
    )
    .evaluate(
        "finance",
        "2026",
        "2026",
        lemma_engine::data! {"pi":rust_decimal::Decimal::new(314,2)},
    )
    .unwrap();
    assert_eq!(a["x"].format(), Some("3.14"));
}

#[test]
fn test_measure_type_default_before_unit_declarations() {
    let plan = document::load_ok(
        r#"
        spec pricing
        data money: measure
          -> suggest 4 eur
          -> unit eur: 1
          -> unit usd: 0.84
        data price: money
        rule doubled: price * 2
    "#,
    )
    .plan("pricing")
    .unwrap();
    assert_eq!(
        plan.primitive("2026", "price"),
        Some(lemma_engine::parsing::PrimitiveKind::Measure)
    );
    assert_eq!(plan.measure_name("2026", "price"), Some("money"));
    assert_eq!(plan.units("2026", "price").unwrap(), ["eur", "usd"]);
    assert_eq!(
        plan.suggestion("2026", "price").unwrap().to_string(),
        "4 eur"
    );
    let a = plan
        .evaluate("2026", "2026", lemma_engine::data! {})
        .unwrap();
    assert_eq!(document::present_paths(&a, "doubled"), ["price"]);
}

#[test]
fn test_measure_type_default_after_unit_declarations() {
    let plan = document::load_ok(
        r#"
        spec pricing
        data money: measure
          -> unit eur: 1
          -> unit usd: 0.84
          -> suggest 4 eur
        rule doubled: money * 2
    "#,
    )
    .plan("pricing")
    .unwrap();
    assert_eq!(
        plan.primitive("2026", "money"),
        Some(lemma_engine::parsing::PrimitiveKind::Measure)
    );
    assert_eq!(plan.measure_name("2026", "money"), Some("money"));
    assert_eq!(plan.units("2026", "money").unwrap(), ["eur", "usd"]);
    assert_eq!(
        plan.suggestion("2026", "money").unwrap().to_string(),
        "4 eur"
    );
    let a = plan
        .evaluate("2026", "2026", lemma_engine::data! {})
        .unwrap();
    assert_eq!(document::present_paths(&a, "doubled"), ["money"]);
}

#[test]
fn test_show_returns_data_in_definition_order() {
    let plan = document::load_ok(
        r#"
        spec ordering
        data zebra: number
        data alpha: number
        data middle: number
        rule total: zebra + alpha + middle
    "#,
    )
    .plan("ordering")
    .unwrap();
    assert_eq!(
        plan.show("2026")
            .unwrap()
            .declaration
            .data
            .iter()
            .map(|d| d.reference.name.as_str())
            .collect::<Vec<_>>(),
        ["zebra", "alpha", "middle"]
    );
}

#[test]
fn test_run_returns_data_in_definition_order() {
    let a = document::load_ok(
        r#"
        spec ordering
        data zebra: number
        data alpha: number
        data middle: number
        rule total: zebra + alpha + middle
    "#,
    )
    .evaluate("ordering", "2026", "2026", lemma_engine::data! {})
    .unwrap();
    assert_eq!(
        document::present_paths(&a, "total"),
        ["zebra", "alpha", "middle"]
    );
}

#[test]
fn test_show_splits_prefilled_literal_and_suggestion() {
    let plan = document::load_ok(
        r#"
        spec defaults
        data quantity: number -> suggest 10
        data name: text
        data price: 99
        rule total: quantity * price
        rule label: name
    "#,
    )
    .plan("defaults")
    .unwrap();
    assert_eq!(
        plan.suggestion("2026", "quantity").unwrap().to_string(),
        "10"
    );
    assert!(plan.suggestion("2026", "price").is_none());
    assert!(plan.suggestion("2026", "name").is_none());
    let a = plan
        .evaluate("2026", "2026", lemma_engine::data! {})
        .unwrap();
    assert_eq!(a["price"], 99);
    assert_eq!(document::present_paths(&a, "total"), ["quantity"]);
    assert_eq!(document::present_paths(&a, "label"), ["name"]);
}

#[test]
fn test_show_measure_default_is_value() {
    let plan = document::load_ok(
        r#"
        spec salary
        data money: measure
          -> unit eur: 1
          -> unit usd: 0.84
          -> suggest 3000 eur
        data salary: money
        rule doubled: salary * 2
    "#,
    )
    .plan("salary")
    .unwrap();
    assert_eq!(
        plan.primitive("2026", "salary"),
        Some(lemma_engine::parsing::PrimitiveKind::Measure)
    );
    assert_eq!(plan.units("2026", "salary").unwrap(), ["eur", "usd"]);
    assert_eq!(
        plan.suggestion("2026", "salary").unwrap().to_string(),
        "3000 eur"
    );
    let a = plan
        .evaluate("2026", "2026", lemma_engine::data! {})
        .unwrap();
    assert_eq!(document::present_paths(&a, "doubled"), ["salary"]);
}

#[test]
fn test_typedef_default_inherits_through_extension_chain() {
    let plan = document::load_ok(
        r#"
            spec chain
            data money: measure
              -> unit eur: 1
              -> suggest 4 eur
            data price: money
            data final_price: price
            rule doubled: final_price * 2
            "#,
    )
    .plan("chain")
    .unwrap();
    assert_eq!(
        plan.primitive("2026", "final_price"),
        Some(lemma_engine::parsing::PrimitiveKind::Measure)
    );
    assert_eq!(plan.units("2026", "final_price").unwrap(), ["eur"]);
    assert_eq!(
        plan.suggestion("2026", "final_price").unwrap().to_string(),
        "4 eur"
    );
    let a = plan
        .evaluate("2026", "2026", lemma_engine::data! {})
        .unwrap();
    assert_eq!(document::present_paths(&a, "doubled"), ["final_price"]);
}

#[test]
fn child_measure_cannot_change_inherited_unit_factor() {
    assert_eq!(
        document::file_error(
            r#"
            spec money_type
            data money: measure
              -> unit eur: 1.00
              -> unit usd: 0.91
            data price: money
              -> unit usd: 1.00
            "#,
            "units.lemma"
        ),
        "units.lemma:169..186: cannot redefine inherited unit usd"
    );
}

#[test]
fn child_measure_may_add_new_unit() {
    let a = document::load_ok(
        r#"
            spec money_type
            data money: measure
              -> unit eur: 1.00
            data price: money
              -> unit usd: 0.91
            data amount: 100 usd
            rule r: amount as eur
            "#,
    )
    .evaluate("money_type", "2026", "2026", lemma_engine::data! {})
    .unwrap();
    assert_eq!(a["r"].format(), Some("91 eur"));
}
