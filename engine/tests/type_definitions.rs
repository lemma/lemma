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
        "units.lemma:169..186: The unit 'usd' is inherited. Choose a different unit name."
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

#[test]
fn type_path_with_an_empty_name_is_a_parse_error() {
    for path in ["units.", "units..second", ".second", "units. list"] {
        let source = format!("spec storage\nuses lemma units\ndata retention: {path}\n");
        let error = lemma_engine::Engine::new()
            .load(source.as_str())
            .err()
            .unwrap_or_else(|| panic!("`{path}` must not parse"));
        assert!(
            matches!(error, lemma_engine::Error::Parse(_)),
            "`{path}`: {error}"
        );
    }
}

use lemma_engine::parsing::PrimitiveKind;

fn bounds(code: &str, spec: &str, data: &str) -> Vec<String> {
    let plan = document::load_ok(code).plan(spec).expect("plan");
    plan.bounds("2026", data)
        .expect("static bounds")
        .iter()
        .map(ToString::to_string)
        .collect()
}

#[test]
fn every_primitive_is_a_type() {
    let kinds = [
        ("boolean", PrimitiveKind::Boolean),
        ("measure -> unit eur: 1", PrimitiveKind::Measure),
        ("a1 range", PrimitiveKind::MeasureRange),
        ("number", PrimitiveKind::Number),
        ("number range", PrimitiveKind::NumberRange),
        ("ratio", PrimitiveKind::Ratio),
        ("ratio range", PrimitiveKind::RatioRange),
        ("text", PrimitiveKind::Text),
        ("date", PrimitiveKind::Date),
        ("date range", PrimitiveKind::DateRange),
        ("time", PrimitiveKind::Time),
        ("time range", PrimitiveKind::TimeRange),
    ];
    let mut code = "spec primitives\n".to_owned();
    for (index, (name, _)) in kinds.iter().enumerate() {
        code.push_str(&format!("data a{index}: {name}\n"));
    }
    let plan = document::load_ok(code).plan("primitives").expect("plan");
    for (index, (name, kind)) in kinds.into_iter().enumerate() {
        assert_eq!(
            plan.primitive("2026", &format!("a{index}")),
            Some(kind),
            "{name}"
        );
    }
}

#[test]
fn number_type_keeps_its_name_and_bounds() {
    assert_eq!(
        bounds(
            "spec test\ndata age: number -> minimum 0 -> maximum 150",
            "test",
            "age"
        ),
        ["minimum: 0", "maximum: 150"]
    );
    assert_eq!(
        bounds(
            "spec test\ndata dice: number -> minimum 0 -> maximum 6",
            "test",
            "dice"
        ),
        ["minimum: 0", "maximum: 6"]
    );
}

#[test]
fn duplicate_type_is_rejected() {
    assert_eq!(
        document::load_err("spec test\ndata money: number\ndata money: number"),
        "source-1.lemma:29..47: Property 'money' is already declared.\nsource-1.lemma:10..28: First declaration"
    );
}

#[test]
fn child_measure_type_keeps_its_name_and_adds_its_unit() {
    let code = r#"spec test
data length: measure
  -> unit meter: 1
data road_length: length
  -> unit kilometer: 1000
rule road: 2 kilometer as meter"#;
    let plan = document::load_ok(code).plan("test").expect("plan");
    assert_eq!(plan.units("2026", "length").unwrap(), ["meter"]);
    assert_eq!(
        plan.units("2026", "road_length").unwrap(),
        ["meter", "kilometer"]
    );
    assert_eq!(document::formatted(code, "test", "road"), "2000 meter");
}

#[test]
fn measure_type_with_units_and_a_minimum() {
    let code = "spec test\ndata money: measure -> unit eur: 1.0 -> unit usd: 1.18 -> minimum 0 eur";
    assert_eq!(bounds(code, "test", "money"), ["minimum: 0 eur"]);
    let plan = document::load_ok(code).plan("test").expect("plan");
    assert_eq!(plan.units("2026", "money").unwrap(), ["eur", "usd"]);
}

#[test]
fn number_type_with_a_precision() {
    assert_eq!(
        bounds(
            "spec test\ndata price: number -> precision 0.01 -> minimum 0",
            "test",
            "price"
        ),
        ["precision: 0.01", "minimum: 0"]
    );
    assert_eq!(
        bounds(
            "spec test\ndata precise_number: number -> precision 0.0001",
            "test",
            "precise_number"
        ),
        ["precision: 0.0001"]
    );
}

#[test]
fn ratio_type_with_bounds_and_a_suggestion() {
    let code = "spec test\ndata percentage: ratio -> minimum 0% -> maximum 100% -> suggest 50%";
    assert_eq!(
        bounds(code, "test", "percentage"),
        ["minimum: 0%", "maximum: 100%"]
    );
    let plan = document::load_ok(code).plan("test").expect("plan");
    assert_eq!(
        plan.suggestion("2026", "percentage").unwrap().to_string(),
        "50%"
    );
}

#[test]
fn units_of_a_measure_and_its_extension_share_one_family() {
    let code = r#"spec test
data money: measure -> unit eur: 1
data money2: money -> unit usd: 1.24
rule in_eur: 100 usd as eur
rule in_usd: 124 eur as money2.usd"#;
    let plan = document::load_ok(code).plan("test").expect("plan");
    assert_eq!(plan.units("2026", "money").unwrap(), ["eur"]);
    assert_eq!(plan.units("2026", "money2").unwrap(), ["eur", "usd"]);
    assert_eq!(document::formatted(code, "test", "in_eur"), "124 eur");
    assert_eq!(document::formatted(code, "test", "in_usd"), "100 usd");
}

#[test]
fn unknown_parent_type_is_rejected() {
    for (declaration, name) in [
        ("nonexistent_type -> minimum 0", "nonexistent_type"),
        ("choice -> option \"a\"", "choice"),
    ] {
        let code = format!("spec test\ndata invalid: {declaration}");
        assert_eq!(
            document::load_planning_err(&code),
            format!(
                "source-1.lemma:10..{}: Unknown data type '{name}'.",
                code.len()
            )
        );
    }
}

#[test]
fn identical_redeclaration_of_an_inherited_unit_is_allowed() {
    let code = r#"spec test
data money: measure
  -> unit eur: 1
data money2: money
  -> unit eur: 1
data amount: money2 -> default 5 eur
rule doubled: amount * 2"#;
    let plan = document::load_ok(code).plan("test").expect("plan");
    assert_eq!(plan.units("2026", "money2").unwrap(), ["eur"]);
    assert_eq!(document::formatted(code, "test", "doubled"), "10 eur");
}

/// Every unit of an imported measure is in scope, sized by data of the import or not.
#[test]
fn an_import_brings_every_unit_of_its_measures() {
    let code = r#"spec units
data usd_per_eur: number
data mass: measure
  -> unit kilogram: 1
  -> unit gram: 0.001
  -> unit tonne: 1000
data money: measure
  -> unit eur: 1
  -> unit cent: 0.01
  -> unit usd: usd_per_eur

spec consumer
uses u: units
  -> with usd_per_eur: 0.8
rule mass: 2 tonne as kilogram
rule small: 2 kilogram as gram
rule price: 5 usd as eur
rule coins: 5 usd as cent
"#;
    for (rule, expected) in [
        ("mass", "2000 kilogram"),
        ("small", "2000 gram"),
        ("price", "4 eur"),
        ("coins", "400 cent"),
    ] {
        assert_eq!(
            document::formatted(code, "consumer", rule),
            expected,
            "{rule}"
        );
    }
}

/// Data typed by an imported measure declares no units, so the bare unit stays unambiguous.
#[test]
fn data_of_an_imported_measure_does_not_compete_for_its_unit() {
    let code = r#"spec units
data money: measure
  -> unit eur: 1
data mass: measure
  -> unit kg: 1
data price_per_weight: measure
  -> unit eur_per_kg: eur/kg

spec consumer
uses u: units
data starch_levy_per_kg: u.price_per_weight
  -> suggest 0.1 eur_per_kg
data amortization_per_kg: u.price_per_weight
  -> suggest 0.2 eur_per_kg
rule levy: 3 eur_per_kg
"#;
    let plan = document::load_ok(code).plan("consumer").expect("plan");
    assert_eq!(
        plan.measure_name("2026", "starch_levy_per_kg"),
        Some("price_per_weight")
    );
    assert_eq!(
        plan.suggestion("2026", "starch_levy_per_kg")
            .unwrap()
            .to_string(),
        "0.1 eur_per_kg"
    );
    assert_eq!(
        document::formatted(code, "consumer", "levy"),
        "3 eur_per_kg"
    );
}

#[test]
fn a_local_measure_does_not_hide_the_units_of_an_import_of_the_same_name() {
    let code = r#"spec std_units
data mass: measure
  -> unit kilogram: 1
  -> unit kilograms: 1
  -> unit gram: 0.001

spec s
uses u: std_units
data mass: measure
  -> unit kg: 1
  -> unit tonne: 1000
rule local: 2 tonne as kg
rule imported: 2 kilogram as gram
rule plural: 2000 gram as kilograms
"#;
    for (rule, expected) in [
        ("local", "2000 kg"),
        ("imported", "2000 gram"),
        ("plural", "2 kilograms"),
    ] {
        assert_eq!(document::formatted(code, "s", rule), expected, "{rule}");
    }
    let mixed = document::load_planning_err(&format!("{code}rule mixed: 2 tonne as gram\n"));
    assert_eq!(
        mixed,
        "source-1.lemma:292..307: Cannot convert '2 tonne as gram': units belong to different measure families with incompatible unit dimensions"
    );
}

#[test]
fn a_unit_imported_twice_from_one_version_is_not_ambiguous() {
    let code = r#"spec units_a
data duration: measure
  -> unit hour: 1

spec consumer
uses a: units_a
uses b: units_a
rule worked: 2 hour as hour as number
"#;
    assert_eq!(document::formatted(code, "consumer", "worked"), "2");
}

#[test]
fn a_unit_imported_from_two_versions_is_ambiguous() {
    let code = r#"spec units 2024-01-01
data duration: measure
  -> unit hour: 1

spec units 2025-01-01
data duration: measure
  -> unit hour: 60

spec consumer
uses a: units 2024-01-01
uses b: units 2025-01-01
rule smoke: true
"#;
    document::load_ok(code);
    let error = document::load_planning_err(&format!("{code}rule worked: 2 hour\n"));
    assert_eq!(
        error,
        "source-1.lemma:223..229: ambiguous unit hour, use a.duration.hour or b.duration.hour"
    );
}
