#![cfg(feature = "compiler")]

#[path = "support/document.rs"]
pub mod document;

#[test]
fn invalid_text_option_override_reports_a_violation() {
    let data = lemma_engine::data! {
        "sku": "tea",
        "size": "medium",
        "number_of_cups": 1,
        "has_loyalty_card": false,
        "age": 30
    };
    let a = document::load_ok(include_str!("fixtures/coffee_order.lemma"))
        .evaluate("coffee_order", "2026", "2026", data)
        .unwrap();
    let v = a["base_price"].violations();
    assert_eq!(v.len(), 1);
    assert_eq!(v[0].path, "sku");
    assert_eq!(v[0].requirement, lemma_engine::Requirement::Options);
    assert!(a["base_price"].value().is_none());
}

#[test]
fn below_minimum_number_override_reports_a_violation() {
    let data = lemma_engine::data! {
        "sku": "latte",
        "size": "medium",
        "number_of_cups": 1,
        "has_loyalty_card": false,
        "age": -5
    };
    let a = document::load_ok(include_str!("fixtures/coffee_order.lemma"))
        .evaluate("coffee_order", "2026", "2026", data)
        .unwrap();
    let v = a["age_discount"].violations();
    assert_eq!(v.len(), 1);
    assert_eq!(v[0].path, "age");
    assert_eq!(v[0].requirement, lemma_engine::Requirement::Minimum);
    assert!(a["age_discount"].value().is_none());
}

#[test]
fn multibyte_first_char_time_override_reports_invalid_time() {
    let engine = document::load_ok(
        r#"
spec s
data opens: time
rule opens_late: opens > 09:00
"#,
    );
    for value in ["é", "é10:00", "日12:00+01:00"] {
        let Err(lemma_engine::Error::InvalidValue { path, message }) = engine.evaluate(
            "s",
            "2026",
            "2026",
            lemma_engine::data! {"opens":lemma_engine::InputValue::Time(value.into())},
        ) else {
            panic!("expected invalid value")
        };
        assert_eq!(path, "opens");
        assert_eq!(message, format!("Invalid time format: '{value}'"));
    }
}

#[test]
fn unparsable_number_override_reports_a_violation() {
    let engine = document::load_ok(
        r#"
spec s
data age: number
rule doubled: age * 2
"#,
    );
    let a = engine
        .evaluate("s", "2026", "2026", lemma_engine::data! {"age":"twenty"})
        .unwrap();
    let v = a["doubled"].violations();
    assert_eq!(v.len(), 1);
    assert_eq!(v[0].path, "age");
    assert_eq!(v[0].requirement, lemma_engine::Requirement::Shape);
    assert!(a["doubled"].value().is_none());
}

#[test]
fn empty_measure_override_names_field_and_type() {
    let engine = document::load_ok(
        r#"
spec s
data mass: measure
  -> unit kilogram: 1
  -> unit gram: 0.001
data price: mass
rule total: price
"#,
    );
    for empty in ["", "   "] {
        let Err(lemma_engine::Error::InvalidValue { path, message }) =
            engine.evaluate("s", "2026", "2026", lemma_engine::data! {"price":empty})
        else {
            panic!("expected invalid value")
        };
        assert_eq!(path, "price");
        assert_eq!(message, "measure cannot be empty");
    }
}

#[test]
fn empty_number_override_reports_shape() {
    let engine = document::load_ok(
        r#"
spec s
data age: number
rule doubled: age * 2
"#,
    );
    let a = engine
        .evaluate("s", "2026", "2026", lemma_engine::data! {"age":"   "})
        .unwrap();
    let v = a["doubled"].violations();
    assert_eq!(v.len(), 1);
    assert_eq!(v[0].path, "age");
    assert_eq!(v[0].requirement, lemma_engine::Requirement::Shape);
    assert!(a["doubled"].value().is_none());
}

#[test]
fn below_minimum_typedecl_override_reports_a_violation() {
    let data = lemma_engine::data! {
        "desired_servings": 0,
        "original_servings": 4,
        "recipe_name": "chocolate_cake"
    };
    let a = document::load_ok(include_str!("fixtures/recipe_scaling.lemma"))
        .evaluate("recipe_scaling", "2026", "2026", data)
        .unwrap();
    let v = a["scaling_factor"].violations();
    assert_eq!(v.len(), 1);
    assert_eq!(v[0].path, "desired_servings");
    assert_eq!(v[0].requirement, lemma_engine::Requirement::Minimum);
    assert!(a["scaling_factor"].value().is_none());
}

#[test]
fn invalid_boolean_override_reports_a_violation() {
    let engine = document::load_ok(
        r#"
spec s
data active: boolean
rule flag: active
"#,
    );
    let a = engine
        .evaluate("s", "2026", "2026", lemma_engine::data! {"active":"maybe"})
        .unwrap();
    let v = a["flag"].violations();
    assert_eq!(v.len(), 1);
    assert_eq!(v[0].path, "active");
    assert_eq!(v[0].requirement, lemma_engine::Requirement::Shape);
    assert!(a["flag"].value().is_none());
}
