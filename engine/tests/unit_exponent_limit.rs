#![cfg(feature = "compiler")]

//! The written exponent limit applies to one unit expression.
//! Composing valid units can produce dimensions with larger exponents.

#[path = "support/document.rs"]
pub mod document;

#[test]
fn written_exponent_above_limit_is_rejected() {
    let joined = document::load_err(
        r#"
spec physics
data length: measure
  -> unit meter: 1
data hyper: measure
  -> unit hyper_meter: meter^65
"#,
    );
    assert_eq!(joined, "source-1.lemma:6:24: Unit 'meter' exceeds the maximum unit exponent of 64 in this unit expression");
}

#[test]
fn written_exponent_far_above_i32_product_range_is_rejected() {
    let joined = document::load_err(
        r#"
spec physics
data length: measure
  -> unit meter: 1
data hyper: measure
  -> unit hyper_meter: meter^1000000000
data hyper_cubed: measure
  -> unit hyper_meter_cubed: hyper_meter^3
data a: 2 hyper_meter_cubed
rule r: a * a
"#,
    );
    assert_eq!(joined, "source-1.lemma:6:24: Unit 'meter' exceeds the maximum unit exponent of 64 in this unit expression");
}

#[test]
fn repeated_factor_summing_above_limit_is_rejected() {
    let joined = document::load_err(
        r#"
spec physics
data length: measure
  -> unit meter: 1
data hyper: measure
  -> unit hyper_meter: meter^40 * meter^40
"#,
    );
    assert_eq!(joined, "source-1.lemma:6:35: Unit 'meter' exceeds the maximum unit exponent of 64 in this unit expression");
}

#[test]
fn compound_of_compound_preserves_the_expanded_exponent() {
    let code = r#"
spec physics
data length: measure
  -> unit meter: 1
data hyper: measure
  -> unit hyper_meter: meter^32
data hyper_cubed: measure
  -> unit hyper_meter_cubed: hyper_meter^3
"#;
    let plan = document::load_ok(code).plan("physics", "2026").unwrap();
    assert_eq!(plan.units("hyper_cubed").unwrap(), ["hyper_meter_cubed"]);
    let product = format!("{code}rule volume: 2 hyper_meter * 2 hyper_meter * 2 hyper_meter\n");
    assert_eq!(
        document::formatted(&product, "physics", "volume"),
        "8 hyper_meter_cubed"
    );
}

#[test]
fn rule_products_doubling_exponent_require_named_result_types() {
    let joined = document::load_err(
        r#"
spec physics
data length: measure
  -> unit meter: 1
data side: 2 meter
rule e2: side * side
rule e4: e2 * e2
rule e8: e4 * e4
rule e16: e8 * e8
rule e32: e16 * e16
rule e64: e32 * e32
rule e128: e64 * e64
"#,
    );
    assert_eq!(joined, "source-1.lemma:82..93: anonymous intermediate at rule boundary: declare a measure with matching units");
}

#[test]
fn exponent_at_limit_evaluates() {
    let code = r#"
spec physics
data length: measure
  -> unit meter: 1
data hyper: measure
  -> unit hyper_meter: meter^32
data hyper_squared: measure
  -> unit hyper_meter_squared: meter^64
data a: 2 hyper_meter
rule squared: a * a
"#;
    assert_eq!(
        document::formatted(code, "physics", "squared"),
        "4 hyper_meter_squared"
    );
}
