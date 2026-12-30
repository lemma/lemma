#![cfg(feature = "compiler")]

//! The written exponent limit applies to one unit expression.
//! It is also the limit of the exponents of a dimension, however units are composed.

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
  -> unit hyper_meter: meter^1025
"#,
    );
    assert_eq!(joined, "source-1.lemma:6:24: Unit 'meter' exceeds the maximum unit exponent of 1024 in this unit expression");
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
    assert_eq!(joined, "source-1.lemma:6:24: Unit 'meter' exceeds the maximum unit exponent of 1024 in this unit expression");
}

#[test]
fn repeated_factor_summing_above_limit_is_rejected() {
    let joined = document::load_err(
        r#"
spec physics
data length: measure
  -> unit meter: 1
data hyper: measure
  -> unit hyper_meter: meter^600 * meter^600
"#,
    );
    assert_eq!(joined, "source-1.lemma:6:36: Unit 'meter' exceeds the maximum unit exponent of 1024 in this unit expression");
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
    let plan = document::load_ok(code).plan("physics").unwrap();
    assert_eq!(
        plan.units("2026", "hyper_cubed").unwrap(),
        ["hyper_meter_cubed"]
    );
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
  -> unit hyper_meter: meter^512
data hyper_squared: measure
  -> unit hyper_meter_squared: meter^1024
data a: 2 hyper_meter
rule squared: a * a
"#;
    assert_eq!(
        document::formatted(code, "physics", "squared"),
        "4 hyper_meter_squared"
    );
}

#[test]
fn composed_exponent_above_limit_is_rejected() {
    let source = |power: i32| {
        format!(
            r#"
spec physics
data length: measure
  -> unit meter: 1
data hyper: measure
  -> unit hyper_meter: meter^512
data hyper_power: measure
  -> unit hyper_meter_power: hyper_meter^{power}
data a: 1 hyper_meter_power
rule r: a
"#
        )
    };
    assert_eq!(
        document::formatted(source(2), "physics", "r"),
        "1 hyper_meter_power"
    );
    let joined = document::load_err(source(3));
    assert_eq!(
        joined,
        "source-1.lemma:107..175: The measure has an invalid dimension or depends on itself."
    );
}
