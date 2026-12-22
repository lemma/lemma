#![cfg(feature = "compiler")]

#[path = "support/document.rs"]
pub mod document;

#[test]
fn uses_lemma_std_duration_typedef_and_literals() {
    let code = r#"spec consumer
uses lemma std
data age: std.duration
rule hour: age as hour"#;
    let answer = document::load_ok(code)
        .evaluate(
            "consumer",
            "2026-03-07",
            "2026-03-07",
            lemma_engine::data! {"age":lemma_engine::InputValue::Amount(90.into(),"minute".into())},
        )
        .expect("evaluate");
    document::assert_amount(&answer["hour"], "hour", 3, 2);
}

#[test]
fn uses_lemma_std_length_and_duration_units_for_compound_cast() {
    let code = r#"spec speed_test
uses lemma std
data velocity: measure -> unit mps: meter/second
data dist: 100 meter
data secs: 20 second
rule speed: (dist / secs) as mps"#;
    let out = document::formatted(code, "speed_test", "speed");
    assert_eq!(out, "5 mps");
}

#[test]
fn plural_duration_unit_is_unknown() {
    let combined = document::file_error(
        r#"spec bad
uses lemma std
rule x: 1 hours"#,
        "plural_hours.lemma",
    );
    assert!(
        !combined.is_empty(),
        "expected planning error for plural hours, got: {combined:?}"
    );
}

#[test]
fn british_metre_unit_is_unknown() {
    let combined = document::file_error(
        r#"spec bad
uses lemma std
rule x: 1 metre"#,
        "british_metre.lemma",
    );
    assert!(
        !combined.is_empty(),
        "expected planning error for metre, got: {combined:?}"
    );
}

#[test]
fn american_meter_converts() {
    let out = document::formatted(
        r#"spec length_test
uses lemma std
rule x: 1000 millimeter as meter"#,
        "length_test",
        "x",
    );
    assert_eq!(out, "1 meter");
}

#[test]
fn inch_as_centimeter() {
    let out = document::formatted(
        r#"spec imperial_length
uses lemma std
rule x: 1 inch as centimeter"#,
        "imperial_length",
        "x",
    );
    assert_eq!(out, "2.54 centimeter");
}

#[test]
fn pound_as_kilogram() {
    let out = document::formatted(
        r#"spec imperial_mass
uses lemma std
rule x: 1 pound as kilogram"#,
        "imperial_mass",
        "x",
    );
    assert_eq!(out, "0.45359237 kilogram");
}

#[test]
fn liter_as_milliliter() {
    let out = document::formatted(
        r#"spec volume_test
uses lemma std
rule x: 1 liter as milliliter"#,
        "volume_test",
        "x",
    );
    assert_eq!(out, "1000 milliliter");
}

#[test]
fn mass_times_accel_as_newton() {
    let out = document::formatted(
        r#"spec force_test
uses lemma std
data acceleration: measure -> unit mps2: meter/second^2
data m: 10 kilogram
data a: 5 mps2
rule f: (m * a) as newton"#,
        "force_test",
        "f",
    );
    assert_eq!(out, "50 newton");
}

#[test]
fn kilowatt_as_watt() {
    let out = document::formatted(
        r#"spec power_test
uses lemma std
rule x: 1 kilowatt as watt"#,
        "power_test",
        "x",
    );
    assert_eq!(out, "1000 watt");
}

#[test]
fn byte_as_bit() {
    let out = document::formatted(
        r#"spec info_test
uses lemma std
rule x: 1 byte as bit"#,
        "info_test",
        "x",
    );
    assert_eq!(out, "8 bit");
}

#[test]
fn kilobyte_as_bit() {
    let out = document::formatted(
        r#"spec info_test
uses lemma std
rule x: 1 kilobyte as bit"#,
        "info_test",
        "x",
    );
    assert_eq!(out, "8000 bit");
}

#[test]
fn megabyte_differs_from_mebibyte() {
    let mb = document::formatted(
        r#"spec info_test
uses lemma std
rule x: 1 megabyte as byte"#,
        "info_test",
        "x",
    );
    let mib = document::formatted(
        r#"spec info_test
uses lemma std
rule x: 1 mebibyte as byte"#,
        "info_test",
        "x",
    );
    assert_eq!(mb, "1000000 byte");
    assert_eq!(mib, "1048576 byte");
}

#[test]
fn show_lists_stdlib_typedefs_in_types() {
    let plan = lemma_engine::Engine::new()
        .plan(("lemma", "std"))
        .expect("show lemma std");
    let spec = plan.show("2026").unwrap();
    assert!(spec.declaration.global);
    assert!(spec.declaration.rules.is_empty());
    let fields = spec
        .declaration
        .data
        .iter()
        .map(|field| field.reference.name.as_str())
        .collect::<Vec<_>>();
    assert!(!fields.contains(&"now"));
    let expected = [
        "duration",
        "length",
        "mass",
        "force",
        "pressure",
        "energy",
        "power",
        "frequency",
        "area",
        "volume",
        "information",
        "charge",
        "voltage",
        "resistance",
        "capacitance",
        "temperature",
        "current",
        "substance",
        "luminous_intensity",
        "calendar",
    ];
    for name in expected {
        assert!(fields.contains(&name), "missing {name} in std");
        assert!(
            spec.source.contains(&format!("data {name}: measure")),
            "missing {name} in std source"
        );
    }
}

#[test]
fn uses_lemma_std_kelvin_temperature() {
    let display = document::formatted(
        r#"spec temp
uses lemma std
rule r: 300 kelvin"#,
        "temp",
        "r",
    );
    assert_eq!(display, "300 kelvin");
}

#[test]
fn uses_lemma_calendar_does_not_resolve_standalone_spec() {
    let code = r#"spec bad
uses lemma calendar
rule x: 1 year"#;
    let combined = document::file_error(code, "bad.lemma");
    assert!(
        !combined.is_empty(),
        "expected planning error for uses lemma calendar, got: {combined:?}"
    );
}

#[test]
fn bare_uses_lemma_without_units_does_not_resolve_stdlib() {
    let code = r#"spec bad
uses lemma
rule x: 1 hour"#;
    let combined = document::file_error(code, "bad.lemma");
    assert!(
        !combined.is_empty(),
        "expected planning error for bare uses lemma, got: {combined:?}"
    );
}
