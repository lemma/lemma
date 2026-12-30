#![cfg(feature = "compiler")]

#[path = "support/document.rs"]
pub mod document;
fn bps_spec() -> &'static str {
    r#"
spec s
data r: ratio
  -> unit basis_points: 10000
  -> minimum 500 basis_points
  -> maximum 10000 basis_points
rule out: r
"#
}
#[test]
fn ratio_minimum_custom_unit_loads_with_canonical_bounds() {
    let plan = document::load_ok(bps_spec()).plan("s").unwrap();
    assert_eq!(
        plan.bounds("2026", "r")
            .unwrap()
            .iter()
            .map(ToString::to_string)
            .collect::<Vec<_>>(),
        ["minimum: 500 basis_points", "maximum: 10000 basis_points"]
    );
}

#[test]
fn ratio_bare_minimum_rejected_at_load() {
    assert_eq!(
        document::load_err(
            r#"
spec s
data r: ratio -> minimum 0
rule out: r
"#
        ),
        "source-1.lemma:22..34: Cannot compare ratio and number."
    );
}

#[test]
fn ratio_bare_default_rejected_at_load() {
    assert_eq!(
        document::load_err(
            r#"
spec s
data r: ratio -> suggest 0.015
rule out: r
"#
        ),
        "source-1.lemma:22..38: suggestion data type mismatch: expected a ratio"
    );
}

#[test]
fn ratio_bare_maximum_rejected_at_load() {
    assert_eq!(
        document::load_err(
            r#"
spec s
data r: ratio -> maximum 1
rule out: r
"#
        ),
        "source-1.lemma:22..34: Cannot compare ratio and number."
    );
}

#[test]
fn ratio_bare_with_rejected_at_load() {
    assert_eq!(
        document::load_err(
            r#"
spec s
data r: ratio -> default 0.5
rule out: r
"#
        ),
        "source-1.lemma:8..36: fallback data type mismatch: expected a ratio"
    );
}

#[test]
fn ratio_default_percent_loads() {
    let plan = document::load_ok(
        r#"
spec s
data r: ratio -> suggest 1.5%
rule out: r
"#,
    )
    .plan("s")
    .unwrap();
    assert_eq!(
        lemma_engine::parsing::AsLemmaSource(&plan.show("2026").unwrap().declaration.data[0].value)
            .to_string(),
        "ratio -> suggest 1.5%"
    );
}

#[test]
fn ratio_minimum_percent_constraint_loads() {
    let plan = document::load_ok(
        r#"
spec s
data r: ratio -> minimum 10% -> maximum 100%
rule out: r
"#,
    )
    .plan("s")
    .unwrap();
    assert_eq!(
        plan.bounds("2026", "r")
            .unwrap()
            .iter()
            .map(ToString::to_string)
            .collect::<Vec<_>>(),
        ["minimum: 10%", "maximum: 100%"]
    );
}

#[test]
fn ratio_minimum_custom_unit_override_enforced() {
    let a = document::load_ok(bps_spec())
        .evaluate(
            "s",
            "2026",
            "2026",
            lemma_engine::data! {"r":"400 basis_points"},
        )
        .unwrap();
    let v = a["out"].violations();
    assert_eq!(v.len(), 1);
    assert_eq!(v[0].path, "r");
    assert_eq!(v[0].requirement, lemma_engine::Requirement::Minimum);
    assert_eq!(
        v[0].message.as_deref(),
        Some("The value is below the minimum")
    );
}

#[test]
fn ratio_default_custom_unit_loads() {
    let plan = document::load_ok(
        r#"
spec s
data r: ratio
  -> unit basis_points: 10000
  -> suggest 500 basis_points
rule out: r
"#,
    )
    .plan("s")
    .unwrap();
    assert_eq!(
        lemma_engine::parsing::AsLemmaSource(&plan.show("2026").unwrap().declaration.data[0].value)
            .to_string(),
        "ratio -> unit basis_points: 10000 -> suggest 500 basis_points"
    );
}

#[test]
fn ratio_minimum_custom_unit_override_accepts_at_bound() {
    use lemma_engine::{data, Engine, Value};
    let mut engine = Engine::new();
    engine
        .load(("ratio_constraints.lemma", bps_spec()))
        .unwrap();
    let answer = engine
        .evaluate("s", "2026", "2026", data! {"r":"500 basis_points"})
        .expect("500 basis_points meets the minimum");
    let result = &answer["out"];
    assert!(result.violations().is_empty());
    let Some(Value::Ratio(ratio)) = result.explain().root().unwrap().value() else {
        panic!("expected a ratio")
    };
    assert!(Value::Number(ratio) == rust_decimal::Decimal::new(5, 2));
}
