#![cfg(feature = "compiler")]

//! A `-> with` path through a pinned import steps through the pinned spec's own imports
//! at the pin, the instant its template is planned at, not at the consumer's instant.

use lemma_engine::{Engine, Error};
fn load(code: &str) -> Result<(), Error> {
    let mut engine = Engine::new();
    engine.load(("pinned_walk.lemma", code))?;
    engine.plan("app")?;
    Ok(())
}

#[test]
fn binding_through_a_pinned_import_resolves_nested_imports_at_the_pin() {
    load(
        r#"
spec leaf 2025-01-01
data x: number

spec leaf 2026-01-01
data y: number

spec mid 2025-01-01
uses j: leaf

spec app 2026-06-01
uses i: mid 2025-03-01 -> with j.x: 5
"#,
    )
    .expect("`i` is `mid` at 2025-03-01, whose `j` is `leaf` 2025-01-01, which has `x`");
}

#[test]
fn reference_through_a_pinned_import_resolves_nested_imports_at_the_pin() {
    load(
        r#"
spec leaf 2025-01-01
data x: number

spec leaf 2026-01-01
data y: number

spec mid 2025-01-01
uses j: leaf

spec app 2026-06-01
uses i: mid 2025-03-01
rule r: i.j.x
"#,
    )
    .expect("`i.j` is `leaf` 2025-01-01, which has `x`");
}

#[test]
fn reference_to_a_field_only_the_consumer_instant_has_is_rejected_through_the_pin() {
    let err = load(
        r#"
spec leaf 2025-01-01
data y: number

spec leaf 2026-01-01
data x: number

spec mid 2025-01-01
uses j: leaf

spec app 2026-06-01
uses i: mid 2025-03-01
rule r: i.j.x
"#,
    )
    .expect_err("`i.j` is `leaf` 2025-01-01, which has no `x`");

    assert_eq!(err.to_string(),"pinned_walk.lemma:160..165: Spec 'leaf effective 2025-01-01T00:00:00Z' has no property 'x' required by 'app effective 2026-06-01T00:00:00Z'.");
}

#[test]
fn binding_to_a_field_only_the_consumer_instant_has_is_rejected_through_the_pin() {
    let err = load(
        r#"
spec leaf 2025-01-01
data y: number

spec leaf 2026-01-01
data x: number

spec mid 2025-01-01
uses j: leaf

spec app 2026-06-01
uses i: mid 2025-03-01 -> with j.x: 5
"#,
    )
    .expect_err("`j` in `i` is `leaf` 2025-01-01, which has no `x`");

    assert_eq!(err.to_string(),"pinned_walk.lemma:155..166: Unknown input 'x' on leaf effective 2025-01-01T00:00:00Z. Did you mean `y`?");
}
