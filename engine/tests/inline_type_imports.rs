#![cfg(feature = "compiler")]

use lemma_engine::{data, Engine, Error, Value};
#[test]
fn test_inline_data_import() -> Result<(), Error> {
    let mut engine = Engine::new();

    // Define a type in one spec
    let age_spec = r#"
spec age
data age: number -> minimum 0 -> maximum 150
"#;

    // Use that type inline in another spec (without commands)
    let test_spec = r#"
spec test
uses age
data user_age: age.age
rule is_adult: user_age >= 18
"#;

    engine.load(("age.lemma", age_spec))?;
    engine.load(test_spec)?;
    let answer = engine.evaluate("test", "2026", "2026", data! {"user_age":25})?;
    assert!(matches!(
        answer["is_adult"].value(),
        Some(Value::Boolean(true))
    ));
    Ok(())
}

#[test]
fn test_inline_data_import_with_constraints() -> Result<(), Error> {
    let mut engine = Engine::new();

    // Define a type in one spec
    let age_spec = r#"
spec age
data age: number -> minimum 0 -> maximum 150
"#;

    // Declare slot with tighter constraint, then with from imported type
    let test_spec = r#"
spec test
uses age
data user_age: age.age -> maximum 120
rule is_senior: user_age >= 65
"#;

    engine.load(("age.lemma", age_spec))?;
    engine.load(test_spec)?;
    let answer = engine.evaluate("test", "2026", "2026", data! {"user_age":70})?;
    assert!(matches!(
        answer["is_senior"].value(),
        Some(Value::Boolean(true))
    ));
    Ok(())
}
