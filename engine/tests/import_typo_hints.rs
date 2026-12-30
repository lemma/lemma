#![cfg(feature = "compiler")]

//! Request errors suggest only an unambiguous open field on the receiving instance.

use lemma_engine::{data, Engine, Error};
fn load(engine: &mut Engine, code: &str) {
    engine.load(("t.lemma", code)).expect("load");
}

#[test]
fn misspelled_key_under_import_alias_suggests_in_body() {
    let mut engine = Engine::new();
    load(
        &mut engine,
        r#"
spec inner
data amount: number
rule doubled: amount * 2

spec outer
uses p: inner
rule total: p.doubled
"#,
    );
    let error = engine
        .evaluate("outer", "2026", "2026", data! {"p.amountt":5})
        .err()
        .expect("misspelled key must not supply amount");
    assert_eq!(
        engine
            .plan("outer")
            .unwrap()
            .input_kind("2026", "p.amountt")
            .unwrap_err()
            .diagnostics(),
        error.diagnostics()
    );
    assert!(
        matches!(&error, Error::UnknownInput{path,suggestion:Some(suggestion)} if path=="p.amountt" && suggestion=="p.amount"),
        "{error:?}"
    );
    assert_eq!(
        error.to_string(),
        "Unknown input path 'p.amountt'. Did you mean `p.amount`?"
    );
    let payload = &serde_json::to_value(error).unwrap()[0];
    assert_eq!(payload["code"], "unknown_input");
    assert_eq!(payload["details"]["path"], "p.amountt");
    assert_eq!(payload["details"]["suggestion"], "p.amount");
    let response = engine
        .evaluate("outer", "2026", "2026", data! {"p.amount":5})
        .unwrap();
    assert_eq!(response["total"], 10);
}

#[test]
fn ambiguous_siblings_and_sealed_inputs_are_not_suggested() {
    let mut engine = Engine::new();
    load(
        &mut engine,
        r#"
spec inner
data price: number
data prize: number
data tax: number

spec outer
uses p: inner -> with tax: 5
rule total: p.price + p.prize + p.tax
"#,
    );
    for name in ["p.prixe", "p.taxx"] {
        let mut data = lemma_engine::Data::new();
        data.insert(name, 5);
        assert!(
            matches!(engine.evaluate("outer","2026","2026",data),Err(Error::UnknownInput{path,suggestion:None}) if path==name)
        );
    }
}

#[test]
fn suggestion_keeps_the_row_position() {
    let mut engine = Engine::new();
    load(
        &mut engine,
        r#"
spec employee
data salary: number

spec team
uses employee
data staff: employee list
"#,
    );
    let error = engine
        .evaluate(
            "team",
            "2026",
            "2026",
            data! {"staff":[{"salary":15},{"salry":10}]},
        )
        .err()
        .expect("misspelled row field");
    assert_eq!(
        engine
            .plan("team")
            .unwrap()
            .input_kind_in_rows("2026", "staff.2.salry", &[1])
            .unwrap_err()
            .diagnostics(),
        error.diagnostics()
    );
    assert!(
        matches!(&error, Error::UnknownInput{path,suggestion:Some(suggestion)} if path=="staff.2.salry" && suggestion=="staff.2.salary"),
        "{error:?}"
    );
}

#[test]
fn already_supplied_leaf_is_not_suggested_in_either_order() {
    let mut engine = Engine::new();
    load(
        &mut engine,
        "spec inner\ndata amount: number\nspec outer\nuses p: inner",
    );
    for data in [
        data! {"p.amount":5,"p.amountt":6},
        data! {"p.amountt":6,"p.amount":5},
    ] {
        assert!(
            matches!(engine.evaluate("outer","2026","2026",data),Err(Error::UnknownInput{path,suggestion:None}) if path=="p.amountt")
        );
    }
}
