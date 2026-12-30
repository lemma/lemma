#![cfg(feature = "compiler")]

//! Runtime input shapes and units must agree with the inspected declaration.
use lemma_engine::parsing::{DataValue, ParentType, PrimitiveKind};
use lemma_engine::{data, Data, Engine, Error, InputValue, Requirement, Value};

const SPEC: &str = r#"
spec test
data money: measure
  -> unit eur: 1.00
  -> unit gbp: 1.20
data qty: number
data flag: boolean
data label: text
data share: ratio
data fares: money list
rule echo_qty: qty
rule echo_flag: flag
rule echo_label: label
rule echo_money: money
rule echo_share: share
rule echo_fares: fares
"#;

#[test]
fn evaluate_bindings_validate_against_show() {
    let mut engine = Engine::new();
    engine.load(SPEC).unwrap();
    let plan = engine.plan("test").unwrap();
    for (name, kind) in [
        ("qty", PrimitiveKind::Number),
        ("flag", PrimitiveKind::Boolean),
        ("label", PrimitiveKind::Text),
        ("money", PrimitiveKind::Measure),
        ("share", PrimitiveKind::Ratio),
    ] {
        assert_eq!(plan.primitive("2026", name), Some(kind));
        assert_eq!(plan.primitive("2026", &format!("echo_{name}")), Some(kind));
    }
    assert_eq!(plan.units("2026", "money").unwrap(), ["eur", "gbp"]);
    assert_eq!(
        plan.units("2026", "share").unwrap(),
        ["percent", "permille"]
    );
    let fares = plan
        .show("2026")
        .unwrap()
        .declaration
        .data
        .iter()
        .find(|field| field.reference.name == "fares")
        .unwrap();
    let DataValue::Definition {
        base: Some(ParentType::List { inner }),
        ..
    } = &fares.value
    else {
        panic!("fares must be a list")
    };
    assert_eq!(inner.to_string(), "money");
    let typed=plan.evaluate("2026", "2026", data!{"qty":3,"flag":true,"label":"hello","money":InputValue::Amount(84.into(),"eur".into()),"share":InputValue::Percent(50.into()),"fares":[InputValue::Amount(10.into(),"eur".into())]}).unwrap();
    assert_eq!(typed["echo_qty"], 3);
    assert!(matches!(
        typed["echo_flag"].value(),
        Some(Value::Boolean(true))
    ));
    assert!(matches!(typed["echo_label"].value(),Some(Value::Text(s)) if s=="hello"));
    assert_eq!(typed["echo_money"].format(), Some("84 eur"));
    assert_eq!(typed["echo_share"].format(), Some("50%"));
    assert!(matches!(
        typed["echo_fares"].value(),
        Some(Value::List { len: 1 })
    ));
    assert_eq!(typed.get("echo_fares.1").unwrap().format(), Some("10 eur"));
    let empty = plan
        .evaluate("2026", "2026", data! {"label":"","flag":false})
        .unwrap();
    assert!(matches!(empty["echo_label"].value(),Some(Value::Text(s)) if s.is_empty()));
    assert!(matches!(
        empty["echo_flag"].value(),
        Some(Value::Boolean(false))
    ));
    for (sample, expected) in [
        ("3", "3"),
        ("+3", "3"),
        ("-3", "-3"),
        (".5", "1/2"),
        ("5.", "5"),
        ("1_000", "1000"),
        ("1__0", "10"),
        ("1e3", "1000"),
        ("1E+3", "1000"),
        ("1e-3", "1/1000"),
        (" 3 ", "3"),
        (
            "1234567890123456789012345678",
            "1234567890123456789012345678",
        ),
        (
            "12345678901234567890123456789",
            "12345678901234567890123456789",
        ),
        (
            "0.1234567890123456789012345678",
            "1234567890123456789012345678/10000000000000000000000000000",
        ),
        (
            "0.12345678901234567890123456789",
            "12345678901234567890123456789/100000000000000000000000000000",
        ),
    ] {
        let answer = plan.evaluate("2026", "2026", data! {"qty":sample}).unwrap();
        let Some(Value::Number(actual)) = answer["echo_qty"].value() else {
            panic!("expected numeric input for {sample}")
        };
        assert_eq!(actual, expected.parse().unwrap(), "{sample}");
    }
    for (name, values) in [
        ("qty", &["_1", "1 000", "", "abc"][..]),
        ("flag", &["TRUE", " yes ", "maybe", "1"][..]),
    ] {
        for &sample in values {
            let mut input = Data::new();
            input.insert(name, sample);
            let answer = plan.evaluate("2026", "2026", input).unwrap();
            let failures = answer[format!("echo_{name}").as_str()].violations();
            assert_eq!(failures.len(), 1, "{sample}");
            assert_eq!(failures[0].path, name);
            assert_eq!(failures[0].requirement, Requirement::Shape);
        }
    }
    for sample in ["10 eur", "10  eur", "10eur"] {
        let answer = plan
            .evaluate("2026", "2026", data! {"money":sample})
            .unwrap();
        assert_eq!(answer["echo_money"].format(), Some("10 eur"));
    }
    for sample in ["50%", "50%%", "50 percent", "50 permille"] {
        let answer = plan
            .evaluate("2026", "2026", data! {"share":sample})
            .unwrap();
        assert!(matches!(
            answer["echo_share"].value(),
            Some(Value::Ratio(_))
        ));
    }
    for input in [
        data! {"money":"10 usd"},
        data! {"money":InputValue::Amount(5.into(),"usd".into())},
        data! {"share":"50 %"},
        data! {"share":"0.5"},
    ] {
        let error = plan
            .evaluate("2026", "2026", input)
            .err()
            .expect("invalid literal");
        assert!(
            matches!(&error,Error::InvalidValue{path,..} if matches!(path.as_str(),"money"|"share")),
            "{error:?}"
        );
    }
    let error = plan
        .evaluate("2026", "2026", data! {"money":[{"eur":"1","gbp":"2"}]})
        .err()
        .expect("a measure accepts a single unit");
    assert!(
        matches!(&error, Error::UnknownInput{path,suggestion:None} if path=="money.1.eur"),
        "{error:?}"
    );
    let answer = plan
        .evaluate("2026", "2026", data! {"fares":["10 eur"]})
        .unwrap();
    assert!(matches!(
        answer["echo_fares"].value(),
        Some(Value::List { len: 1 })
    ));
    assert!(
        matches!(plan.evaluate("2026", "2026", data! {"fares":["10 eur","bogus"]}), Err(Error::InvalidValue{path,..}) if path == "fares")
    );
    let answer = plan.evaluate("2026", "2026", data! {"fares":[10]}).unwrap();
    assert_eq!(
        answer["echo_fares"].violations()[0].requirement,
        Requirement::Shape
    );
}

#[test]
fn unknown_top_level_key_is_ignored() {
    let mut engine = Engine::new();
    engine.load(SPEC).unwrap();
    let error = engine
        .evaluate("test", "2026", "2026", data! {"qty":"3","nope":"1"})
        .err()
        .expect("unknown path");
    assert!(
        matches!(&error,Error::UnknownInput{path,suggestion:None} if path=="nope"),
        "{error:?}"
    );
    let answer = engine
        .evaluate("test", "2026", "2026", data! {"qty":3})
        .unwrap();
    assert_eq!(answer["echo_qty"], 3);
}
