#![cfg(feature = "compiler")]

//! Mirrors fuzz target API usage so that compile-breaking changes
//! to the public API are caught by `cargo nextest run` before the
//! nightly-only fuzz job ever runs.

use lemma_engine::{data, Engine, Error, InputValue, Requirement, Value};
use lemma_engine::{formatting::format_source, parsing::source::SourceType};
use rust_decimal::Decimal;
const FIXED_NOW: &str = "2024-06-15T12:00:00Z";

// 10^9864 is the last whole power of ten with at most 32,768 bits.
const MAX_POWER: usize = 9864;

fn invalid_number(literal: &str, code: &str) {
    assert!(Decimal::from_str_exact(literal).is_err());
    let mut engine = Engine::new();
    engine.load(("fuzz_binding", code)).unwrap();
    let Err(Error::InvalidValue { path, message }) =
        engine.evaluate("fuzz_test", FIXED_NOW, FIXED_NOW, data! {"x":literal})
    else {
        panic!("an oversized rational must fail request intake");
    };
    assert_eq!(path, "x");
    assert_eq!(message, "the numerator or denominator exceeds 32768 bits");
}

#[test]
fn malformed_number_binding_reports_one_shape_violation() {
    let code = "spec fuzz_test\ndata x: number\nrule doubled: x * 2\n";
    let mut engine = Engine::new();
    engine.load(("fuzz_binding", code)).unwrap();
    let answer = engine
        .evaluate("fuzz_test", FIXED_NOW, FIXED_NOW, data! {"x":"1.0.5"})
        .unwrap();
    let failures = answer["doubled"].violations();
    assert_eq!(failures.len(), 1);
    assert_eq!(failures[0].path, "x");
    assert_eq!(failures[0].requirement, Requirement::Shape);
}

#[test]
fn fuzz_deeply_nested_completes_fast() {
    let start = std::time::Instant::now();
    let mut expr = String::from("1");
    for _ in 0..5 {
        expr = format!("({} + 1)", expr);
    }
    let code = format!(
        "spec fuzz_nested\ndata x: 1\nrule deeply_nested: {}\n",
        expr
    );
    let mut engine = Engine::new();
    engine.load(("fuzz_nested", code.as_str())).unwrap();
    let elapsed = start.elapsed();
    assert!(
        elapsed.as_millis() < 500,
        "5-deep nested parse took {}ms, expected <500ms (regression guard)",
        elapsed.as_millis()
    );
    assert_eq!(
        engine
            .evaluate("fuzz_nested", FIXED_NOW, FIXED_NOW, data! {})
            .unwrap()["deeply_nested"],
        6
    );
}

#[test]
fn fuzz_data_bindings_api_number_too_long_no_panic() {
    let code = "spec fuzz_test\ndata x: number\nrule doubled: x * 2\n";
    invalid_number(&format!("1{}", "0".repeat(MAX_POWER + 1)), code);
}

#[test]
fn show_and_response_serialize_infallibly_across_fixture_variants() {
    let cases: &[(&str, &str)] = &[
        (
            "numbers",
            r#"
spec numbers
data n: number -> suggest 1
data t: text -> suggest "hi"
data b: boolean -> suggest true
data d: 2025-03-04
data tm: 12:30:45
rule rn: n
rule rt: t
rule rb: b
rule rd: d
rule rtm: tm
"#,
        ),
        (
            "measures",
            r#"
spec measures
uses lemma units
data money: measure
  -> unit eur: 1
  -> suggest 10 eur
data rate: ratio -> suggest 15%
data window: 1...10
rule rm: money
rule rr: rate
rule rw: window
"#,
        ),
        (
            "veto_and_range",
            r#"
spec veto_and_range
uses lemma units
data mass: measure
  -> unit kilogram: 1
data band: mass range
  -> suggest 1 kilogram...5 kilogram
rule outcome: veto "nope"
rule band_out: band
"#,
        ),
    ];

    for &(name, code) in cases {
        let mut engine = Engine::new();
        let file = format!("{name}.lemma");
        engine.load((file.as_str(), code)).unwrap();
        let formatted = format_source(code, SourceType::Volatile).unwrap();
        assert_eq!(
            format_source(&formatted, SourceType::Volatile).unwrap(),
            formatted
        );
        let qualified;
        let code = if name == "veto_and_range" {
            assert_eq!(engine.plan(name).err().unwrap().to_string(),
           "veto_and_range.lemma:103..137: ambiguous unit kilogram, use mass.kilogram or units.mass.kilogram");
            qualified = code.replace(
                "1 kilogram...5 kilogram",
                "1 mass.kilogram...5 mass.kilogram",
            );
            engine.replace(&file, &qualified).unwrap();
            qualified.as_str()
        } else {
            code
        };
        let specs = serde_json::to_value(engine.specs().collect::<Vec<_>>()).unwrap();
        assert_eq!(specs.as_array().unwrap().len(), 1);
        let plan = engine.plan(name).unwrap();
        assert_eq!(&*plan.show(FIXED_NOW).unwrap().source, code);
        let show = serde_json::to_value(plan.show(FIXED_NOW).unwrap()).unwrap();
        assert_eq!(show["name"], name);
        assert_eq!(show, specs[0]);
        let response = plan.evaluate(FIXED_NOW, FIXED_NOW, data! {}).unwrap();
        let json = serde_json::to_value(&response).unwrap();
        for rule in &plan.show(FIXED_NOW).unwrap().declaration.rules {
            let name = rule.name.as_str();
            assert_eq!(json[name], serde_json::to_value(&response[name]).unwrap());
            serde_json::to_string(response[name].explain()).unwrap();
        }
    }
}

#[test]
fn data_binding_at_max_fractional_digits_evaluates() {
    let scale = rust_decimal::Decimal::MAX_SCALE as usize;
    let frac = "1".repeat(scale);
    let literal = format!("0.{frac}");
    let code = "spec fuzz_test\ndata x: number\nrule doubled: x * 2\n";
    let mut engine = Engine::new();
    engine.load(("fuzz_binding", code)).unwrap();
    let input = Decimal::from_str_exact(&literal).unwrap();
    let response = engine
        .evaluate("fuzz_test", FIXED_NOW, FIXED_NOW, data! {"x":input})
        .unwrap();
    let expected = Decimal::from_str_exact(&format!("0.{}", "2".repeat(scale))).unwrap();
    assert!(response["doubled"].value().unwrap() == expected);
}

#[test]
fn fuzz_data_bindings_multi_key_overlay_shapes_no_panic() {
    let code = r#"
spec item
data name: text
data price: measure
  -> unit eur: 1
spec fuzz_test
uses item
data n: number
data b: boolean
data items: item list
  -> key name
  -> add name: "a", price: 1 eur
rule rn: n
rule rb: b
rule total: items -> sum price
"#;
    let mut engine = Engine::new();
    engine.load(("fuzz_binding_multi", code)).unwrap();
    let data = data! {"n":3,"b":true,"items.1.price":InputValue::Amount(9.into(),"eur".into()),"nosuch":[false]};
    let error = engine
        .evaluate("fuzz_test", FIXED_NOW, FIXED_NOW, data)
        .err()
        .expect("unknown input");
    assert!(
        matches!(&error,Error::UnknownInput{path,suggestion:None} if path=="nosuch"),
        "{error:?}"
    );
    let answer = engine
        .evaluate("fuzz_test", FIXED_NOW, FIXED_NOW, data! {"n":true})
        .unwrap();
    let failures = answer["rn"].violations();
    assert_eq!(failures.len(), 1);
    assert_eq!(failures[0].path, "n");
    assert_eq!(failures[0].requirement, Requirement::Shape);
}

#[test]
fn fuzz_parser_explain_formats_without_panic() {
    let code = r#"
spec fuzz_explain
data x: 2
rule doubled: x * 2
"#;
    let mut engine = Engine::new();
    engine.load(("fuzz_explain", code)).unwrap();
    let answer = engine
        .evaluate("fuzz_explain", FIXED_NOW, FIXED_NOW, data! {})
        .unwrap();
    let graph = answer["doubled"].explain();
    serde_json::to_string(&(&answer, graph)).unwrap();
    assert_eq!(graph.root().unwrap().path(), "doubled");
    assert_eq!(graph.to_string().lines().next(), Some("doubled: 4"));
}

#[test]
fn fuzz_expressions_typed_operand_loads_and_evaluates() {
    let code = r#"
spec fuzz_test
uses lemma units
data x: 100
data y: 50
data flag: true
data label: "a"
data m: measure
  -> unit kilogram: 1
  -> unit gram: 0.001
  -> suggest 1 kilogram
rule test_expr: (x + y) * 2
"#;
    let mut engine = Engine::new();
    engine.load(("fuzz_expr", code)).unwrap();
    assert_eq!(
        engine.plan("fuzz_test").err().unwrap().to_string(),
        "fuzz_expr:150..171: ambiguous unit kilogram, use m.kilogram or units.mass.kilogram"
    );
    engine
        .replace("fuzz_expr", &code.replace("1 kilogram", "1 m.kilogram"))
        .unwrap();
    let answer = engine
        .evaluate("fuzz_test", FIXED_NOW, FIXED_NOW, data! {})
        .unwrap();
    assert_eq!(answer["test_expr"], 300);
}

#[test]
fn string_bindings_preserve_integers_and_fractions_beyond_decimal_storage() {
    let code = "spec fuzz_test\ndata x: number\nrule doubled: x * 2\n";
    let mut engine = Engine::new();
    engine.load(("fuzz_binding", code)).unwrap();
    for (literal, numerator, denominator) in [
        (
            "999999999999999999999999999999",
            "1999999999999999999999999999998",
            "1",
        ),
        (
            "0.11111111111111111111111111111",
            "11111111111111111111111111111",
            "50000000000000000000000000000",
        ),
    ] {
        assert!(Decimal::from_str_exact(literal).is_err());
        let answer = engine
            .evaluate("fuzz_test", FIXED_NOW, FIXED_NOW, data! {"x":literal})
            .unwrap();
        assert_eq!(
            serde_json::to_value(answer["doubled"].value().unwrap()).unwrap(),
            serde_json::json!({"type":"number", "value":{"negative":false,"numerator":numerator,"denominator":denominator}})
        );
    }
}

#[test]
fn data_binding_with_oversized_denominator_is_rejected_at_input() {
    let frac = format!("{}1", "0".repeat(MAX_POWER));
    let literal = format!("0.{frac}");
    let code = "spec fuzz_test\ndata x: number\nrule doubled: x * 2\n";
    invalid_number(&literal, code);
}

#[test]
fn fuzz_promoted_adversarial_literal_soup_no_panic() {
    let soup = "080-000000180-50000percent-percent-6day-60l0.-00/00000000000-50000180-50000181850percent-80calendar-00/00000000ercent-80";
    let code = format!(
        "spec fuzz_test\nuses lemma units\ndata test_value: \"{soup}\"\nrule echo: test_value\n"
    );
    let mut engine = Engine::new();
    engine.load(("fuzz_literal_soup", code.as_str())).unwrap();
    let run = || {
        let answer = engine
            .evaluate("fuzz_test", FIXED_NOW, FIXED_NOW, data! {})
            .unwrap();
        assert!(matches!(answer["echo"].value(),Some(Value::Text(s)) if s==soup));
        let graph = answer["echo"].explain();
        assert_eq!(graph.root().unwrap().path(), "echo");
        serde_json::to_string(&(&answer, graph)).unwrap()
    };
    assert_eq!(run(), run());
}

#[test]
fn fuzz_promoted_power_expression_no_panic() {
    let code = r#"
spec fuzz_test
data x: 787
rule powered: (x * 480) ^ 0
rule fractional: 2 ^ 50%
"#;
    let mut engine = Engine::new();
    engine.load(("fuzz_power", code)).unwrap();
    let start = std::time::Instant::now();
    let answer = engine
        .evaluate("fuzz_test", FIXED_NOW, FIXED_NOW, data! {})
        .unwrap();
    assert_eq!(answer["powered"], 1);
    assert!(matches!(
        answer["fractional"].value(),
        Some(Value::Number(_))
    ));
    assert!(
        start.elapsed().as_millis() < 500,
        "power evaluate took {}ms, expected <500ms",
        start.elapsed().as_millis()
    );
    serde_json::to_string(&answer).unwrap();
}

#[test]
fn fuzz_lists_uses_pipelines_and_composition_no_panic() {
    let code = r#"
spec item
data name: text
data qty: number

spec base
data qty: number
  -> suggest 1

spec fuzz_test
uses item
uses base
data flag: true
data extra: 3
data wanted: item.name
  -> default "a"
data items: item list
  -> key name
  -> add name: "a", qty: 1
  -> add name: "b", qty: 2
  -> add name: "c", qty: 0
rule listed: items -> where qty > 0 -> sum qty
rule composed:
  base.qty
  unless flag then base.qty + extra
  unless items -> count > 0 then items -> count
"#;
    let mut engine = Engine::new();
    engine.load(("fuzz_lists_uses", code)).unwrap();
    let answer = engine
        .evaluate("fuzz_test", FIXED_NOW, FIXED_NOW, data! {})
        .unwrap();
    assert_eq!(answer["listed"], 3);
    assert_eq!(answer["composed"], 3);
}

#[test]
fn fuzz_structured_literal_kinds_load() {
    let cases = [
        ("number", "42"),
        ("text", "\"hello\""),
        ("measure", "1 kilogram"),
        ("ratio", "50%"),
        ("date", "2024-01-01"),
        ("time", "12:30:45"),
        ("boolean", "true"),
        ("range", "1...10"),
    ];
    for (name, literal) in cases {
        let code = format!("spec fuzz_test\nuses lemma units\ndata test_value: {literal}\n");
        let mut engine = Engine::new();
        let file = format!("fuzz_literal_{name}");
        engine.load((file.as_str(), code.as_str())).unwrap();
        let answer = engine
            .evaluate("fuzz_test", FIXED_NOW, FIXED_NOW, data! {})
            .unwrap();
        assert!(answer["test_value"].value().is_some(), "{name}");
        serde_json::to_string(&answer).unwrap();
    }
}

#[test]
fn fuzz_expressions_unless_and_list_ops_load() {
    let code = r#"
spec item
data name: text
data qty: number

spec fuzz_test
uses lemma units
uses item
data x: 100
data y: 50
data flag: true
data items: item list
  -> key name
  -> add name: "a", qty: 1
  -> add name: "b", qty: 2
rule with_unless:
  x
  unless flag then y
  unless x > 0 then 0
rule with_list: items -> where qty > 0 -> count
"#;
    let mut engine = Engine::new();
    engine.load(("fuzz_expr_grown", code)).unwrap();
    let answer = engine
        .evaluate("fuzz_test", FIXED_NOW, FIXED_NOW, data! {})
        .unwrap();
    assert_eq!(answer["with_unless"], 0);
    assert_eq!(answer["with_list"], 2);
}
