#![cfg(feature = "compiler")]

//! Declarations preserve authored date precision. The caller selects the instant,
//! and evaluated values keep exact numbers alongside a formatted explanation.
use lemma_engine::{
    data,
    parsing::{PrimitiveKind, TypeConstraintCommand},
    Engine,
};
use serde_json::{json, to_value};

fn load(code: &str, file: &str) -> Engine {
    let mut engine = Engine::new();
    engine.load((file, code)).unwrap();
    engine
}
const TWO_VERSION_SPEC: &str = r#"
spec policy 2024-01-01
data amount: number
rule ok: amount

spec policy 2025-06-01
data amount: number
rule ok: amount * 2
"#;

const SINGLE_VERSION_SPEC: &str = r#"
spec solo 2024-01-01
data amount: number
rule ok: amount
"#;

const TEMPORAL_BOUNDS_SPEC: &str = r#"
spec bounds
data start: date
  -> minimum 2020-01-01
  -> maximum 2030-12-31
data when: time
  -> minimum 09:00:00
  -> maximum 17:00:00
rule the_start: start
rule the_when: when
"#;

const DATE_RANGE_VALUE_SPEC: &str = r#"
spec ranges
data window: 2020-01-01...2030-12-31
data shift: 09:00:00...17:00:00
rule the_window: window
rule the_shift: shift
"#;

const DATE_TIME_RULE_SPEC: &str = r#"
spec temporal_rules
data d: 2025-03-04
data t: 12:30:45
rule the_date: d
rule the_time: t
"#;

#[test]
fn show_effective_fields_are_json_strings() {
    let engine = load(TWO_VERSION_SPEC, "policy.lemma");
    for (instant, expected) in [
        ("2024-06-01", "2024-01-01"),
        ("2025-05-31T23:59:59.999999Z", "2024-01-01"),
        ("2025-06-01", "2025-06-01"),
    ] {
        let plan = engine.plan("policy").unwrap();
        let start = plan
            .show(instant)
            .unwrap()
            .declaration
            .effective_from
            .as_ref()
            .unwrap();
        assert_eq!(to_value(start).unwrap(), expected);
    }
}

#[test]
fn latest_version_has_no_end_boundary() {
    let engine = load(TWO_VERSION_SPEC, "policy.lemma");
    let plan = engine.plan("policy").unwrap();
    for instant in ["9999-12-30T22:00:01Z", "9999-12-31"] {
        assert!(plan.show(instant).is_err(), "{instant}");
    }
    for instant in [
        "2025-07-01",
        "9999-12-30T22:00:00.999999Z",
        "9999-12-31T00:00:00+02:00",
    ] {
        let plan = engine.plan("policy").unwrap();
        let last = engine.specs().last().unwrap();
        assert_eq!(plan.show(instant).unwrap().location, last.location);
        assert_eq!(
            to_value(last.declaration.effective_from.as_ref()).unwrap(),
            "2025-06-01"
        );
    }
}

#[test]
fn specs_temporal_fields_are_json_strings() {
    let engine = load(TWO_VERSION_SPEC, "policy.lemma");
    let versions = engine
        .specs()
        .map(|spec| {
            (
                &spec.declaration.name,
                spec.declaration.effective_from.as_ref(),
            )
        })
        .collect::<Vec<_>>();
    assert_eq!(
        to_value(versions).unwrap(),
        json!([["policy", "2024-01-01"], ["policy", "2025-06-01"]])
    );
}

#[test]
fn rule_result_date_and_time_are_json_strings() {
    let engine = load(DATE_TIME_RULE_SPEC, "temporal_rules.lemma");
    let plan = engine.plan("temporal_rules").unwrap();
    let response = plan.evaluate("2025-03-04", "2025-03-04", data! {}).unwrap();
    for (name, kind, expected) in [
        ("the_date", PrimitiveKind::Date, "2025-03-04"),
        ("the_time", PrimitiveKind::Time, "12:30:45"),
    ] {
        assert_eq!(plan.primitive("2025-03-04", name), Some(kind));
        let graph = to_value(response[name].explain().root().unwrap()).unwrap();
        assert_eq!(graph["formatted"], expected);
        assert_eq!(graph["value"], to_value(&response[name]).unwrap()["value"]);
    }
}

#[test]
fn date_and_time_type_bounds_are_json_strings() {
    let engine = load(TEMPORAL_BOUNDS_SPEC, "bounds.lemma");
    let plan = engine.plan("bounds").unwrap();
    for (name, expected) in [
        ("start", ["2020-01-01", "2030-12-31"]),
        ("when", ["09:00:00", "17:00:00"]),
    ] {
        let bounds = plan.bounds("2026", name).unwrap();
        assert_eq!(
            bounds.iter().map(|b| b.command).collect::<Vec<_>>(),
            [
                TypeConstraintCommand::Minimum,
                TypeConstraintCommand::Maximum
            ]
        );
        for (bound, expected) in bounds.iter().zip(expected) {
            let actual = match &bound.value {
                lemma_engine::parsing::ParsedValue::Time(v) => to_value(v),
                lemma_engine::parsing::ParsedValue::Date(v) => to_value(v),
                other => panic!("expected temporal bound: {other:?}"),
            }
            .unwrap();
            assert_eq!(actual, expected);
        }
    }
}

#[test]
fn date_range_and_time_range_values_have_string_endpoints() {
    let engine = load(DATE_RANGE_VALUE_SPEC, "ranges.lemma");
    let plan = engine.plan("ranges").unwrap();
    let answer = plan.evaluate("2026", "2026", data! {}).unwrap();
    for (name, kind, expected) in [
        (
            "the_window",
            PrimitiveKind::DateRange,
            "2020-01-01...2030-12-31",
        ),
        ("the_shift", PrimitiveKind::TimeRange, "09:00:00...17:00:00"),
    ] {
        assert_eq!(plan.primitive("2026", name), Some(kind));
        let graph = to_value(answer[name].explain().root().unwrap()).unwrap();
        assert_eq!(graph["formatted"], expected);
        assert_eq!(graph["value"]["type"], "range");
        assert_eq!(graph["value"]["value"].as_array().unwrap().len(), 2);
    }
}

#[test]
fn show_and_evaluate_select_the_same_declaration() {
    let engine = load(SINGLE_VERSION_SPEC, "solo.lemma");
    let effective = "2024-06-15T12:00:00Z";
    let plan = engine.plan("solo").unwrap();
    let response = plan
        .evaluate(effective, effective, data! {"amount":1})
        .unwrap();
    assert_eq!(response["ok"], 1);
    assert_eq!(
        plan.show(effective)
            .unwrap()
            .declaration
            .effective_from()
            .unwrap()
            .to_string(),
        "2024-01-01"
    );
}

#[test]
fn date_granularity_absent_from_api() {
    let engine = load(TWO_VERSION_SPEC, "policy.lemma");
    let plan = engine.plan("policy").unwrap();
    assert_eq!(
        to_value(
            plan.show("2024-06-01")
                .unwrap()
                .declaration
                .effective_from
                .as_ref()
        )
        .unwrap(),
        "2024-01-01"
    );
    let answer = plan
        .evaluate("2024-06-01", "2024-06-01", data! {"amount":1})
        .unwrap();
    let json = to_value(&answer).unwrap();
    let exact = json!({"value":{"type":"number","value":{"negative":false,"numerator":"1","denominator":"1"}},"violations":[]});
    assert_eq!(json, json!({"amount":exact,"ok":exact}));
}

#[test]
fn show_carries_only_the_shown_version_window() {
    let engine = load(TWO_VERSION_SPEC, "policy.lemma");
    let plan = engine.plan("policy").unwrap();
    assert_eq!(engine.specs().count(), 2);
    assert_eq!(plan.show("2024-06-01").unwrap().declaration.start_line, 2);
    assert_eq!(plan.show("2025-06-01").unwrap().declaration.start_line, 6);
    assert_eq!(
        plan.evaluate("2024-06-01", "2024-06-01", data! {"amount":1})
            .unwrap()["ok"],
        1
    );
    assert_eq!(
        plan.evaluate("2025-06-01", "2025-06-01", data! {"amount":1})
            .unwrap()["ok"],
        2
    );
}

#[test]
fn one_family_interleaves_inspection_and_evaluation_without_changing_the_clock() {
    let engine = load(
        r#"
spec invoice 2025
data amount: number -> minimum 5
rule total: amount
rule late: now > 2026-01-01

spec invoice 2026
data balance: number -> minimum 10
rule due: balance
rule late: now > 2026-01-01
"#,
        "invoice.lemma",
    );
    let plan = engine.plan("invoice").unwrap();
    assert!(plan.show("2024").is_err());
    assert!(plan.evaluate("2024", "2026", data! {}).is_err());
    for (date, field, rule, minimum) in [
        ("2026", "balance", "due", 10),
        ("2025", "amount", "total", 5),
        ("2026", "balance", "due", 10),
    ] {
        let schema = plan.input_schema(date).unwrap();
        assert_eq!(schema["required"], json!([field]));
        assert!(schema["properties"].get("now").is_none());
        assert_eq!(plan.needed_by(date, "now"), None);
        let inactive = if field == "balance" {
            "amount"
        } else {
            "balance"
        };
        assert_eq!(plan.needed_by(date, inactive), None);
        assert!(schema["x-lemma-rules"].get(rule).is_some());
        assert_eq!(plan.needed_by(date, field).unwrap(), [rule]);
        assert_eq!(
            plan.bounds(date, field).unwrap()[0].value.to_string(),
            minimum.to_string()
        );
        assert!(plan.show("2024").is_err());
        let mut data = lemma_engine::Data::new();
        data.insert(field, minimum);
        let answer = plan.evaluate(date, "2025-12-31", data).unwrap();
        assert_eq!(answer[rule], minimum);
        assert!(matches!(
            answer["late"].value(),
            Some(lemma_engine::Value::Boolean(false))
        ));
        let next = plan.evaluate(date, "2026-01-02", data! {}).unwrap();
        assert!(matches!(
            next["late"].value(),
            Some(lemma_engine::Value::Boolean(true))
        ));
    }
}

#[test]
fn inherited_schema_follows_each_inspection_date() {
    let engine = load(
        r#"
spec tariff 2025
data rate: number
rule price: rate
spec tariff 2026
data cost: number
rule price: cost
spec invoice 2025
uses tariff
rule total: tariff.price
"#,
        "invoice.lemma",
    );
    let plan = engine.plan("invoice").unwrap();
    for (date, field) in [("2026", "tariff.cost"), ("2025", "tariff.rate")] {
        let schema = plan.input_schema(date).unwrap();
        assert_eq!(schema["required"], json!([field]));
        assert!(plan.input_kind(date, field).is_ok());
        let other = if field == "tariff.cost" {
            "tariff.rate"
        } else {
            "tariff.cost"
        };
        assert_eq!(plan.needed_by(date, other), None);
        assert_eq!(plan.needed_by(date, field).unwrap(), ["total"]);
    }
}

#[test]
fn catalogue_ranges_follow_each_edition_and_only_accepted_edits() {
    let path = "contracts/nl/rates.lemma";
    let mut engine = load(
        "book tax\r\n  spec rate 2026\r\nrule title: \"é🚚\"  \r\n\r\nspec cost\r\nrule amount: 5\r\n",
        path,
    );
    engine
        .load((
            "archive/rates.lemma",
            "book tax\nspec rate 2025\nrule amount: 2",
        ))
        .unwrap();
    let locations = |engine: &Engine| {
        engine
            .specs()
            .map(|spec| {
                let source = spec.provenance();
                assert_eq!(to_value(spec).unwrap()["source"], to_value(source).unwrap());
                (
                    spec.declaration.name.clone(),
                    source.label.to_owned(),
                    source.start.line,
                    source.start.column,
                    source.end.line,
                    source.end.column,
                )
            })
            .collect::<Vec<_>>()
    };
    let original = locations(&engine);
    assert_eq!(
        original,
        [
            ("cost".into(), path.into(), 5, 1, 6, 15),
            ("rate".into(), "archive/rates.lemma".into(), 2, 1, 3, 15),
            ("rate".into(), path.into(), 2, 3, 3, 17),
        ]
    );
    assert!(engine
        .replace(path, "book tax\nspec rate 2025\nrule amount: 4")
        .is_err());
    assert_eq!(locations(&engine), original);
    engine
        .replace(path, "book tax\n\n spec rate 2026\nrule amount: 12")
        .unwrap();
    assert_eq!(
        locations(&engine),
        [
            original[1].clone(),
            ("rate".into(), path.into(), 3, 2, 4, 16)
        ]
    );
    engine.remove(path).unwrap();
    assert_eq!(locations(&engine), [original[1].clone()]);
}

#[test]
fn catalogue_keeps_dependency_labels_and_declaration_positions() {
    let mut engine = Engine::new();
    engine
        .load_in(
            "@delivery/prices",
            ("eu/fees.lemma", "  spec fees\nrule cost: 5"),
        )
        .unwrap();
    let spec = engine.specs_in("@delivery/prices").next().unwrap();
    assert_eq!(
        to_value(spec.provenance()).unwrap(),
        json!({
            "label": "eu/fees.lemma",
            "start": {"line":1, "column":3},
            "end": {"line":2, "column":13}
        })
    );
}

#[test]
fn catalogue_ends_at_the_last_token_even_when_it_spans_lines() {
    let engine = load(
        "spec policy\n\"\"\"Travel\ncover\"\"\"  \n\n  spec fee",
        "travel.lemma",
    );
    let sources: Vec<_> = engine
        .specs()
        .map(|spec| to_value(spec.provenance()).unwrap())
        .collect();
    assert_eq!(
        sources,
        [
            json!({"label":"travel.lemma","start":{"line":5,"column":3},"end":{"line":5,"column":11}}),
            json!({"label":"travel.lemma","start":{"line":1,"column":1},"end":{"line":3,"column":9}}),
        ]
    );
}
