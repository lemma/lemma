#![cfg(feature = "compiler")]

//! Declarations and serialized results retain source order.
use lemma_engine::{data, Engine, Error, Requirement};
fn load(code: &str, file: &str) -> Engine {
    let mut engine = Engine::new();
    engine.load((file, code)).unwrap();
    engine
}
fn json_object_keys(value: &serde_json::Value) -> Vec<String> {
    value.as_object().expect("object").keys().cloned().collect()
}

fn assert_serialized_names(plan: &lemma_engine::Plan, field: &str, expected: &[&str]) {
    let json = serde_json::to_value(plan.show("2026").unwrap()).unwrap();
    let names = json[field]
        .as_array()
        .unwrap()
        .iter()
        .map(|row| row["name"].as_str().unwrap())
        .collect::<Vec<_>>();
    assert_eq!(names, expected);
}

const META_ORDER_SPEC: &str = r#"
spec ordered
meta zebra: "z"
meta yankee: "y"
meta xray: "x"
meta whiskey: "w"
meta victor: "v"
meta uniform: "u"
data n: number
rule r: n
"#;

const DATA_ORDER_SPEC: &str = r#"
spec data_order
data zebra: number
data yankee: number
data alpha: number
rule r: zebra + yankee + alpha
"#;

const RULE_TOPO_SPEC: &str = r#"
spec topo
data n: number
rule z: n
rule a: z * 2
"#;
const ROW_MEMBER_ORDER_SPEC: &str = r#"
spec xx
data z: number
data type: text
rule late: z
rule early: late + 1

spec test
uses xx
data zz: xx list
  -> key z
  -> with z: 5
  -> with z: 7, type: "hi"

rule x:
  zz -> find 7
"#;

#[test]
fn show_meta_iterates_in_declaration_order() {
    let engine = load(META_ORDER_SPEC, "ordered.lemma");
    let plan = engine.plan("ordered").unwrap();
    let names = plan
        .show("2026")
        .unwrap()
        .declaration
        .meta_fields
        .iter()
        .map(|m| m.key.as_str())
        .collect::<Vec<_>>();
    assert_serialized_names(&plan, "metadata", &names);
    assert_eq!(
        names,
        ["zebra", "yankee", "xray", "whiskey", "victor", "uniform"]
    );
}

#[test]
fn show_data_iterates_in_declaration_order() {
    let engine = load(DATA_ORDER_SPEC, "data_order.lemma");
    let plan = engine.plan("data_order").unwrap();
    let names = plan
        .show("2026")
        .unwrap()
        .declaration
        .data
        .iter()
        .map(|d| d.reference.name.as_str())
        .collect::<Vec<_>>();
    assert_serialized_names(&plan, "data", &names);
    assert_eq!(names, ["zebra", "yankee", "alpha"]);
    let answer = plan.evaluate("2026", "2026", data! {}).unwrap();
    let json = serde_json::to_value(&answer).unwrap();
    assert_eq!(json_object_keys(&json), ["zebra", "yankee", "alpha", "r"]);
}

#[test]
fn show_rules_follow_topological_not_alphabetical_order() {
    let engine = load(RULE_TOPO_SPEC, "topo.lemma");
    let plan = engine.plan("topo").unwrap();
    let names = plan
        .show("2026")
        .unwrap()
        .declaration
        .rules
        .iter()
        .map(|r| r.name.as_str())
        .collect::<Vec<_>>();
    assert_serialized_names(&plan, "rules", &names);
    assert_eq!(names, ["z", "a"]);
}

#[test]
fn response_results_follow_same_order_as_local_show_rules() {
    let engine = load(RULE_TOPO_SPEC, "topo.lemma");
    let plan = engine.plan("topo").unwrap();
    let names = plan
        .show("2026")
        .unwrap()
        .declaration
        .rules
        .iter()
        .map(|r| r.name.as_str())
        .collect::<Vec<_>>();
    let answer = plan.evaluate("2026", "2026", data! {"n":1}).unwrap();
    let keys = answer.iter().map(|(name, _)| name).collect::<Vec<_>>();
    assert_eq!(keys, ["n", "z", "a"]);
    assert_eq!(keys[1..], names);
    let json = serde_json::to_value(&answer).unwrap();
    assert_eq!(json_object_keys(&json), keys);
}

#[test]
fn response_row_data_and_rules_follow_plan_order() {
    let engine = load(ROW_MEMBER_ORDER_SPEC, "row_order.lemma");
    let answer = engine.evaluate("test", "2026", "2026", data! {}).unwrap();
    let (spec, path) = answer["x"].instance().unwrap();
    assert_eq!(path, "zz.2");
    assert_eq!(spec, "xx");
    let row = engine.plan(spec.as_str()).unwrap();
    let show = &row.show("2026").unwrap().declaration;
    assert_eq!(
        show.data
            .iter()
            .map(|d| d.reference.name.as_str())
            .collect::<Vec<_>>(),
        ["z", "type"]
    );
    assert_eq!(
        show.rules
            .iter()
            .map(|r| r.name.as_str())
            .collect::<Vec<_>>(),
        ["late", "early"]
    );
    assert_serialized_names(&row, "data", &["z", "type"]);
    assert_serialized_names(&row, "rules", &["late", "early"]);
    let independent = row
        .evaluate("2026", "2026", data! {"z":7,"type":"hi"})
        .unwrap();
    let json = serde_json::to_value(&independent).unwrap();
    assert_eq!(json_object_keys(&json), ["z", "type", "late", "early"]);
    for (name, expected) in independent.iter() {
        let nested = answer.get(&format!("{path}.{name}")).unwrap();
        assert!(nested.value().is_some());
        assert_eq!(
            serde_json::to_value(&nested).unwrap(),
            serde_json::to_value(expected).unwrap()
        );
    }
}

#[test]
fn load_errors_preserve_source_order() {
    let mut engine = Engine::new();
    let sources = [
        ("zebra.lemma", "this is not lemma"),
        ("yankee.lemma", "spec ok\nrule r: 1\n"),
        ("xray.lemma", "also not lemma"),
    ];
    let failures = sources
        .into_iter()
        .filter_map(|source| engine.load(source).err())
        .map(|error| {
            let Error::Parse(parse) = error else {
                panic!("{error:?}")
            };
            parse.location().unwrap().source_type.to_string()
        })
        .collect::<Vec<_>>();
    assert_eq!(failures, ["zebra.lemma", "xray.lemma"]);
    let answer = engine.evaluate("ok", "2026", "2026", data! {}).unwrap();
    assert_eq!(answer["r"], 1);
}

#[test]
fn invalid_data_values_report_deterministic_vetoes_not_errors() {
    const SPEC: &str = r#"
spec multi
data a: number
data b: number
data c: number
data d: number
data e: number
rule r: a
"#;
    let engine = load(SPEC, "multi.lemma");
    let mut results = Vec::new();
    for inputs in [
        data! {"a":"bad","b":1,"c":"bad","d":2,"e":"bad"},
        data! {"e":"bad","d":2,"c":"bad","b":1,"a":"bad"},
    ] {
        let answer = engine.evaluate("multi", "2026", "2026", inputs).unwrap();
        for (name, input) in [("r", "a"), ("a", "a"), ("c", "c"), ("e", "e")] {
            let failures = answer[name].violations();
            assert_eq!(failures.len(), 1);
            assert_eq!(failures[0].path, input);
            assert_eq!(failures[0].requirement, Requirement::Shape);
        }
        assert_eq!(answer["b"], 1);
        assert_eq!(answer["d"], 2);
        results.push(serde_json::to_string(&answer).unwrap());
    }
    assert_eq!(results[0], results[1]);
}
