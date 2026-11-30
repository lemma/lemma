//! A list writes fields on its rows directly (`-> with x`) or through a path into an
//! instance of the row (`-> with b.d`, `-> with b.c.d`). Show leaves both out of the row
//! schema, as evaluation seals both: a row neither needs nor may supply them.

use indexmap::IndexMap;
use lemma::{DateTimeValue, Engine, EvaluateDataValue, SourceType};
use serde_json::{json, Value};

const SOURCE: &str = r#"
spec c
data d: number
rule r: d

spec b
data d: number
data u: number
data v: number
uses c
rule r: d
rule rc: c.r
rule rv: v

spec a
uses b
data x: number
rule rx: x
rule rb: b.r
rule rc: b.rc
rule rv: b.rv

spec p
data d: number
data u: number
data x: number
uses a
  -> with x: x
  -> with b.d: d
  -> with b.u: u
  -> with b.c.d: d
uses eerste: a
data rows: a list
  -> with eerste
rule rx: rows -> sum rows.rx
rule rv: rows -> sum rows.rv
rule rb: rows -> sum rows.rb
rule rc: rows -> sum rows.rc
"#;

fn engine() -> Engine {
    let mut engine = Engine::new();
    engine
        .load([(SourceType::Volatile, SOURCE.to_string())])
        .expect("spec must load");
    engine
}

fn row_schema(engine: &Engine) -> Value {
    let now = DateTimeValue::now();
    let show = engine.show(None, "p", Some(&now)).expect("show");
    let document = lemma::api::show_document(engine, &show);
    let reference = document["properties"]["rows"]["items"]["$ref"]
        .as_str()
        .expect("rows are rows of a $defs schema")
        .strip_prefix("#/$defs/")
        .expect("row $ref points into $defs")
        .to_string();
    document["$defs"][reference].clone()
}

fn data(pairs: &[(&str, &str)]) -> IndexMap<String, EvaluateDataValue> {
    pairs
        .iter()
        .map(|(k, v)| (k.to_string(), EvaluateDataValue::string(*v)))
        .collect()
}

const GIVEN: [(&str, &str); 4] = [("d", "4"), ("u", "1"), ("x", "2"), ("rows.1.b.v", "3")];

#[test]
fn the_row_schema_leaves_out_what_the_list_writes_directly_or_through_a_path() {
    let row = row_schema(&engine());
    let properties: Vec<&String> = row["properties"]
        .as_object()
        .expect("row properties")
        .keys()
        .collect();
    assert_eq!(properties, ["b.v"], "{row}");
    assert_eq!(row["required"], json!(["b.v"]), "{row}");
}

#[test]
fn rows_take_what_the_list_writes_through_a_path() {
    let engine = engine();
    let now = DateTimeValue::now();
    let response = engine
        .evaluate(None, "p", Some(&now), data(&GIVEN), None, false)
        .expect("evaluation must succeed");
    for (rule, expected) in [("rx", "2"), ("rv", "3"), ("rb", "4"), ("rc", "4")] {
        let result = &response.results[rule];
        assert!(!result.vetoed, "rule {rule}: {:?}", result.missing_data());
        assert_eq!(
            result
                .result
                .as_ref()
                .expect("value")
                .number
                .expect("number")
                .to_string(),
            expected,
            "rule {rule}"
        );
    }
}

#[test]
fn a_row_cannot_supply_what_the_list_writes_through_a_path() {
    let engine = engine();
    let now = DateTimeValue::now();
    for key in ["rows.1.b.d", "rows.1.b.c.d"] {
        let mut pairs = GIVEN.to_vec();
        pairs.push((key, "9"));
        let error = engine
            .evaluate(None, "p", Some(&now), data(&pairs), None, false)
            .expect_err("supplying a field the list writes must be rejected")
            .to_string();
        assert!(
            error.contains(&format!("data '{key}' is sealed by `uses -> with`")),
            "{key}: {error}"
        );
    }
}
