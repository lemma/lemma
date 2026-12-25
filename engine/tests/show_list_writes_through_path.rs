#![cfg(feature = "compiler")]

//! A list writes fields on its rows directly (`-> with x`) or through a path into an
//! instance of the row (`-> with b.d`, `-> with b.c.d`). Show leaves both out of the row
//! schema, as evaluation seals both: a row neither needs nor may supply them.

#[path = "support/document.rs"]
pub mod document;
#[path = "support/lists.rs"]
pub mod lists;

use lemma_engine::{data, Engine};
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

/// The schema of one row of `list` in `p`.
fn row_schema(engine: &Engine, list: &str) -> Value {
    let document = engine
        .plan("p")
        .expect("plan")
        .input_schema("2026-10-05")
        .expect("schema");
    let reference = document["properties"][list]["items"]["$ref"]
        .as_str()
        .expect("rows are rows of a $defs schema")
        .strip_prefix("#/$defs/")
        .expect("row $ref points into $defs")
        .to_string();
    document["$defs"][reference].clone()
}

fn properties(row: &Value) -> Vec<&String> {
    row["properties"]
        .as_object()
        .expect("row properties")
        .keys()
        .collect()
}

#[test]
fn the_row_schema_leaves_out_what_the_list_writes_directly_or_through_a_path() {
    let row = row_schema(&document::load_ok(SOURCE), "rows");
    assert_eq!(properties(&row), ["b.v"], "{row}");
    assert_eq!(row["required"], json!(["b.v"]), "{row}");
}

#[test]
fn rows_take_what_the_list_writes_through_a_path() {
    let answer = lists::evaluate(
        &document::load_ok(SOURCE),
        "p",
        data! {"d": "4", "u": "1", "x": "2", "rows.1.b.v": "3"},
    );
    for (rule, expected) in [("rx", 2), ("rv", 3), ("rb", 4), ("rc", 4)] {
        assert_eq!(answer[rule], expected, "rule {rule}");
    }
}

#[test]
fn a_row_cannot_supply_what_the_list_writes_through_a_path() {
    let engine = document::load_ok(SOURCE);
    for key in ["rows.1.b.d", "rows.1.b.c.d"] {
        let mut given = data! {"d": "4", "u": "1", "x": "2", "rows.1.b.v": "3"};
        given.insert(key, "9");
        lists::assert_sealed(&lists::evaluate_err(&engine, "p", given), key);
    }
}
