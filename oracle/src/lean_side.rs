//! The intermediate program in the input format of the Lean oracle
//! (`core/lean/Oracle.lean`), and the oracle process.

use std::io::Write as _;
use std::path::Path;
use std::process::{Command, Stdio};

use serde_json::{json, Value as Json};

use crate::ir::{Expr, ListOp, Program};
use crate::Datum;

fn term(expr: &Expr) -> Json {
    let all = |items: &[Expr]| Json::Array(items.iter().map(term).collect());
    match expr {
        Expr::Num(numer, denom) => json!({ "t": "num", "n": numer, "d": denom }),
        Expr::Bool(value) => json!({ "t": "bool", "v": value }),
        Expr::Veto(message) => json!({ "t": "veto", "m": message }),
        Expr::Param { def, index } => json!({ "t": "param", "def": def, "i": index }),
        Expr::Result { def, index } => json!({ "t": "result", "def": def, "i": index }),
        Expr::Bound(binder) => json!({ "t": "bound", "b": binder }),
        Expr::Op(op, operands) => {
            json!({ "t": "op", "op": op.lean_name(), "args": all(operands) })
        }
        Expr::And(operands) => json!({ "t": "and", "args": all(operands) }),
        Expr::Or(operands) => json!({ "t": "or", "args": all(operands) }),
        Expr::Choose(default, branches) => json!({
            "t": "choose",
            "default": term(default),
            "branches": branches
                .iter()
                .map(|(condition, body)| json!({ "if": term(condition), "then": term(body) }))
                .collect::<Vec<_>>(),
        }),
        Expr::IsVeto(operand) => json!({ "t": "is_veto", "arg": term(operand) }),
        Expr::Apply { def, name, args } => json!({
            "t": "apply",
            "def": def,
            "name": name,
            "args": args
                .iter()
                .map(|(index, arg)| json!({ "i": index, "term": term(arg) }))
                .collect::<Vec<_>>(),
        }),
        Expr::Project(record, field) => {
            json!({ "t": "project", "record": term(record), "field": field })
        }
        Expr::List(elements, _) if elements.is_empty() => json!({ "t": "empty_list" }),
        Expr::List(elements, _) => json!({ "t": "list", "elems": all(elements) }),
        Expr::Binding {
            op,
            list,
            binder,
            body,
        } => {
            let (tag, kind) = match op {
                ListOp::Map => ("map", None),
                ListOp::Fold(kind) => ("fold", Some(kind.name())),
                ListOp::Filter => ("filter", None),
                ListOp::Find => ("find", None),
            };
            let mut object =
                json!({ "t": tag, "list": term(list), "b": binder, "body": term(body) });
            if let Some(kind) = kind {
                object["kind"] = json!(kind);
            }
            object
        }
        Expr::First(list) => json!({ "t": "first", "list": term(list) }),
        Expr::Last(list) => json!({ "t": "last", "list": term(list) }),
    }
}

/// One case of the oracle's input: the program and the request.
pub fn case(program: &Program, data: &[(String, Datum)]) -> Json {
    let defs: Vec<Json> = program
        .defs
        .iter()
        .map(|def| {
            json!({
                "name": def.name,
                "params": def.params.iter().map(|param| {
                    let mut preds = Vec::new();
                    if let Some(minimum) = param.minimum {
                        preds.push(json!({ "minimum": term(&Expr::Num(minimum, 1)) }));
                    }
                    if let Some(maximum) = param.maximum {
                        preds.push(json!({ "maximum": term(&Expr::Num(maximum, 1)) }));
                    }
                    json!({
                        "name": param.name,
                        "ty": param.ty.name(),
                        "default": param.default.as_ref().map(term),
                        "preds": preds,
                    })
                }).collect::<Vec<_>>(),
                "results": def.results.iter().map(|result| json!({
                    "name": result.name,
                    "ty": result.ty.name(),
                    "body": term(&result.body),
                })).collect::<Vec<_>>(),
            })
        })
        .collect();
    let request: Vec<Json> = data
        .iter()
        .map(|(key, datum)| match datum {
            Datum::Num(n) => json!({ "key": key, "number": { "n": n, "d": 1 } }),
            Datum::Bool(b) => json!({ "key": key, "bool": b }),
        })
        .collect();
    json!({ "defs": defs, "binders": program.binders, "request": request })
}

/// Runs the Lean oracle on the cases; per case, the results in the format of
/// `rust_side::evaluate`.
pub fn run(oracle: &Path, cases: Vec<Json>) -> Vec<Vec<Json>> {
    let count = cases.len();
    let input = json!({ "cases": cases }).to_string();
    let mut child = Command::new(oracle)
        .stdin(Stdio::piped())
        .stdout(Stdio::piped())
        .spawn()
        .unwrap_or_else(|error| {
            panic!("cannot start the Lean oracle {}: {error}", oracle.display())
        });
    let mut stdin = child.stdin.take().expect("BUG: stdin is piped");
    let writer = std::thread::spawn(move || {
        stdin
            .write_all(input.as_bytes())
            .expect("the Lean oracle reads its input");
    });
    let output = child
        .wait_with_output()
        .expect("the Lean oracle runs to completion");
    writer.join().expect("BUG: the input writer does not panic");
    assert!(
        output.status.success(),
        "the Lean oracle failed with {}",
        output.status
    );
    let parsed: Json =
        serde_json::from_slice(&output.stdout).expect("the Lean oracle prints one JSON document");
    let reports = parsed["cases"]
        .as_array()
        .expect("the Lean oracle prints a list of cases");
    assert_eq!(reports.len(), count, "the Lean oracle reports every case");
    reports
        .iter()
        .map(|report| {
            if let Some(error) = report.get("error") {
                panic!("BUG: the Lean oracle rejects a generated case: {error}");
            }
            report["results"]
                .as_array()
                .expect("a Lean report lists its results")
                .clone()
        })
        .collect()
}
