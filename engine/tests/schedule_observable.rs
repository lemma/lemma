//! Observable behaviour a visiting order or a filled-or-not decision fixes: the order of
//! `missing_data`, which veto is reported, what an explanation narrates, and the exact
//! cycle messages. Evaluation must keep all of it whatever schedules the work.

include!("support/unavailable.rs");
#[path = "support/document.rs"]
pub mod document;

unavailable! { fixtures;
use indexmap::IndexMap;
use lemma::{DateTimeValue, Engine, EvaluateDataValue, Response};

fn load(code: &str) -> Engine {
    let mut engine = Engine::new();
    engine
        .load([(lemma::SourceType::Volatile, code.to_string())])
        .unwrap_or_else(|errors| panic!("load: {errors:?}"));
    engine
}

fn load_err(code: &str) -> String {
    let mut engine = Engine::new();
    engine
        .load([(lemma::SourceType::Volatile, code.to_string())])
        .expect_err("planning error")
        .errors
        .iter()
        .map(|error| error.to_string())
        .collect::<Vec<_>>()
        .join("\n")
}

fn lit(value: &str) -> EvaluateDataValue {
    EvaluateDataValue::Literal(value.to_string())
}

fn row(fields: &[(&str, &str)]) -> EvaluateDataValue {
    EvaluateDataValue::Map(
        fields
            .iter()
            .map(|(name, value)| (name.to_string(), lit(value)))
            .collect(),
    )
}

fn run(engine: &Engine, spec: &str, data: &[(&str, EvaluateDataValue)], explain: bool) -> Response {
    let data: IndexMap<String, EvaluateDataValue> = data
        .iter()
        .map(|(key, value)| (key.to_string(), value.clone()))
        .collect();
    engine
        .evaluate(None, spec, Some(&DateTimeValue::now()), data, None, explain)
        .expect("evaluate")
}

fn missing<'r>(response: &'r Response, rule: &str) -> &'r [String] {
    response.results[rule].missing_data()
}

fn veto(response: &Response, rule: &str) -> Option<String> {
    response.results[rule].veto_reason.clone()
}

/// Both operands of `or` are missing: they are asked in operand order.
}
unavailable! { "Per-rule missing input enumeration";
#[test]
fn or_asks_its_missing_operands_in_order() {
    let engine = load("spec s\ndata a: boolean\ndata b: boolean\nrule r: a or b\nrule q: b or a\n");
    let response = run(&engine, "s", &[], false);
    assert_eq!(missing(&response, "r"), ["a", "b"]);
    assert_eq!(missing(&response, "q"), ["b", "a"]);
    assert_eq!(
        veto(&response, "r").as_deref(),
        Some("Required data 'a' was not provided.")
    );
}
}

// `x > 5` is one cell in a condition and in a body another condition guards. The last
// `unless` is decided first; with `m` missing, the first condition still decides
// whether `y` is live: `x > 5` holds for `x = 10`, so `y` is not asked.
unavailable! { "Per-rule missing input enumeration";
#[test]
fn a_cell_shared_by_a_condition_and_a_guarded_body() {
    let engine = load(
        r#"
spec s
data x: number
data y: number
data m: boolean
rule r: false
  unless x > 5 or y > 5 then true
  unless m then x > 5
"#,
    );
    let response = run(&engine, "s", &[("x", lit("10"))], false);
    assert_eq!(missing(&response, "r"), ["m"]);
    let response = run(&engine, "s", &[("x", lit("10"))], true);
    assert_eq!(missing(&response, "r"), ["m"]);
    let response = run(&engine, "s", &[("x", lit("1"))], false);
    assert_eq!(missing(&response, "r"), ["m", "y"]);
}
}

// Missing fields of list rows are asked row by row, in row order.
unavailable! { "Per-rule missing input enumeration";
#[test]
fn list_rows_ask_missing_fields_in_row_order() {
    let engine = load(
        r#"
spec line
data price: number
data quantity: number
rule total: price * quantity

spec order
uses line
data lines: line list
rule order_total: lines -> sum lines.total
"#,
    );
    let rows = EvaluateDataValue::List(vec![row(&[("quantity", "1")]), row(&[("price", "2")])]);
    let response = run(&engine, "order", &[("lines", rows)], false);
    assert_eq!(
        missing(&response, "order_total"),
        ["lines.1.price", "lines.2.quantity"]
    );
}
}

// A key scan stops at the first row whose key is missing: later rows, and the wanted
// key, are not read.
#[test]
fn a_key_scan_stops_at_a_missing_key() {
    let engine = document::load_ok(
        r#"
spec item
data code: text
data price: number

spec shop
uses item
data items: item list
rule found: (items -> key code -> find "c").price
"#,
    );
    for explain in [false, true] {
        let response = engine
            .evaluate(
                "shop",
                "2026",
                lemma_engine::data! {
                    "items":[{"code":"a","price":1},{"price":2},{"code":"c","price":3}]
                },
            )
            .expect("evaluate");
        let found = &response["found"];
        let violations = found.violations();
        let [source] = violations.as_slice() else {
            panic!("one missing key expected: {violations:?}")
        };
        assert_eq!(source.path, "items.2.code");
        assert_eq!(source.requirement, lemma_engine::Requirement::Present);
        if explain {
            let graph = found.explain();
            assert_eq!(
                graph.to_string().lines().next(),
                Some("found: Required field 'code' was not provided on row 2 of list 'items'.")
            );
        }
        assert!(found.needed().contains("items.2.code"));
    }
}

// A rule a deferred binding reads asks every input it misses, in its own order, after
// the condition that decides whether the instance is read.
unavailable! { "Per-rule missing input enumeration";
#[test]
fn a_forced_deferred_target_asks_its_inputs_in_order() {
    let engine = load(
        r#"
spec inner
data x: number
rule total: x

spec outer
data base: number
data extra: number
data mode: text
rule rate: base + extra
uses i: inner
  -> with x: rate
rule result: 0
  unless mode is "use" then i.total
"#,
    );
    let response = run(&engine, "outer", &[], false);
    assert_eq!(missing(&response, "result"), ["mode", "base", "extra"]);
    let response = run(&engine, "outer", &[("mode", lit("use"))], false);
    assert_eq!(missing(&response, "result"), ["base", "extra"]);
}
}

// A dispatch over a scrutinee rule that vetoes reports that veto, and the explanation
// narrates the condition the reverse scan was evaluating.
#[test]
fn a_dispatch_over_a_vetoed_scrutinee_explains_its_condition() {
    let engine = document::load_ok(
        r#"
spec lookup
rule code: veto "no code"
rule name: "none"
  unless code is "NL" then "Netherlands"
  unless code is "BE" then "Belgium"
"#,
    );
    let response = engine
        .evaluate("lookup", "2026", lemma_engine::data! {})
        .expect("evaluate");
    let name = &response["name"];
    assert_eq!(name.violations()[0].message.as_deref(), Some("no code"));
    assert_eq!(name.explain().body(), "code is \"BE\"");
}

// A parent rule read by two children is one rule of each child's explanation, with
// the same body.
#[test]
fn a_parent_read_by_two_children_is_explained_once_in_each() {
    let engine = document::load_ok(
        "spec s\ndata x: number\nrule p: x * 2\nrule c1: p + 1\nrule c2: p + 2\n",
    );
    let response = engine
        .evaluate("s", "2026", lemma_engine::data! {"x":3})
        .expect("evaluate");
    for child in ["c1", "c2"] {
        let graph = response[child].explain();
        let rules = graph
            .iter()
            .filter_map(|step| {
                let name = step.member.as_deref()?;
                if name == child || step.op == "given" {
                    return None;
                }
                Some((name, step.body().expect("parent body")))
            })
            .collect::<Vec<_>>();
        assert_eq!(rules, [("p", "x * 2")], "{child}");
    }
}

#[test]
fn a_rule_cycle_names_its_rules() {
    assert_eq!(
        document::load_err("spec s\nrule a: b + 1\nrule b: a + 1\n"),
        "In spec 's': Validation error: Circular dependency (rules: a, b) at volatile:2:1\n\
         In spec 's': Validation error: Circular dependency (rules: a, b) at volatile:3:1"
    );
}

#[test]
fn a_binding_reference_cycle_names_its_data() {
    let message = document::load_err(
        r#"
spec inner
data a: number
data b: number

spec outer
uses i: inner
  -> with a: i.b
  -> with b: i.a
"#,
    );
    assert_eq!(
        message,
        "In spec 'outer': Validation error: Circular data reference (i.a, i.b) at volatile:7:1"
    );
}
