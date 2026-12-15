//! Missing row fields read by a rule on a named `uses` template are reported in consumer keys.

use crate::lists::*;
#[test]
fn template_row_missing_field_under_uses_is_alias_qualified() {
    let engine = load_ok(
        r#"
spec employee
data name: text
spec payroll
uses employee
data staff: employee list
rule first_name: (staff -> first).name
spec report
uses p: payroll
rule names: p.first_name
"#,
    );
    let response = evaluate(
        &engine,
        "report",
        data([("p.staff", InputValue::Rows(vec![Data::new()]))]),
    );
    assert_eq!(present_paths(&response, "names"), vec!["p.staff.1.name"]);
}

#[test]
fn spec_written_row_missing_field_is_named_in_each_reading_plan() {
    let engine = load_ok(
        r#"
spec employee
data name: text
data salary: number
spec payroll
uses employee
data staff: employee list
  -> with name: "ada"
rule pay: (staff -> first).salary
spec report
uses p: payroll
rule pay: p.pay
"#,
    );
    let own = evaluate(&engine, "payroll", Data::new());
    assert_eq!(present_paths(&own, "pay"), vec!["staff.1.salary"]);
    let consumer = evaluate(&engine, "report", Data::new());
    assert_eq!(present_paths(&consumer, "pay"), vec!["p.staff.1.salary"]);
}

// A deferred binding to a rule that misses several inputs asks for all of them,
// whether the instance read is reached, unreached, or read directly.
#[test]
fn deferred_binding_to_a_rule_asks_every_writer_input() {
    let engine = load_ok(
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
rule direct: i.total
"#,
    );
    let response = evaluate(&engine, "outer", Data::new());
    assert_eq!(present_paths(&response, "rate"), ["base", "extra"]);
    assert_eq!(present_paths(&response, "result"), ["mode"]);
    for key in ["mode", "base", "extra"] {
        assert!(response["result"].needed().contains(key), "{key}");
    }
    assert_eq!(present_paths(&response, "direct"), ["base", "extra"]);
    let response = evaluate(
        &engine,
        "outer",
        data([("mode", InputValue::Text("use".into()))]),
    );
    assert_eq!(present_paths(&response, "result"), ["base", "extra"]);
}

// The same in a list row: the row owns the binding, and the writer's inputs are row keys.
#[test]
fn deferred_binding_in_a_list_row_asks_every_writer_input() {
    let engine = load_ok(
        r#"
spec inner
data x: number
rule total: x

spec line
data base: number
data extra: number
rule rate: base + extra
uses i: inner
  -> with x: rate
rule t: i.total

spec order
uses line
data lines: line list
rule order_t: lines -> sum lines.t
rule first_t: (lines -> first).t
"#,
    );
    let response = evaluate(
        &engine,
        "order",
        data([("lines", InputValue::Rows(vec![Data::new()]))]),
    );
    assert_eq!(
        present_paths(&response, "order_t"),
        ["lines.1.base", "lines.1.extra"]
    );
    assert_eq!(
        present_paths(&response, "first_t"),
        ["lines.1.base", "lines.1.extra"]
    );
}

#[test]
fn deferred_binding_on_unreached_uses_asks_the_writer_input() {
    let engine = load_ok(
        r#"
spec inner
data x: number
rule total: x

spec outer
data base: number
data mode: text
rule rate: base
uses i: inner
  -> with x: rate
rule result: 0
  unless mode is "use" then i.total
"#,
    );
    let response = evaluate(&engine, "outer", Data::new());
    let missing = response["result"].needed();
    assert!(missing.contains("mode"));
    assert!(missing.contains("base"));
    assert!(!missing.contains("i.x"));
}

#[test]
fn template_row_missing_field_two_hops_under_uses_is_consumer_qualified() {
    let engine = load_ok(
        r#"
spec employee
data name: text
spec mid
uses employee
data staff: employee list
rule first_name: (staff -> first).name
spec payroll
uses q: mid
rule first_name: q.first_name
spec report
uses p: payroll
rule names: p.first_name
"#,
    );
    let response = evaluate(
        &engine,
        "report",
        data([("p.q.staff", InputValue::Rows(vec![Data::new()]))]),
    );
    assert_eq!(present_paths(&response, "names"), vec!["p.q.staff.1.name"]);
}
