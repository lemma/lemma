#![cfg(feature = "compiler")]

//! Observable order of reads, violations, explanations and cycle diagnostics.
#[path = "support/document.rs"]
pub mod document;
use document::{load_ok, present_paths};
use lemma_engine::data;

#[test]
fn or_asks_its_missing_operands_in_order() {
    let engine =
        load_ok("spec s\ndata a: boolean\ndata b: boolean\nrule r: a or b\nrule q: b or a\n");
    let answer = engine.evaluate("s", "2026", "2026", data! {}).unwrap();
    assert_eq!(present_paths(&answer, "r"), ["a", "b"]);
    assert_eq!(present_paths(&answer, "q"), ["b", "a"]);
    assert_eq!(
        answer["r"].violations()[0].to_string(),
        "Required data 'a' was not provided."
    );
}

#[test]
fn a_cell_shared_by_a_condition_and_a_guarded_body() {
    let engine = load_ok(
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
    for explain in [false, true] {
        let answer = engine
            .evaluate("s", "2026", "2026", data! {"x":10})
            .unwrap();
        if explain {
            assert!(answer["r"].explain().iter().all(|s| s.path() != "y"));
        }
        assert_eq!(present_paths(&answer, "r"), ["m"]);
        assert!(!answer["r"].needed().contains("y"));
    }
    let answer = engine.evaluate("s", "2026", "2026", data! {"x":1}).unwrap();
    assert_eq!(present_paths(&answer, "r"), ["m"]);
    assert!(answer["r"].needed().contains("y"));
}

#[test]
fn list_rows_ask_missing_fields_in_row_order() {
    let engine = load_ok(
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
    let answer = engine
        .evaluate(
            "order",
            "2026",
            "2026",
            data! {"lines":[{"quantity":1},{"price":2}]},
        )
        .unwrap();
    assert_eq!(
        present_paths(&answer, "order_total"),
        ["lines.1.price", "lines.2.quantity"]
    );
}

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

#[test]
fn a_forced_deferred_target_asks_its_inputs_in_order() {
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
"#,
    );
    let answer = engine.evaluate("outer", "2026", "2026", data! {}).unwrap();
    assert_eq!(present_paths(&answer, "result"), ["mode"]);
    for key in ["base", "extra"] {
        assert!(answer["result"].needed().contains(key));
    }
    let answer = engine
        .evaluate("outer", "2026", "2026", data! {"mode":"use"})
        .unwrap();
    assert_eq!(present_paths(&answer, "result"), ["base", "extra"]);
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
        .evaluate("lookup", "2026", "2026", lemma_engine::data! {})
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
        .evaluate("s", "2026", "2026", lemma_engine::data! {"x":3})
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
        assert_eq!(rules, [("p", "x * 2".to_owned())], "{child}");
    }
}

#[test]
fn a_rule_cycle_names_its_rules() {
    let code = "spec s\nrule a: b + 1\nrule b: a + 1\n";
    let cycle = document::planning_cycle(code);
    assert_eq!(cycle.rules, ["a", "b"]);
    assert_eq!(
        cycle
            .sites
            .iter()
            .map(|at| &code[at.start..at.end])
            .collect::<Vec<_>>(),
        ["b + 1", "b", "a + 1", "a"]
    );
}

#[test]
fn a_binding_reference_cycle_names_its_data() {
    let code = r#"
spec inner
data a: number
data b: number

spec outer
uses i: inner
  -> with a: i.b
  -> with b: i.a
"#;
    let cycle = document::planning_cycle(code);
    assert_eq!(cycle.data, ["i.a", "i.b"]);
    assert_eq!(
        cycle
            .sites
            .iter()
            .map(|at| &code[at.start..at.end])
            .collect::<Vec<_>>(),
        ["with a: i.b", "with b: i.a"]
    );
}
