//! Output paths, list/row result arms, Show list type and `value`.

use lemma_engine::InputValue;

fn filters(json: &serde_json::Value) -> Vec<(u64, u64)> {
    let steps = json["steps"].as_array().unwrap();
    let len = |step: &serde_json::Value| step["value"]["value"]["len"].as_u64().unwrap();
    steps
        .iter()
        .filter(|s| s["op"] == "filter")
        .map(|s| {
            (
                len(s),
                len(&steps[s["reads"][0].as_u64().unwrap() as usize]),
            )
        })
        .collect()
}

unavailable! { fixtures;
use crate::lists::{
    assert_contains, boolean, data, evaluate, evaluate_explain, list, lit, load_ok, map,
    missing_data,
};
use lemma::format_explanation;
use lemma::result_value::RuleResultValue;
use lemma::{ExplanationNode, ListKey, TypeSpecification};
}
unavailable! { "Per-rule missing input enumeration";
#[test]
fn missing_data_uses_row_numbers() {
    let engine = load_ok(
        r#"
spec menu_item
data drink: text
data price: measure
  -> unit eur: 1.00
spec coffee_order
uses menu_item
data menu: menu_item list
  -> key drink
  -> with drink: "espresso"
  -> with drink: "latte"
rule cheapest:
  menu -> min price
"#,
    );
    let paths = missing_data(&evaluate(&engine, "coffee_order", data(&[])), "cheapest");
    assert!(paths.iter().any(|path| path == "menu.1.price"), "{paths:?}");
    assert!(paths.iter().any(|path| path == "menu.2.price"), "{paths:?}");
}
}

#[test]
fn explanations_name_rows_by_number_and_show_keys() {
    let engine = crate::document::load_ok(
        r#"
spec menu_item
data drink: text
data price: measure
  -> unit eur: 1.00
spec coffee_order
uses menu_item
data menu: menu_item list
  -> key drink
  -> with drink: "espresso", price: 2.50 eur
  -> with drink: "latte", price: 3.50 eur
rule cheapest:
  menu -> min price
"#,
    );
    let answer = engine
        .evaluate("coffee_order", "2026", lemma_engine::data! {})
        .unwrap();
    let graph = answer["cheapest"].explain();
    let text = graph.to_string();
    let json = serde_json::to_value(graph).unwrap();
    assert_eq!(graph.row_keys.len(), 2);
    for (row, drink, price) in [
        ("menu.1", "espresso", "2.5 eur"),
        ("menu.2", "latte", "3.5 eur"),
    ] {
        let [key] = graph.row_keys[row][..] else {
            panic!("one key")
        };
        assert_eq!(graph[key].member.as_deref(), Some("drink"));
        assert_eq!(graph[key].format(), Some(drink));
        assert_eq!(json["row_keys"][row], serde_json::json!([key]));
        assert_eq!(
            text.lines()
                .filter(
                    |line| line.split_whitespace().collect::<Vec<_>>().ends_with(&[
                        "drink:",
                        &format!("{drink},"),
                        "price:",
                        price.split_once(' ').unwrap().0,
                        "eur"
                    ])
                )
                .count(),
            1,
            "{text}"
        );
    }
}

#[test]
fn explanation_writes_sort_as_source_and_rows_once() {
    let engine = crate::document::load_ok(
        r#"
spec employee
data name: text
data salary: measure
  -> unit eur: 1.00
spec payroll
uses employee
data staff: employee list
  -> with name: "Ada", salary: 9000 eur
  -> with name: "Grace", salary: 9500 eur
rule top_earner:
  staff -> sort salary desc -> first
"#,
    );
    let answer = engine
        .evaluate("payroll", "2026", lemma_engine::data! {})
        .unwrap();
    let graph = answer["top_earner"].explain();
    let text = graph.to_string();
    assert_eq!(graph.body(), "staff -> sort salary desc -> first");
    assert_eq!(
        text.lines()
            .filter(|s| s.ends_with("staff -> sort salary desc -> first"))
            .count(),
        1,
        "{text}"
    );
    for line in ["1. salary: 9000 eur", "2. salary: 9500 eur"] {
        assert_eq!(
            text.lines().filter(|s| s.ends_with(line)).count(),
            1,
            "{text}"
        );
    }
}

#[test]
fn explanation_keeps_row_reads_of_per_row_arguments() {
    let engine = crate::document::load_ok(
        r#"
spec employee
data salary: measure
  -> unit eur: 1.00
rule bonus:
  salary * 10%
spec payroll
uses employee
data staff: employee list
  -> with salary: 9000 eur
  -> with salary: 9500 eur
rule high_bonus:
  staff -> where salary > 9200 eur -> sum bonus
"#,
    );
    let answer = engine
        .evaluate("payroll", "2026", lemma_engine::data! {})
        .unwrap();
    let graph = answer["high_bonus"].explain();
    let text = graph.to_string();
    let json = serde_json::to_value(graph).unwrap();
    assert_eq!(
        graph.body(),
        "staff -> where salary > 9_200 eur -> sum bonus"
    );
    assert_eq!(
        graph
            .iter()
            .filter(|s| s.member.as_deref() == Some("bonus"))
            .map(|s| s.path())
            .collect::<Vec<_>>(),
        ["staff.2.bonus"]
    );
    assert!(
        text.lines().any(|l| l.ends_with("bonus: 950 eur")),
        "{text}"
    );
    assert!(
        text.lines().any(|l| l.ends_with("salary: 9500 eur")),
        "{text}"
    );
    assert_eq!(filters(&json), [(1, 2)]);
}

unavailable! { "Formatted rule result strings";
#[test]
fn list_valued_rule_result_arm() {
    let engine = load_ok(
        r#"
spec fares_card
data money: measure
  -> unit eur: 1.00
data fares: money list
  -> with 89 eur, 120 eur
rule high:
  fares -> where >= 100 eur
"#,
    );
    let response = evaluate(&engine, "fares_card", data(&[]));
    let result = response
        .results
        .get("high")
        .expect("high")
        .result
        .as_ref()
        .expect("list result");
    let rows = result.list.as_ref().expect("list arm");
    assert_eq!(rows.len(), 1);
    assert_eq!(rows[0].result.as_deref(), Some("120 eur"));
}
}

unavailable! { "Formatted rule result strings";
#[test]
fn row_valued_rule_result_arm() {
    let engine = load_ok(
        r#"
spec menu_item
data drink: text
data price: measure
  -> unit eur: 1.00
spec coffee_order
uses menu_item
data menu: menu_item list
  -> key drink
  -> with drink: "espresso", price: 2.50 eur
data ordered: text
  -> with "espresso"
rule selected_drink:
  menu -> find ordered
"#,
    );
    let response = evaluate(&engine, "coffee_order", data(&[]));
    let result = response
        .results
        .get("selected_drink")
        .expect("selected_drink")
        .result
        .as_ref()
        .expect("row result");
    // A row written in the spec is a planned instance: it publishes as the `spec`
    // arm with a `row` path segment, not as a run-data row.
    assert!(
        result.row.is_none(),
        "a spec-written row is not a run-data row"
    );
    let instance = result.spec.as_ref().expect("spec arm");
    assert_eq!(instance.spec, "menu_item");
    assert_eq!(instance.instance, "menu.1");
    assert_eq!(instance.path.len(), 1);
    assert_eq!(instance.path[0].uses, "menu");
    assert_eq!(instance.path[0].row, Some(1));
    assert_eq!(instance.path[0].spec, "menu_item");
    assert!(response.rows.is_empty());
    assert_eq!(
        instance
            .data
            .get("drink")
            .and_then(|slot| slot.result.as_ref())
            .and_then(|value| value.text.as_deref()),
        Some("espresso")
    );
}
}

unavailable! { "Formatted rule result strings";
#[test]
fn list_of_rows_result_references_every_row() {
    let engine = load_ok(
        r#"
spec line
data qty: number
spec order
uses line
data lines: line list
  -> with qty: 1
  -> with qty: 0
  -> with qty: 3
rule positive:
  lines -> where qty > 0
"#,
    );
    let response = evaluate(&engine, "order", data(&[]));
    let result = response
        .results
        .get("positive")
        .and_then(|rule| rule.result.as_ref())
        .expect("positive");
    let rows = result.list.as_ref().expect("list arm");
    let instances: Vec<&str> = rows
        .iter()
        .map(|row| row.spec.as_ref().expect("spec arm").instance.as_str())
        .collect();
    assert_eq!(instances, ["lines.1", "lines.3"]);
    let row_segments: Vec<Option<usize>> = rows
        .iter()
        .map(|row| row.spec.as_ref().expect("spec arm").path[0].row)
        .collect();
    assert_eq!(row_segments, [Some(1), Some(3)]);
    let quantities: Vec<Option<&str>> = rows
        .iter()
        .map(|row| {
            row.spec
                .as_ref()
                .expect("spec arm")
                .data
                .get("qty")
                .and_then(|slot| slot.result.as_ref())
                .and_then(|value| value.result.as_deref())
        })
        .collect();
    assert_eq!(quantities, [Some("1"), Some("3")]);
    assert!(
        response.rows.is_empty(),
        "spec-written rows fill no row table"
    );
}
}

unavailable! { "Literal and nested input bindings";
#[test]
fn row_reached_by_several_rules_is_filled_once() {
    let engine = load_ok(
        r#"
spec part
data components: part list
data own_cost: number
rule first_child:
  components -> first
rule last_child:
  components -> last
"#,
    );
    let response = evaluate(
        &engine,
        "part",
        data(&[
            ("own_cost", crate::lists::lit("1")),
            (
                "components",
                crate::lists::list(vec![crate::lists::map(&[
                    ("own_cost", crate::lists::lit("2")),
                    (
                        "components",
                        crate::lists::list(vec![crate::lists::map(&[(
                            "own_cost",
                            crate::lists::lit("3"),
                        )])]),
                    ),
                ])]),
            ),
        ]),
    );
    let index_of = |rule: &str| {
        response
            .results
            .get(rule)
            .and_then(|result| result.result.as_ref())
            .and_then(|value| value.row.as_ref())
            .unwrap_or_else(|| panic!("{rule} row arm"))
            .index
    };
    assert_eq!(index_of("first_child"), index_of("last_child"));
    assert_eq!(
        response.rows.len(),
        2,
        "the child and the grandchild, each once"
    );
    let child = &response.rows[index_of("first_child")];
    let grandchild_index = child
        .rules
        .get("first_child")
        .and_then(|rule| rule.result.as_ref())
        .and_then(|value| value.row.as_ref())
        .expect("grandchild row arm")
        .index;
    assert_eq!(
        child
            .rules
            .get("last_child")
            .and_then(|rule| rule.result.as_ref())
            .and_then(|value| value.row.as_ref())
            .expect("grandchild row arm")
            .index,
        grandchild_index
    );
}
}

unavailable! { "Resolved spec, dependency and constraint inspection";
#[test]
fn value_list_result_rebuilds_literal() {
    let engine = load_ok(
        r#"
spec fares_card
data money: measure
  -> unit eur: 1.00
  -> unit cent: 100
data fares: money list
  -> with 89 eur, 12000 cent
rule all_fares:
  fares
"#,
    );
    let response = evaluate(&engine, "fares_card", data(&[]));
    let rule = response.results.get("all_fares").expect("all_fares");
    let literal = rule.to_literal();
    let rows = match &literal.value {
        lemma::ValueKind::List(rows) => rows,
        other => panic!("expected list literal, got {other:?}"),
    };
    let shown: Vec<String> = rows
        .iter()
        .map(|row| row.to_literal().display_value_with_type(&row.lemma_type))
        .collect();
    assert_eq!(shown, ["89 eur", "12000 cent"]);
}
}

unavailable! { "Resolved spec, dependency and constraint inspection";
#[test]
fn show_exposes_list_type_and_value() {
    let engine = load_ok(
        r#"
spec fares_card
data money: measure
  -> unit eur: 1.00
data fares: money list
  -> with 89 eur, 120 eur
rule total:
  fares -> sum
"#,
    );
    let show = engine
        .show(None, "fares_card", Some(&crate::lists::now()))
        .expect("show");
    let fares = show.data.get("fares").expect("fares");
    match &fares.lemma_type.specifications {
        TypeSpecification::List { key, .. } => {
            assert_eq!(*key, ListKey::Numbered);
        }
        other => panic!("expected List type, got {other:?}"),
    }
    let committed = fares.value.as_ref().expect("value");
    let rows: &Vec<RuleResultValue> = committed.list.as_ref().expect("list value");
    assert_eq!(rows.len(), 2);
}
}
unavailable! { fixtures;
fn show_list_value(engine: &lemma::Engine, spec: &str, list: &str) -> Option<RuleResultValue> {
    engine
        .show(None, spec, Some(&crate::lists::now()))
        .expect("show")
        .data
        .get(list)
        .unwrap_or_else(|| panic!("{list} missing from Show.data"))
        .value
        .clone()
}

fn field_results(row: &RuleResultValue) -> Vec<(String, String)> {
    row.fields
        .as_ref()
        .expect("row fields")
        .iter()
        .map(|(name, value)| (name.clone(), value.result.clone().expect("field result")))
        .collect()
}
}
unavailable! { "Resolved rule type information";
#[test]
fn show_instance_list_value_lists_source_row_fields() {
    let engine = load_ok(
        r#"
spec menu_item
data drink: text
  -> options "espresso", "latte"
data price: measure
  -> unit eur: 1.00

spec coffee_order
uses menu_item
data menu: menu_item list
  -> key drink
  -> with drink: "espresso", price: 2.50 eur
  -> with drink: "latte"
rule cheapest:
  menu -> min price
"#,
    );
    let value = show_list_value(&engine, "coffee_order", "menu").expect("menu value");
    assert_eq!(value.result, None);
    let rows = value.list.as_ref().expect("list");
    assert_eq!(rows.len(), 2);
    assert!(rows.iter().all(|row| row.result.is_none()), "{rows:?}");
    assert_eq!(
        field_results(&rows[0]),
        [
            ("drink".to_string(), "espresso".to_string()),
            ("price".to_string(), "2.5 eur".to_string()),
        ]
    );
    assert_eq!(
        field_results(&rows[1]),
        [("drink".to_string(), "latte".to_string())]
    );
    assert!(rows[0].fields.as_ref().expect("fields")["price"]
        .measure
        .is_some());
    let text = engine
        .show(None, "coffee_order", Some(&crate::lists::now()))
        .expect("show")
        .to_string();
    assert_contains(
        &text,
        "value:\n      1: drink espresso, price 2.5 eur\n      2: drink latte",
    );
}
}

unavailable! { "Resolved rule type information";
#[test]
fn show_instance_list_value_names_dotted_row_fields() {
    let engine = load_ok(
        r#"
spec article
data price: number
spec line
data quantity: number
uses article: article
rule total: quantity * article.price
spec order
uses line
data lines: line list
  -> with quantity: 2, article.price: 5
rule all_totals: lines -> sum total
"#,
    );
    let value = show_list_value(&engine, "order", "lines").expect("lines value");
    let rows = value.list.as_ref().expect("list");
    assert_eq!(
        field_results(&rows[0]),
        [
            ("quantity".to_string(), "2".to_string()),
            ("article.price".to_string(), "5".to_string()),
        ]
    );
}
}

unavailable! { "Resolved rule type information";
#[test]
fn show_instance_list_value_names_referenced_row_fields() {
    let engine = load_ok(
        r#"
spec bracket
data threshold: number
data rate: number
data income: number
rule applies: income > threshold
spec tax
data income: number
uses bracket
data brackets: bracket list
  -> with threshold: 0, rate: 0.36, income: income
  -> with threshold: 38000, rate: 0.5, income: income
rule applicable: brackets -> where applies -> count
"#,
    );
    let value = show_list_value(&engine, "tax", "brackets").expect("brackets value");
    let rows = value.list.as_ref().expect("list");
    assert_eq!(rows.len(), 2);
    let first = rows[0].fields.as_ref().expect("fields");
    assert_eq!(first["threshold"].result.as_deref(), Some("0"));
    assert_eq!(first["rate"].result.as_deref(), Some("0.36"));
    assert_eq!(first["income"].reference.as_deref(), Some("income"));
    assert_eq!(
        rows[1].fields.as_ref().expect("fields")["income"]
            .reference
            .as_deref(),
        Some("income")
    );
}
}

unavailable! { "Resolved rule type information";
#[test]
fn show_instance_list_value_names_named_instance_row_references() {
    let engine = load_ok(
        r#"
spec employee
data name: text
data salary: measure
  -> unit eur: 1.00
spec payroll
uses ada: employee
  -> with name: "Ada", salary: 9000 eur
uses grace: employee
  -> with name: "Grace", salary: 9500 eur
uses employee
data staff: employee list
  -> with ada, grace
rule total: staff -> sum salary
"#,
    );
    let value = show_list_value(&engine, "payroll", "staff").expect("staff value");
    let rows = value.list.as_ref().expect("list");
    assert_eq!(rows.len(), 2);
    // Each row copies the named instance's written fields as its own cells.
    let first = rows[0].fields.as_ref().expect("fields");
    assert_eq!(first["name"].result.as_deref(), Some("Ada"));
    assert_eq!(first["salary"].result.as_deref(), Some("9000 eur"));
    assert!(first["name"].reference.is_none());
    let second = rows[1].fields.as_ref().expect("fields");
    assert_eq!(second["name"].result.as_deref(), Some("Grace"));
    assert_eq!(second["salary"].result.as_deref(), Some("9500 eur"));
    assert!(second["salary"].reference.is_none());
}
}

unavailable! { "Resolved spec, dependency and constraint inspection";
#[test]
fn show_omits_sealed_import_list_input() {
    let engine = load_ok(
        r#"
spec item
data name: text
data children: item list
spec catalog
uses root: item
  -> with name: "root", children: left, right
uses left: item
  -> with name: "left"
uses right: item
  -> with name: "right"
rule child_count: root.children -> count
"#,
    );
    let show = engine
        .show(None, "catalog", Some(&crate::lists::now()))
        .expect("show");
    assert!(!show.data.contains_key("root.children"));
}
}

unavailable! { "Resolved rule type information";
#[test]
fn show_instance_list_without_source_rows_has_no_value() {
    let engine = load_ok(
        r#"
spec employee
data salary: number
spec payroll
uses employee
data staff: employee list
rule total: staff -> sum salary
spec part
data weight: number
data components: part list
rule total: weight + (components -> sum total)
"#,
    );
    assert_eq!(show_list_value(&engine, "payroll", "staff"), None);
    assert_eq!(show_list_value(&engine, "part", "components"), None);
}
}

unavailable! { "Resolved spec, dependency and constraint inspection";
#[test]
fn show_has_no_fill() {
    let engine = load_ok(
        r#"
spec sample
data n: number
  -> with 42
rule r: n
"#,
    );
    let show = engine
        .show(None, "sample", Some(&crate::lists::now()))
        .expect("show");
    let entry = show.data.get("n").expect("n");
    assert!(entry.value.is_some());
}
}

#[test]
fn left_shaped_row_rule_explanation() {
    let engine = crate::document::load_ok(
        r#"
spec units
uses lu: lemma std
data money: measure
  -> unit eur: 1
  -> unit usd: 0.84
data price_per_weight: measure
  -> unit eur_per_kg: eur/kilogram

spec processing
uses units
uses lu: lemma std
data type: text
  -> options "finish_a", "finish_b"
data weight: lu.mass
data price: units.price_per_weight
data enabled: boolean
rule cost:
  0 eur
  unless enabled then price * weight

spec line_item
uses lu: lemma std
uses units
uses step: processing
data processing: step list
  -> with weight: weight, price: processing_price, type: "finish_a", enabled: finish_a
  -> with weight: weight, price: processing_price, type: "finish_b", enabled: finish_b
data weight: lu.mass
data price: units.price_per_weight
data processing_price: units.price_per_weight
data finish_a: boolean
data finish_b: boolean
rule cost:
  price * weight + (processing -> where enabled -> sum cost)

spec calc
uses units
uses line_item
data items: line_item list
rule total_price:
  (items -> sum cost) as usd
"#,
    );
    let answer=engine.evaluate("calc", "2026",lemma_engine::data!{"items":[{"price":InputValue::Amount(14.into(),"eur_per_kg".into()),"weight":InputValue::Amount(50.into(),"kilogram".into()),"finish_a":false,"finish_b":true,"processing_price":InputValue::Amount(4.into(),"eur_per_kg".into())}]}).unwrap();
    let graph = answer["total_price"].explain();
    let text = graph.to_string();
    let json = serde_json::to_value(graph).unwrap();
    assert!(text.lines().any(|l| l.ends_with("cost: 900 eur")), "{text}");
    assert!(text.lines().any(|l| l.ends_with("cost: 200 eur")), "{text}");
    assert!(
        text.lines().any(|l| l.ends_with("price: 14 eur_per_kg")),
        "{text}"
    );
    assert!(
        text.lines().any(|l| l.ends_with("weight: 50 kilogram")),
        "{text}"
    );
    assert!(!text
        .lines()
        .any(|l| l.ends_with("items: items.1") || l.ends_with("are enabled")));
    assert_eq!(filters(&json), [(1, 2)]);
    let costs: Vec<_> = graph
        .iter()
        .enumerate()
        .filter(|(_, s)| s.member.as_deref() == Some("cost"))
        .collect();
    assert_eq!(costs.len(), 2);
    for (i, step) in costs {
        assert!(step.body().is_some_and(|s| !s.is_empty()));
        assert!(graph
            .iter()
            .any(|s| s.op == "project" && s.reads.last() == Some(&i)));
        assert_eq!(json["steps"][i]["body"], step.body().unwrap());
    }
    assert_eq!(
        graph
            .iter()
            .find(|s| s.path() == "items.1.cost")
            .unwrap()
            .format(),
        Some("900 eur")
    );
    assert_eq!(
        graph
            .iter()
            .find(|s| s.path() == "items.1.processing.2.cost")
            .unwrap()
            .format(),
        Some("200 eur")
    );
}

// List owned by an imported spec (`uses bag` where `bag` has the list). Root-owned
// lists (left_shaped above) already narrate row rules; import-owned lists must too.
#[test]
fn import_owned_list_row_rule_explanation() {
    let engine = crate::document::load_ok(
        r#"
spec line
data amount: number
rule aandeel:
  amount * 2

spec bag
uses line
data regels: line list
  -> with amount: 1
  -> with amount: 3
rule total:
  regels -> sum aandeel

spec consumer
uses bag
rule answer:
  bag.total
"#,
    );
    let answer = engine
        .evaluate("consumer", "2026", lemma_engine::data! {})
        .unwrap();
    let graph = answer["answer"].explain();
    let text = graph.to_string();
    assert!(text.lines().any(|l| l.ends_with("aandeel: 6")), "{text}");
    let root_owned = engine
        .evaluate("bag", "2026", lemma_engine::data! {})
        .unwrap();
    for g in [graph, root_owned["total"].explain()] {
        let total = g
            .iter()
            .find(|s| s.member.as_deref() == Some("total"))
            .unwrap();
        let rows: Vec<_> = total
            .reads
            .iter()
            .filter_map(|&id| {
                let field = &g[id];
                (field.op == "project").then(|| &g[*field.reads.last().unwrap()])
            })
            .collect();
        assert_eq!(rows.len(), 2);
        for step in rows {
            assert_eq!(step.member.as_deref(), Some("aandeel"));
            assert!(step.body().is_some_and(|s| !s.is_empty()));
        }
    }
}
unavailable! { fixtures;
fn first_rule_ref(nodes: &[ExplanationNode]) -> Option<&ExplanationNode> {
    for node in nodes {
        match node {
            ExplanationNode::RuleRef { .. } => return Some(node),
            ExplanationNode::Compose { operands, .. }
            | ExplanationNode::Conversion { operands, .. }
            | ExplanationNode::ListCommand { operands, .. } => {
                if let Some(found) = first_rule_ref(operands) {
                    return Some(found);
                }
            }
            ExplanationNode::Row { key, fields, .. } => {
                if let Some(found) = first_rule_ref(key) {
                    return Some(found);
                }
                if let Some(found) = first_rule_ref(fields) {
                    return Some(found);
                }
            }
            ExplanationNode::Filter { children, .. } => {
                if let Some(found) = first_rule_ref(children) {
                    return Some(found);
                }
            }
            ExplanationNode::Data { .. }
            | ExplanationNode::DataUnused { .. }
            | ExplanationNode::Veto { .. } => {}
        }
    }
    None
}

fn first_rule_ref_named<'a>(
    nodes: &'a [ExplanationNode],
    rule: &str,
) -> Option<&'a ExplanationNode> {
    for node in nodes {
        match node {
            ExplanationNode::RuleRef { name, .. } if name.rule == rule => return Some(node),
            ExplanationNode::Compose { operands, .. }
            | ExplanationNode::Conversion { operands, .. }
            | ExplanationNode::ListCommand { operands, .. } => {
                if let Some(found) = first_rule_ref_named(operands, rule) {
                    return Some(found);
                }
            }
            ExplanationNode::Row { key, fields, .. } => {
                if let Some(found) = first_rule_ref_named(key, rule) {
                    return Some(found);
                }
                if let Some(found) = first_rule_ref_named(fields, rule) {
                    return Some(found);
                }
            }
            ExplanationNode::Filter { children, .. } => {
                if let Some(found) = first_rule_ref_named(children, rule) {
                    return Some(found);
                }
            }
            ExplanationNode::RuleRef { .. }
            | ExplanationNode::Data { .. }
            | ExplanationNode::DataUnused { .. }
            | ExplanationNode::Veto { .. } => {}
        }
    }
    None
}
}
#[test]
fn filter_zero_of_two_are_enabled() {
    let engine = crate::document::load_ok(
        r#"
spec item
data enabled: boolean
data price: measure
  -> unit eur: 1.00
rule cost: price
spec bag
uses item
data items: item list
  -> with enabled: false, price: 1 eur
  -> with enabled: false, price: 2 eur
rule total: items -> where enabled -> sum cost
"#,
    );
    let answer = engine
        .evaluate("bag", "2026", lemma_engine::data! {})
        .unwrap();
    let graph = answer["total"].explain();
    let text = graph.to_string();
    let json = serde_json::to_value(graph).unwrap();
    assert_eq!(graph.body(), "items -> where enabled -> sum cost");
    assert!(graph.iter().all(|s| s.member.as_deref() != Some("cost")));
    assert!(!text.lines().any(|l| l.ends_with("0 of 2 are enabled")));
    assert_eq!(filters(&json), [(0, 2)]);
}

#[test]
fn filter_chained_where_nests_summaries() {
    let engine = crate::document::load_ok(
        r#"
spec employee
data active: boolean
data salary: measure
  -> unit eur: 1.00
rule pay: salary
spec payroll
uses employee
data staff: employee list
  -> with active: true, salary: 1000 eur
  -> with active: true, salary: 2000 eur
  -> with active: false, salary: 3000 eur
rule total:
  staff -> where active -> where salary > 1500 eur -> sum pay
"#,
    );
    let answer = engine
        .evaluate("payroll", "2026", lemma_engine::data! {})
        .unwrap();
    let graph = answer["total"].explain();
    let text = graph.to_string();
    let json = serde_json::to_value(graph).unwrap();
    assert_eq!(
        graph.body(),
        "staff -> where active -> where salary > 1_500 eur -> sum pay"
    );
    assert!(text.lines().any(|l| l.ends_with("pay: 2000 eur")), "{text}");
    assert_eq!(filters(&json), [(2, 3), (1, 2)]);
}

#[test]
fn value_list_where_filter_summary() {
    let engine = crate::document::load_ok(
        r#"
spec fares_card
data money: measure
  -> unit eur: 1.00
data fares: money list
  -> with 89 eur, 120 eur
rule high: fares -> where > 100 eur -> count
"#,
    );
    let answer = engine
        .evaluate("fares_card", "2026", lemma_engine::data! {})
        .unwrap();
    let graph = answer["high"].explain();
    let json = serde_json::to_value(graph).unwrap();
    assert_eq!(graph.body(), "fares -> where > 100 eur -> count");
    assert_eq!(filters(&json), [(1, 2)]);
    assert_eq!(
        json["steps"].as_array().unwrap().last().unwrap()["pipeline"]["commands"][0]["stage"],
        "where > 100 eur"
    );
}

#[test]
fn appended_row_label_in_explanation() {
    let engine = crate::document::load_ok(
        r#"
spec employee
data salary: measure
  -> unit eur: 1.00
spec payroll
uses employee
data staff: employee list
  -> with salary: 1000 eur
rule total:
  staff -> with salary: 2000 eur -> sum salary
"#,
    );
    let answer = engine
        .evaluate("payroll", "2026", lemma_engine::data! {})
        .unwrap();
    let graph = answer["total"].explain();
    let text = graph.to_string();
    assert!(
        text.lines().any(|l| l.ends_with("1. salary: 1000 eur")),
        "{text}"
    );
    assert!(
        text.lines()
            .any(|l| l.ends_with("appended 2. salary: 2000 eur")),
        "{text}"
    );
}

#[test]
fn stacked_rows_use_tree_connectors() {
    let engine = crate::document::load_ok(
        r#"
spec employee
data salary: measure
  -> unit eur: 1.00
spec payroll
uses employee
data staff: employee list
  -> with salary: 1000 eur
  -> with salary: 2000 eur
rule total: staff -> sum salary
"#,
    );
    let answer = engine
        .evaluate("payroll", "2026", lemma_engine::data! {})
        .unwrap();
    let graph = answer["total"].explain();
    let text = graph.to_string();
    assert_eq!(
        text.lines().skip(2).collect::<Vec<_>>(),
        ["   ├─ 1. salary: 1000 eur", "   └─ 2. salary: 2000 eur"]
    );
}
unavailable! { fixtures;
fn find_type<'a>(value: &'a serde_json::Value, type_name: &str) -> Option<&'a serde_json::Value> {
    if value.get("type").and_then(|t| t.as_str()) == Some(type_name) {
        return Some(value);
    }
    match value {
        serde_json::Value::Object(map) => map.values().find_map(|v| find_type(v, type_name)),
        serde_json::Value::Array(items) => items.iter().find_map(|v| find_type(v, type_name)),
        _ => None,
    }
}
}
unavailable! { "Formatted rule result strings";
#[test]
fn appended_row_reference_has_no_instance_label() {
    let engine = load_ok(
        r#"
spec menu_item
data drink: text
data price: measure
  -> unit eur: 1.00
spec coffee_order
uses menu_item
data menu: menu_item list
  -> key drink
  -> with drink: "espresso", price: 2.50 eur
rule extended:
  menu -> with drink: "mocha", price: 4 eur
"#,
    );
    let response = evaluate(&engine, "coffee_order", data(&[]));
    let extended = response
        .results
        .get("extended")
        .and_then(|rule| rule.result.as_ref())
        .expect("extended");
    let items = extended.list.as_ref().expect("list arm");
    let appended = &items[1];
    let row = appended
        .row
        .as_ref()
        .expect("appended row is a run-data row");
    assert!(row.instance.is_none(), "an appended row has no data path");
    let filled = &response.rows[row.index];
    assert_eq!(filled.spec, "menu_item");
    assert_eq!(
        filled
            .data
            .get("drink")
            .and_then(|slot| slot.result.as_ref())
            .and_then(|value| value.text.as_deref()),
        Some("mocha")
    );
}
}

unavailable! { "Formatted rule result strings";
#[test]
fn appended_row_bound_instance_publishes_row_relative_path() {
    let engine = load_ok(
        r#"
spec item
data target: number
spec line
data amount: number
uses i1: item
  -> with target: base
rule base: amount * 10
rule pick: i1
spec order
uses line
data lines: line list
  -> with amount: 1
rule more:
  lines -> with amount: 2
rule final:
  more -> last
rule picked_target:
  final.pick
"#,
    );
    let response = evaluate(&engine, "order", data(&[]));
    let picked = response
        .results
        .get("picked_target")
        .and_then(|rule| rule.result.as_ref())
        .expect("picked_target");
    let row = picked.row.as_ref().expect("row arm");
    assert_eq!(row.instance.as_deref(), Some("i1"));
    assert_eq!(response.rows[row.index].spec, "line");
}
}

unavailable! { "Literal and nested input bindings";
#[test]
fn evaluation_data_row_reference_keeps_its_data_path() {
    let engine = load_ok(
        r#"
spec line
data qty: number
spec order
uses line
data lines: line list
rule initial:
  lines -> last
"#,
    );
    let response = evaluate(
        &engine,
        "order",
        data(&[("lines", list(vec![map(&[("qty", lit("5"))])]))]),
    );
    let initial = response
        .results
        .get("initial")
        .and_then(|rule| rule.result.as_ref())
        .expect("initial");
    let row = initial.row.as_ref().expect("row arm");
    assert_eq!(row.instance.as_deref(), Some("lines.1"));
}
}

unavailable! { "Formatted rule result strings";
#[test]
fn appended_row_measure_field_publishes_written_unit() {
    let engine = load_ok(
        r#"
spec menu_item
data drink: text
data price: measure
  -> unit eur: 1.00
spec coffee_order
uses menu_item
data menu: menu_item list
  -> key drink
  -> with drink: "espresso", price: 2.50 eur
rule extended:
  menu -> with drink: "mocha", price: 4 eur
"#,
    );
    let response = evaluate(&engine, "coffee_order", data(&[]));
    let extended = response
        .results
        .get("extended")
        .and_then(|rule| rule.result.as_ref())
        .expect("extended");
    let appended = &extended.list.as_ref().expect("list arm")[1];
    let row = appended
        .row
        .as_ref()
        .expect("appended row is a run-data row");
    let price = &response.rows[row.index]
        .data
        .get("price")
        .and_then(|slot| slot.result.as_ref())
        .expect("price slot");
    assert_eq!(price.unit.as_deref(), Some("eur"));
    assert!(price.measure.is_some(), "price is a measure");
}
}

unavailable! { "Literal and nested input bindings";
#[test]
fn evaluation_data_row_measure_field_publishes_written_unit() {
    let engine = load_ok(
        r#"
spec line
data qty: number
data price: measure
  -> unit eur: 1.00
spec order
uses line
data lines: line list
rule initial:
  lines -> last
"#,
    );
    let response = evaluate(
        &engine,
        "order",
        data(&[(
            "lines",
            list(vec![map(&[("qty", lit("5")), ("price", lit("4 eur"))])]),
        )]),
    );
    let initial = response
        .results
        .get("initial")
        .and_then(|rule| rule.result.as_ref())
        .expect("initial");
    let row = initial.row.as_ref().expect("row arm");
    let price = &response.rows[row.index]
        .data
        .get("price")
        .and_then(|slot| slot.result.as_ref())
        .expect("price slot");
    assert_eq!(price.unit.as_deref(), Some("eur"));
    assert!(price.measure.is_some(), "price is a measure");
}
}
