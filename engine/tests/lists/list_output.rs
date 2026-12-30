//! Output paths, list/row result arms, Show list type and `value`.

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

use crate::lists::*;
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
  -> add drink: "espresso"
  -> add drink: "latte"
rule cheapest:
  menu -> min price
"#,
    );
    let paths = present_paths(&evaluate(&engine, "coffee_order", Data::new()), "cheapest");
    assert!(paths.iter().any(|path| path == "menu.1.price"), "{paths:?}");
    assert!(paths.iter().any(|path| path == "menu.2.price"), "{paths:?}");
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
  -> add drink: "espresso", price: 2.50 eur
  -> add drink: "latte", price: 3.50 eur
rule cheapest:
  menu -> min price
"#,
    );
    let answer = engine
        .evaluate("coffee_order", "2026", "2026", lemma_engine::data! {})
        .unwrap();
    let graph = answer["cheapest"].explain();
    let text = graph.to_string();
    let json = serde_json::to_value(graph).unwrap();
    assert_eq!(graph.row_keys().len(), 2);
    for (row, drink, price) in [
        ("menu.1", "espresso", "2.5 eur"),
        ("menu.2", "latte", "3.5 eur"),
    ] {
        let [key] = graph.row_keys()[row][..] else {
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
  -> add name: "Ada", salary: 9000 eur
  -> add name: "Grace", salary: 9500 eur
rule top_earner:
  staff -> sort salary desc -> first
"#,
    );
    let answer = engine
        .evaluate("payroll", "2026", "2026", lemma_engine::data! {})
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
  -> add salary: 9000 eur
  -> add salary: 9500 eur
rule high_bonus:
  staff -> where salary > 9200 eur -> sum bonus
"#,
    );
    let answer = engine
        .evaluate("payroll", "2026", "2026", lemma_engine::data! {})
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

#[test]
fn list_valued_rule_result_arm() {
    let engine = load_ok(
        r#"
spec fares_card
data money: measure
  -> unit eur: 1.00
data fares: money list
  -> add 89 eur, 120 eur
rule high:
  fares -> where >= 100 eur
"#,
    );
    let response = evaluate(&engine, "fares_card", Data::new());
    assert!(matches!(
        response["high"].value(),
        Some(Value::List { len: 1 })
    ));
    assert_eq!(value(&response, "high.1"), "120 eur");
}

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
  -> add drink: "espresso", price: 2.50 eur
data ordered: text
  -> default "espresso"
rule selected_drink:
  menu -> find ordered
"#,
    );
    let response = evaluate(&engine, "coffee_order", Data::new());
    assert_instance(
        &response,
        "selected_drink.drink",
        "menu_item",
        "menu.1",
        "espresso",
    );
}

#[test]
fn list_of_rows_result_references_every_row() {
    let engine = load_ok(
        r#"
spec line
data qty: number
spec order
uses line
data lines: line list
  -> add qty: 1
  -> add qty: 0
  -> add qty: 3
rule positive:
  lines -> where qty > 0
"#,
    );
    let response = evaluate(&engine, "order", Data::new());
    assert!(matches!(
        response["positive"].value(),
        Some(Value::List { len: 2 })
    ));
    assert_instance(&response, "positive.1.qty", "line", "lines.1", "1");
    assert_instance(&response, "positive.2.qty", "line", "lines.3", "3");
}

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
        data([
            ("own_cost", InputValue::Integer(1)),
            (
                "components",
                InputValue::Rows(vec![data([
                    ("own_cost", InputValue::Integer(2)),
                    (
                        "components",
                        InputValue::Rows(vec![data([("own_cost", InputValue::Integer(3))])]),
                    ),
                ])]),
            ),
        ]),
    );
    for first in ["first_child", "last_child"] {
        assert_instance(
            &response,
            &format!("{first}.own_cost"),
            "part",
            "components.1",
            "2",
        );
        for second in ["first_child", "last_child"] {
            assert_instance(
                &response,
                &format!("{first}.{second}.own_cost"),
                "part",
                "components.1.components.1",
                "3",
            );
        }
    }
}

#[test]
fn value_list_result_rebuilds_literal() {
    let engine = load_ok(
        r#"
spec fares_card
data money: measure
  -> unit eur: 1.00
  -> unit cent: 100
data fares: money list
  -> add 89 eur, 12000 cent
rule all_fares:
  fares
"#,
    );
    let response = evaluate(&engine, "fares_card", Data::new());
    assert!(matches!(
        response["all_fares"].value(),
        Some(Value::List { len: 2 })
    ));
    assert_eq!(value(&response, "all_fares.1"), "89 eur");
    assert_eq!(value(&response, "all_fares.2"), "12000 cent");
}

#[test]
fn show_exposes_list_type_and_value() {
    let engine = load_ok(
        r#"
spec fares_card
data money: measure
  -> unit eur: 1.00
data fares: money list
  -> add 89 eur, 120 eur
rule total:
  fares -> sum
"#,
    );
    let plan = engine.plan("fares_card").unwrap();
    let fares = &plan
        .show("2026")
        .unwrap()
        .declaration
        .data
        .iter()
        .find(|d| d.reference.name == "fares")
        .unwrap()
        .value;
    assert!(matches!(
        fares,
        lemma_engine::parsing::DataValue::Definition {
            base: Some(lemma_engine::parsing::ParentType::List { .. }),
            list: None,
            ..
        }
    ));
    assert_eq!(written_rows(&engine, "fares_card"), ["89 eur, 120 eur"]);
}

fn written_rows(engine: &Engine, spec: &str) -> Vec<String> {
    let plan = engine.plan(spec).unwrap();
    lemma_engine::formatting::format_spec_refs(&[&plan.show("2026").unwrap().declaration])
        .lines()
        .filter_map(|line| {
            ["-> add ", "-> with ", "-> default "]
                .iter()
                .find_map(|prefix| line.trim().strip_prefix(prefix).map(str::to_owned))
        })
        .collect()
}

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
  -> add drink: "espresso", price: 2.50 eur
  -> add drink: "latte"
rule cheapest:
  menu -> min price
"#,
    );
    assert_eq!(
        written_rows(&engine, "coffee_order"),
        [r#"drink: "espresso", price: 2.50 eur"#, r#"drink: "latte""#]
    );
    let response = evaluate(&engine, "coffee_order", Data::new());
    assert_eq!(value(&response, "menu.1.price"), "2.5 eur");
    assert!(matches!(
        response.get("menu.1.price").unwrap().value(),
        Some(Value::Amount(..))
    ));
}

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
  -> add quantity: 2, article.price: 5
rule all_totals: lines -> sum total
"#,
    );
    assert_eq!(
        written_rows(&engine, "order"),
        ["quantity: 2, article.price: 5"]
    );
}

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
  -> add threshold: 0, rate: 0.36, income: income
  -> add threshold: 38000, rate: 0.5, income: income
rule applicable: brackets -> where applies -> count
"#,
    );
    assert_eq!(
        written_rows(&engine, "tax"),
        [
            "threshold: 0,      rate: 0.36, income: income",
            "threshold: 38_000, rate: 0.5,  income: income"
        ]
    );
}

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
  -> add ada, grace
rule total: staff -> sum salary
"#,
    );
    assert_eq!(
        written_rows(&engine, "payroll"),
        [
            r#"name: "Ada""#,
            "salary: 9_000 eur",
            r#"name: "Grace""#,
            "salary: 9_500 eur",
            "ada, grace"
        ]
    );
    let response = evaluate(&engine, "payroll", Data::new());
    for (row, name, salary) in [(1, "Ada", "9000 eur"), (2, "Grace", "9500 eur")] {
        assert_eq!(value(&response, &format!("staff.{row}.name")), name);
        assert_eq!(value(&response, &format!("staff.{row}.salary")), salary);
    }
}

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
    let plan = engine.plan("catalog").unwrap();
    assert!(plan
        .show("2026")
        .unwrap()
        .declaration
        .data
        .iter()
        .all(|d| d.reference.to_string() != "root.children"));
    assert!(evaluate(&engine, "catalog", Data::new())["child_count"]
        .open()
        .is_empty());
}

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
    for (spec, name) in [("payroll", "staff"), ("part", "components")] {
        let plan = engine.plan(spec).unwrap();
        let data = plan
            .show("2026")
            .unwrap()
            .declaration
            .data
            .iter()
            .find(|d| d.reference.name == name)
            .unwrap();
        assert!(matches!(
            data.value,
            lemma_engine::parsing::DataValue::Definition {
                list: None,
                value: None,
                ..
            }
        ));
        assert!(written_rows(&engine, spec).is_empty());
    }
}

#[test]
fn show_has_no_fill() {
    let engine = load_ok(
        r#"
spec sample
data n: number
  -> default 42
rule r: n
"#,
    );
    assert_eq!(written_rows(&engine, "sample"), ["42"]);
}

#[test]
fn left_shaped_row_rule_explanation() {
    let engine = crate::document::load_ok(
        r#"
spec units
uses lu: lemma units
data money: measure
  -> unit eur: 1
  -> unit usd: 0.84
data price_per_weight: measure
  -> unit eur_per_kg: eur/kilogram

spec processing
uses units
uses lu: lemma units
data type: text
  -> options "finish_a", "finish_b"
data weight: lu.mass
data price: units.price_per_weight
data enabled: boolean
rule cost:
  0 eur
  unless enabled then price * weight

spec line_item
uses lu: lemma units
uses units
uses step: processing
data processing: step list
  -> add weight: weight, price: processing_price, type: "finish_a", enabled: finish_a
  -> add weight: weight, price: processing_price, type: "finish_b", enabled: finish_b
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
    let answer=engine.evaluate("calc", "2026","2026", lemma_engine::data!{"items":[{"price":InputValue::Amount(14.into(),"eur_per_kg".into()),"weight":InputValue::Amount(50.into(),"kilogram".into()),"finish_a":false,"finish_b":true,"processing_price":InputValue::Amount(4.into(),"eur_per_kg".into())}]}).unwrap();
    let graph = answer["total_price"].explain();
    let text = graph.to_string();
    let json = serde_json::to_value(graph).unwrap();
    // The processing step’s private import does not compete with the direct unit.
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
  -> add amount: 1
  -> add amount: 3
rule total:
  regels -> sum aandeel

spec consumer
uses bag
rule answer:
  bag.total
"#,
    );
    let answer = engine
        .evaluate("consumer", "2026", "2026", lemma_engine::data! {})
        .unwrap();
    let graph = answer["answer"].explain();
    let text = graph.to_string();
    assert!(text.lines().any(|l| l.ends_with("aandeel: 6")), "{text}");
    let root_owned = engine
        .evaluate("bag", "2026", "2026", lemma_engine::data! {})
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
  -> add enabled: false, price: 1 eur
  -> add enabled: false, price: 2 eur
rule total: items -> where enabled -> sum cost
"#,
    );
    let answer = engine
        .evaluate("bag", "2026", "2026", lemma_engine::data! {})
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
  -> add active: true, salary: 1000 eur
  -> add active: true, salary: 2000 eur
  -> add active: false, salary: 3000 eur
rule total:
  staff -> where active -> where salary > 1500 eur -> sum pay
"#,
    );
    let answer = engine
        .evaluate("payroll", "2026", "2026", lemma_engine::data! {})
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
  -> add 89 eur, 120 eur
rule high: fares -> where > 100 eur -> count
"#,
    );
    let answer = engine
        .evaluate("fares_card", "2026", "2026", lemma_engine::data! {})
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
  -> add salary: 1000 eur
rule total:
  staff -> add salary: 2000 eur -> sum salary
"#,
    );
    let answer = engine
        .evaluate("payroll", "2026", "2026", lemma_engine::data! {})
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
  -> add salary: 1000 eur
  -> add salary: 2000 eur
rule total: staff -> sum salary
"#,
    );
    let answer = engine
        .evaluate("payroll", "2026", "2026", lemma_engine::data! {})
        .unwrap();
    let graph = answer["total"].explain();
    let text = graph.to_string();
    assert_eq!(
        text.lines().skip(2).collect::<Vec<_>>(),
        ["   ├─ 1. salary: 1000 eur", "   └─ 2. salary: 2000 eur"]
    );
}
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
  -> add drink: "espresso", price: 2.50 eur
rule extended:
  menu -> add drink: "mocha", price: 4 eur
"#,
    );
    let response = evaluate(&engine, "coffee_order", Data::new());
    assert!(matches!(
        response["extended"].value(),
        Some(Value::List { len: 2 })
    ));
    assert_eq!(value(&response, "extended.2.drink"), "mocha");
    assert!(response.get("menu.2").is_none());
}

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
  -> add amount: 1
rule more:
  lines -> add amount: 2
rule final:
  more -> last
rule picked_target:
  final.pick
"#,
    );
    let response = evaluate(&engine, "order", Data::new());
    assert_instance(&response, "picked_target.target", "item", "more.1.i1", "20");
}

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
        data([(
            "lines",
            InputValue::Rows(vec![data([("qty", InputValue::Integer(5))])]),
        )]),
    );
    assert_instance(&response, "initial.qty", "line", "lines.1", "5");
}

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
  -> add drink: "espresso", price: 2.50 eur
rule extended:
  menu -> add drink: "mocha", price: 4 eur
"#,
    );
    let response = evaluate(&engine, "coffee_order", Data::new());
    let price = response.get("extended.2.price").unwrap();
    assert!(matches!(price.value(), Some(Value::Amount(..))));
    assert_eq!(price.format(), Some("4 eur"));
}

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
        data([(
            "lines",
            InputValue::Rows(vec![data([
                ("qty", InputValue::Integer(5)),
                ("price", InputValue::Amount(4.into(), "eur".into())),
            ])]),
        )]),
    );
    let price = response.get("initial.price").unwrap();
    assert!(matches!(price.value(), Some(Value::Amount(..))));
    assert_eq!(price.format(), Some("4 eur"));
}
