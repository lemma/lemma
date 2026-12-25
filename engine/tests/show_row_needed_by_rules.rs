#![cfg(feature = "compiler")]

#[path = "support/document.rs"]
pub mod document;

#[test]
fn row_field_sum_marks_only_used_field() {
    let engine = document::load_ok(
        r#"
spec xx
data z: number
data type: text

spec consumer
uses xx
data zz: xx list
rule x: zz -> sum z
"#,
    );
    let plan = engine.plan("consumer").unwrap();
    assert_eq!(plan.needed_by("2026", "zz.z"), Some(vec!["x"]));
    assert_eq!(plan.needed_by("2026", "zz.type"), Some(vec![]));
}

#[test]
fn row_field_where_marks_predicate_and_reduce_fields() {
    let engine = document::load_ok(
        r#"
spec xx
data z: number
data type: text

spec consumer
uses xx
data zz: xx list
rule y: zz -> where type is "a" -> sum z
"#,
    );
    let plan = engine.plan("consumer").unwrap();
    assert_eq!(plan.needed_by("2026", "zz.z"), Some(vec!["y"]));
    assert_eq!(plan.needed_by("2026", "zz.type"), Some(vec!["y"]));
}

#[test]
fn row_field_multi_rule_unions_alphabetically() {
    let engine = document::load_ok(
        r#"
spec xx
data z: number
data type: text

spec consumer
uses xx
data zz: xx list
rule a_sum: zz -> sum z
rule b_where: zz -> where type is "a" -> sum z
"#,
    );
    let plan = engine.plan("consumer").unwrap();
    assert_eq!(
        plan.needed_by("2026", "zz.z"),
        Some(vec!["a_sum", "b_where"])
    );
    assert_eq!(plan.needed_by("2026", "zz.type"), Some(vec!["b_where"]));
}

#[test]
fn row_field_find_marks_key_and_spec_member_marks_price() {
    let engine = document::load_ok(
        r#"
spec menu_item
data drink: text
data price: number
data size: number

spec coffee
uses menu_item
data menu: menu_item list
  -> key drink
data ordered: text
rule selected: menu -> find ordered
rule selected_price: (menu -> find ordered).price
"#,
    );
    let plan = engine.plan("coffee").unwrap();
    assert_eq!(
        plan.needed_by("2026", "menu.drink"),
        Some(vec!["selected", "selected_price"])
    );
    assert_eq!(
        plan.needed_by("2026", "menu.price"),
        Some(vec!["selected_price"])
    );
    assert_eq!(plan.needed_by("2026", "menu.size"), Some(vec![]));
}

#[test]
fn row_field_sum_row_rule_expands_to_parent_consumers() {
    let engine = document::load_ok(
        r#"
spec article
data price: number

spec line
uses article: article
data qty: number
rule cost: qty * article.price

spec order
uses line
data lines: line list
rule total: lines -> sum cost
"#,
    );
    let plan = engine.plan("order").unwrap();
    assert_eq!(plan.needed_by("2026", "lines.qty"), Some(vec!["total"]));
    assert_eq!(
        plan.needed_by("2026", "lines.article.price"),
        Some(vec!["total"])
    );
}

#[test]
fn shared_row_defs_are_identical_across_parent_shows() {
    let engine = document::load_ok(
        r#"
spec article
data price: number

spec line
uses article: article
data qty: number
rule cost: qty * article.price

spec order
uses line
data lines: line list
rule total: lines -> sum cost

spec cart
uses line
data lines: line list
rule subtotal: lines -> sum qty
"#,
    );
    let plan = engine.plan("order").unwrap();
    assert_eq!(plan.needed_by("2026", "lines.qty"), Some(vec!["total"]));
    assert_eq!(
        plan.needed_by("2026", "lines.article.price"),
        Some(vec!["total"])
    );
    let other = engine.plan("cart").unwrap();
    assert_eq!(other.needed_by("2026", "lines.qty"), Some(vec!["subtotal"]));
    assert_eq!(other.needed_by("2026", "lines.article.price"), Some(vec![]));
}

#[test]
fn show_names_the_rules_that_need_each_input_and_row_field() {
    let engine = document::load_ok(include_str!("fixtures/explain/lists_explain.lemma"));
    let plan = engine.plan("coffee_order").unwrap();
    let show = plan.input_schema("2026").unwrap();
    let rules = |path: &str| serde_json::json!(plan.needed_by("2026", path).unwrap());
    for (name, property) in show["properties"].as_object().unwrap() {
        assert_eq!(property["x-lemma-needed-by-rules"], rules(name), "{name}");
    }
    let row = "LemmaRow_menu_item";
    let fields = &show["x-lemma-row-field-needed-by-rules"][row];
    for name in ["drink", "price", "size"] {
        assert_eq!(fields[name], rules(&format!("menu.{name}")), "{name}");
        assert_eq!(
            show["$defs"][row]["properties"][name]["x-lemma-needed-by-rules"],
            serde_json::json!([])
        );
    }
}

#[test]
fn show_names_the_rules_that_need_a_field_of_a_recursive_row() {
    let engine = document::load_ok(
        r#"
spec part
data own_cost: number
data label: text
data components: part list
rule unit_cost: own_cost + (components -> sum components.unit_cost)
"#,
    );
    let show = engine.plan("part").unwrap().input_schema("2026").unwrap();
    assert_eq!(
        show["x-lemma-row-field-needed-by-rules"],
        serde_json::json!({"LemmaRow_part": {
            "own_cost": ["unit_cost"],
            "components": ["unit_cost"],
        }})
    );
}
