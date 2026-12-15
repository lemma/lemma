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
    let plan = engine.plan("consumer", "2026").unwrap();
    assert_eq!(plan.needed_by("zz.z"), Some(vec!["x"]));
    assert_eq!(plan.needed_by("zz.type"), Some(vec![]));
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
    let plan = engine.plan("consumer", "2026").unwrap();
    assert_eq!(plan.needed_by("zz.z"), Some(vec!["y"]));
    assert_eq!(plan.needed_by("zz.type"), Some(vec!["y"]));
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
    let plan = engine.plan("consumer", "2026").unwrap();
    assert_eq!(plan.needed_by("zz.z"), Some(vec!["a_sum", "b_where"]));
    assert_eq!(plan.needed_by("zz.type"), Some(vec!["b_where"]));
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
    let plan = engine.plan("coffee", "2026").unwrap();
    assert_eq!(
        plan.needed_by("menu.drink"),
        Some(vec!["selected", "selected_price"])
    );
    assert_eq!(plan.needed_by("menu.price"), Some(vec!["selected_price"]));
    assert_eq!(plan.needed_by("menu.size"), Some(vec![]));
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
    let plan = engine.plan("order", "2026").unwrap();
    assert_eq!(plan.needed_by("lines.qty"), Some(vec!["total"]));
    assert_eq!(plan.needed_by("lines.article.price"), Some(vec!["total"]));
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
    let plan = engine.plan("order", "2026").unwrap();
    assert_eq!(plan.needed_by("lines.qty"), Some(vec!["total"]));
    assert_eq!(plan.needed_by("lines.article.price"), Some(vec!["total"]));
    let other = engine.plan("cart", "2026").unwrap();
    assert_eq!(other.needed_by("lines.qty"), Some(vec!["subtotal"]));
    assert_eq!(other.needed_by("lines.article.price"), Some(vec![]));
}
