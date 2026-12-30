//! Cross-instance reads must share one planned demand between planning and evaluation.
//! Instance-list row sources are dependency edges. Overlay wires resolve lazily.

use crate::document;

use crate::lists::*;

fn knoop_spec() -> &'static str {
    r#"
spec knoop
data gewenst: number
data verlies: ratio
data kinderen: knoop list

rule benodigd:
  gewenst / (100% - verlies)
"#
}

#[test]
fn cross_uses_rule_overlay_and_sealed_list_evaluates() {
    let engine = crate::document::load_ok(format!(
        "{}
spec test
uses kind: knoop
  -> with gewenst: ouder.benodigd
  -> with verlies: 0%
uses ouder: knoop
  -> with gewenst: 100
  -> with verlies: 2%
  -> with kinderen: kind
rule r:
  kind.benodigd
",
        knoop_spec()
    ));
    let response = engine
        .evaluate("test", "2026-10-05", "2026-10-05", lemma_engine::data! {})
        .expect("evaluate");
    let Some(Value::Number(exact)) = response["r"].value() else {
        panic!("expected a number")
    };
    assert!(!exact.is_negative());
    assert_eq!(exact.numerator().limbs, [5000]);
    assert_eq!(exact.denominator().limbs, [49]);
}

// A row field whose source is the consumer's data (not a rule).
#[test]
fn sealed_list_row_field_with_data_source_evaluates() {
    let engine = document::load_ok(format!(
        "{}
spec test
uses kind: knoop
  -> with gewenst: ouder.gewenst
  -> with verlies: 0%
uses ouder: knoop
  -> with gewenst: 100
  -> with verlies: 2%
  -> with kinderen: kind
rule r:
  ouder.kinderen -> sum benodigd
",
        knoop_spec()
    ));
    let response = engine
        .evaluate("test", "2026-10-05", "2026-10-05", lemma_engine::data! {})
        .expect("evaluate");
    assert_eq!(response["r"], 100);
}
// `benodigd` branches on the row's own `kinderen -> count`.
fn knoop_count_spec() -> &'static str {
    r#"
spec knoop
data gewenst: number
data verlies: ratio
data kinderen: knoop list

rule benodigd:
  gewenst
  unless kinderen -> count > 0
  then gewenst / (100% - verlies)
"#
}
#[test]
fn sealed_list_row_rule_count_is_not_a_cycle() {
    let engine = crate::document::load_ok(format!(
        "{}
spec test
uses kind: knoop
  -> with gewenst: ouder.benodigd
  -> with verlies: 0%
uses ouder: knoop
  -> with gewenst: 100
  -> with verlies: 2%
  -> with kinderen: kind
rule r:
  ouder.kinderen -> sum benodigd
",
        knoop_count_spec()
    ));
    let response = engine
        .evaluate("test", "2026-10-05", "2026-10-05", lemma_engine::data! {})
        .expect("evaluate");
    let Some(Value::Number(exact)) = response["r"].value() else {
        panic!("expected a number")
    };
    assert!(!exact.is_negative());
    assert_eq!(exact.numerator().limbs, [5000]);
    assert_eq!(exact.denominator().limbs, [49]);
}

#[test]
fn consumer_list_read_count_is_not_a_cycle() {
    let engine = document::load_ok(format!(
        "{}
spec test
uses kind: knoop
  -> with gewenst: r
  -> with verlies: 0%
uses ouder: knoop
  -> with gewenst: 100
  -> with verlies: 2%
  -> with kinderen: kind
rule r:
  ouder.kinderen -> count
",
        knoop_spec()
    ));
    let response = engine
        .evaluate("test", "2026-10-05", "2026-10-05", lemma_engine::data! {})
        .expect("evaluate");
    assert_eq!(response["r"], 1);
}

#[test]
fn second_demand_binds_extra_wire_on_cached_import_context() {
    let engine = crate::document::load_ok(format!(
        "{}
spec test
uses kind: knoop
  -> with gewenst: ouder.benodigd
  -> with verlies: 0%
uses ouder: knoop
  -> with gewenst: 100
  -> with verlies: 2%
  -> with kinderen: kind
rule r:
  kind.benodigd
rule n:
  ouder.kinderen -> count
",
        knoop_spec()
    ));
    let response = engine
        .evaluate("test", "2026-10-05", "2026-10-05", lemma_engine::data! {})
        .expect("evaluate");
    let Some(Value::Number(exact)) = response["r"].value() else {
        panic!("expected a number")
    };
    assert!(!exact.is_negative());
    assert_eq!(exact.numerator().limbs, [5000]);
    assert_eq!(exact.denominator().limbs, [49]);
    assert_eq!(response["n"], 1);
}

fn recipe_spec() -> &'static str {
    r#"
spec recipe
data share: number
  -> suggest 1
data unit_price: number
  -> suggest 0
data desired_out: number
data is_leaf: boolean
  -> suggest false
data children: recipe list

rule sum_share:
  children -> sum children.share

rule required_in:
  desired_out

rule total_in:
  required_in
  unless children -> count is 0
  then required_in

rule material_cost:
  required_in * unit_price
  unless is_leaf is false
  then total_in
    * (children -> sum(children.share * children.price_per_unit))
    / sum_share
  unless is_leaf is false and children -> count is 0
  then 0

rule price_per_unit:
  material_cost / desired_out
"#
}

#[test]
fn recipe_shape_evaluates() {
    let engine = document::load_ok(format!(
        "{}
spec test
uses component_1: recipe
  -> with share: 1
  -> with unit_price: 8
  -> with desired_out: out_component_1
  -> with is_leaf: true
uses component_2: recipe
  -> with share: 1
  -> with unit_price: 4
  -> with desired_out: out_component_2
  -> with is_leaf: true
uses mix: recipe
  -> with is_leaf: false
  -> with desired_out: 100
  -> with children: component_1, component_2

rule out_component_1:
  mix.total_in * component_1.share / mix.sum_share

rule out_component_2:
  mix.total_in * component_2.share / mix.sum_share

rule ingredient_cost:
  mix.material_cost -> round 0.01
",
        recipe_spec()
    ));
    let response = engine
        .evaluate("test", "2026-10-05", "2026-10-05", lemma_engine::data! {})
        .expect("evaluate");
    assert_eq!(response["ingredient_cost"], 600);
}

#[test]
fn field_read_cycle_is_planning_error() {
    let err = document::planning_cycle(&format!(
        "{}
spec test
uses c1: recipe
  -> with share: 1
  -> with unit_price: 8
  -> with desired_out: r
  -> with is_leaf: true
rule r:
  c1.price_per_unit
",
        recipe_spec()
    ));
    assert!(!err.sites.is_empty());
}

#[test]
fn unread_field_not_evaluated() {
    let engine = document::load_ok(format!(
        "{}
spec test
uses c1: recipe
  -> with share: 1
  -> with unit_price: 8
  -> with desired_out: unread_source
  -> with is_leaf: true
uses unused_item: recipe
  -> with share: 1
  -> with unit_price: 8
  -> with desired_out: 10
  -> with is_leaf: true
uses unused: recipe
  -> with is_leaf: false
  -> with desired_out: 10
  -> with children: unused_item
uses mix: recipe
  -> with is_leaf: false
  -> with desired_out: 0
  -> with children: c1

rule unread_source:
  unused.sum_share

rule sum_share:
  mix.sum_share

rule total:
  mix.total_in
",
        recipe_spec()
    ));

    let response = engine
        .evaluate("test", "2026-10-05", "2026-10-05", lemma_engine::data! {})
        .expect("evaluate");
    assert_eq!(response["sum_share"], 1);
    assert_eq!(response["total"], 0);
}

#[test]
fn unreached_deferred_source_is_not_evaluated() {
    let engine = document::load_ok(
        r#"
spec inner
data v: number
uses item
data items: item list
rule s:
  items -> sum items.target

spec item
data target: number

spec test
uses a1: item
  -> with target: shared_result
uses a: inner
  -> with v: 5
  -> with items: a1
uses b1: item
  -> with target: b_source
uses b: inner
  -> with items: b1

rule shared_result:
  a.v

rule b_source:
  b.v

rule r:
  a.s
"#,
    );

    let response = engine
        .evaluate("test", "2026-10-05", "2026-10-05", lemma_engine::data! {})
        .expect("evaluate");
    assert_eq!(response["r"], 5);
}

#[test]
fn unbound_list_wire_is_missing_data_not_panic() {
    let engine = document::load_ok(format!(
        "{}
spec test
uses c1: recipe
  -> with share: 1
  -> with unit_price: 8
  -> with desired_out: c1_out
  -> with is_leaf: true
uses mix: recipe
  -> with is_leaf: false
  -> with desired_out: 100
  -> with children: c1
uses mid: recipe
  -> with is_leaf: false
  -> with desired_out: 100

rule c1_out:
  mix.sum_share * 100

rule cost:
  mid.material_cost

rule out:
  mid.required_in
",
        recipe_spec()
    ));

    let response = engine
        .evaluate("test", "2026-10-05", "2026-10-05", lemma_engine::data! {})
        .expect("evaluate");
    assert_eq!(response["cost"], 0);
    assert_eq!(response["out"], 100);
}

#[test]
fn deferred_row_intermediate_values() {
    let engine = document::load_ok(format!(
        "{}
spec test
uses component_1: recipe
  -> with share: 1
  -> with unit_price: 8
  -> with desired_out: out_component_1
  -> with is_leaf: true
uses component_2: recipe
  -> with share: 1
  -> with unit_price: 4
  -> with desired_out: out_component_2
  -> with is_leaf: true
uses mix: recipe
  -> with is_leaf: false
  -> with desired_out: 100
  -> with children: component_1, component_2

rule out_component_1:
  mix.total_in * component_1.share / mix.sum_share

rule out_component_2:
  mix.total_in * component_2.share / mix.sum_share

rule cost_1:
  component_1.material_cost

rule cost_2:
  component_2.material_cost

rule ingredient_cost:
  mix.material_cost -> round 0.01
",
        recipe_spec()
    ));
    let response = engine
        .evaluate("test", "2026-10-05", "2026-10-05", lemma_engine::data! {})
        .expect("evaluate");
    assert_eq!(response["out_component_1"], 50);
    assert_eq!(response["out_component_2"], 50);
    assert_eq!(response["cost_1"], 400);
    assert_eq!(response["cost_2"], 200);
    assert_eq!(response["ingredient_cost"], 600);
}

#[test]
fn deferred_yield_is_not_double_applied() {
    let engine = crate::document::load_ok(
        r#"
spec mid
data loss: ratio
data desired_out: number
data unit_price: number
data is_leaf: boolean
data children: mid list

rule yield_rate:
  100% - loss

rule required_in:
  desired_out / yield_rate

rule material_cost:
  required_in * unit_price
  unless is_leaf is false
  then required_in * (children -> sum children.price_per_unit)

rule price_per_unit:
  material_cost / desired_out

spec test
uses leaf_a: mid
  -> with is_leaf: true
  -> with loss: 2%
  -> with unit_price: 8
  -> with desired_out: mix.required_in
uses mix: mid
  -> with is_leaf: false
  -> with loss: 0%
  -> with unit_price: 0
  -> with desired_out: 250
  -> with children: leaf_a

rule required:
  leaf_a.required_in

rule cost:
  leaf_a.material_cost -> round 0.01
"#,
    );
    let response = engine
        .evaluate("test", "2026-10-05", "2026-10-05", lemma_engine::data! {})
        .expect("evaluate");
    let Some(Value::Number(exact)) = response["required"].value() else {
        panic!("expected a number")
    };
    assert!(!exact.is_negative());
    assert_eq!(exact.numerator().limbs, [12500]);
    assert_eq!(exact.denominator().limbs, [49]);
    assert!(
        response["cost"].value().expect("number")
            == rust_decimal::Decimal::from_str_exact("2040.82").unwrap()
    );
}

#[test]
fn rule_returned_rows_field_read() {
    let engine = document::load_ok(
        r#"
spec item
data naam: text
data prijs: number
spec order
uses item
data regels: item list
  -> add naam: "a", prijs: 3
  -> add naam: "b", prijs: 5
rule eerste:
  regels -> first
rule prijs_eerste:
  eerste.prijs
rule som:
  regels -> sum regels.prijs
"#,
    );
    let response = engine
        .evaluate("order", "2026-10-05", "2026-10-05", lemma_engine::data! {})
        .expect("evaluate");
    assert_eq!(response["prijs_eerste"], 3);
    assert_eq!(response["som"], 8);
}

fn deferred_import_rule_source_flat(consumer: &str) -> String {
    format!(
        r#"
spec node
data amount: number
data children: node list
rule mid:
  amount
rule out:
  mid

spec test
uses src: node
  -> with amount: 10
uses leaf: node
  -> with amount: src.out
uses root: node
  -> with amount: 0
  -> with children: leaf
rule r:
  {consumer}
"#
    )
}

fn deferred_import_rule_source_nested(consumer: &str) -> String {
    format!(
        r#"
spec node
data amount: number
data children: node list
rule mid:
  amount
rule out:
  mid

spec test
uses src: node
  -> with amount: 10
uses leaf: node
  -> with amount: src.out
uses mid_node: node
  -> with amount: 0
  -> with children: leaf
uses root: node
  -> with amount: 0
  -> with children: mid_node
rule r:
  {consumer}
"#
    )
}

// Nested list: leaf.amount is bound to import-qualified src.out, read through
// out -> mid -> amount.
#[test]
fn deferred_import_rule_source_via_transitive_row_rule() {
    let engine = document::load_ok(deferred_import_rule_source_nested(
        "root.children -> sum (children -> sum children.out)",
    ));
    let response = engine
        .evaluate("test", "2026-10-05", "2026-10-05", lemma_engine::data! {})
        .expect("evaluate");
    assert_eq!(response["r"], 10);
}

// Flat list, direct field read.
#[test]
fn deferred_import_rule_source_direct_field_sum() {
    let engine = document::load_ok(deferred_import_rule_source_flat(
        "root.children -> sum amount",
    ));
    let response = engine
        .evaluate("test", "2026-10-05", "2026-10-05", lemma_engine::data! {})
        .expect("evaluate");
    assert_eq!(response["r"], 10);
}

#[test]
fn deferred_import_rule_source_nested_direct_field() {
    let engine = document::load_ok(deferred_import_rule_source_nested(
        "root.children -> sum (children -> sum children.amount)",
    ));
    let response = engine
        .evaluate("test", "2026-10-05", "2026-10-05", lemma_engine::data! {})
        .expect("evaluate");
    assert_eq!(response["r"], 10);
}

// Rows of both nested lists have `amount`: the inner read names its list.
#[test]
fn nested_row_field_on_both_scopes_is_planning_error() {
    let err = document::load_planning_err(&deferred_import_rule_source_nested(
        "root.children -> sum (children -> sum amount)",
    ));
    assert_eq!(
        &err,
        "source-1.lemma:358..364: qualify ambiguous row field amount"
    );
}
/// Field or rule of the first returned row.
fn row_field(response: &Answer, rule: &str, field: &str) -> Option<String> {
    response
        .get(&format!("{rule}.1.{field}"))?
        .format()
        .map(str::to_owned)
}

// A rule returning sealed rows: each returned row publishes every field and rule
// through its `spec` arm.
#[test]
fn returned_sealed_rows_fill_row_table() {
    let engine = load_ok(deferred_import_rule_source_flat("root.children"));
    let response = evaluate(&engine, "test", Data::new());
    assert_eq!(row_field(&response, "r", "amount").as_deref(), Some("10"));
    assert_eq!(row_field(&response, "r", "out").as_deref(), Some("10"));
}

#[test]
fn deferred_import_rule_source_via_transitive_row_rule_explain() {
    let engine = document::load_ok(deferred_import_rule_source_nested(
        "root.children -> sum (children -> sum children.out)",
    ));
    let response = engine
        .evaluate("test", "2026-10-05", "2026-10-05", lemma_engine::data! {})
        .expect("evaluate");
    assert_eq!(
        response["r"].explain().root().expect("root").format(),
        Some("10")
    );
}

// Rows of a list sealed inside `inner` (owner `inner`) are returned to `test`.
#[test]
fn sealed_rows_escaping_their_owner_scope() {
    let engine = document::load_ok(
        r#"
spec item
data target: number
rule doubled:
  target * 2

spec box
uses item
data items: item list

spec inner
uses i1: item
  -> with target: base
uses holder: box
  -> with items: i1
rule base:
  5
rule picked:
  holder.items

spec test
uses inner
rule r:
  inner.picked -> sum doubled
"#,
    );
    let response = engine
        .evaluate("test", "2026-10-05", "2026-10-05", lemma_engine::data! {})
        .expect("evaluate");
    assert_eq!(response["r"], 10);
}

// A nested template that fails planning is an Error on the consumer, not a panic.
#[test]
fn invalid_nested_template_with_list_binding_is_planning_error() {
    let err = document::load_planning_err(
        r#"
spec node
data amount: number
data children: node list
rule total:
  children -> sum (children -> sum amount)

spec test
uses leaf: node
  -> with amount: 10
uses root: node
  -> with amount: 0
  -> with children: leaf
rule r:
  root.total
"#,
    );
    assert_eq!(
        &err,
        "source-1.lemma:87..95: qualify ambiguous row field children"
    );
}

// Import demand into a template rule that reads a nested sealed list.
#[test]
fn import_demand_template_rule_over_nested_sealed_list() {
    let engine = document::load_ok(
        r#"
spec node
data amount: number
data children: node list
rule mid:
  amount
rule out:
  mid
rule total:
  children -> sum (children.children -> sum children.children.out)

spec test
uses src: node
  -> with amount: 10
uses leaf: node
  -> with amount: src.out
uses mid_node: node
  -> with amount: 0
  -> with children: leaf
uses root: node
  -> with amount: 0
  -> with children: mid_node
rule r:
  root.total
"#,
    );
    let response = engine
        .evaluate("test", "2026-10-05", "2026-10-05", lemma_engine::data! {})
        .expect("evaluate");
    assert_eq!(response["r"], 10);
}

// The row spec has its own `base`; the sealed source is the consumer's `base`.
#[test]
fn sealed_source_owner_is_not_a_same_named_row_rule() {
    let engine = document::load_ok(
        r#"
spec item
data target: number
data extra: number
rule base:
  99
rule doubled:
  target * 2 + extra

spec box
uses item
data items: item list

spec test
uses i1: item
  -> with target: base
  -> with extra: base
uses holder: box
  -> with items: i1
rule base:
  5
rule r:
  holder.items -> sum doubled
"#,
    );
    let response = engine
        .evaluate("test", "2026-10-05", "2026-10-05", lemma_engine::data! {})
        .expect("evaluate");
    assert_eq!(response["r"], 15);
}

#[test]
fn nested_sealed_source_cycle_is_planning_error() {
    let err = document::planning_cycle(
        r#"
spec node
data amount: number
data children: node list

spec test
uses leaf: node
  -> with amount: cyc
uses mid_node: node
  -> with amount: 0
  -> with children: leaf
uses root: node
  -> with amount: 0
  -> with children: mid_node
rule cyc:
  root.children -> sum (children -> sum children.amount)
"#,
    );
    assert!(!err.sites.is_empty());
}

// A row rule read through the row spec's own import (`items.sub.doubled`), whose
// import data is a sealed rule-backed row field.

fn sealed_field_under_row_import(consumer: &str) -> String {
    format!(
        r#"
spec inner
data x: number
rule doubled:
  x * 2

spec item
uses sub: inner
rule total:
  sub.doubled

spec box
uses item
data items: item list

spec src
rule seven:
  7

spec test
uses src
uses it: item
  -> with sub.x: src.seven
uses holder: box
  -> with items: it
rule r:
  {consumer}
"#
    )
}

#[test]
fn row_import_rule_on_sealed_field() {
    let engine = document::load_ok(sealed_field_under_row_import(
        "holder.items -> sum holder.items.sub.doubled",
    ));
    let response = engine
        .evaluate("test", "2026-10-05", "2026-10-05", lemma_engine::data! {})
        .expect("evaluate");
    assert_eq!(response["r"], 14);
}

#[test]
fn row_import_rule_on_sealed_field_explain() {
    let engine = document::load_ok(sealed_field_under_row_import(
        "holder.items -> sum holder.items.sub.doubled",
    ));
    let response = engine
        .evaluate("test", "2026-10-05", "2026-10-05", lemma_engine::data! {})
        .expect("evaluate");
    assert_eq!(
        response["r"].explain().root().expect("root").format(),
        Some("14")
    );
}

#[test]
fn row_import_rule_on_literal_field_explain() {
    let engine = document::load_ok(
        sealed_field_under_row_import("holder.items -> sum holder.items.sub.doubled")
            .replace("-> with sub.x: src.seven", "-> with sub.x: 7"),
    );
    let response = engine
        .evaluate("test", "2026-10-05", "2026-10-05", lemma_engine::data! {})
        .expect("evaluate");
    assert_eq!(
        response["r"].explain().root().expect("root").format(),
        Some("14")
    );
}

#[test]
fn row_rule_through_row_import_on_sealed_field_explain() {
    let engine = document::load_ok(sealed_field_under_row_import(
        "holder.items -> sum holder.items.total",
    ));
    let response = engine
        .evaluate("test", "2026-10-05", "2026-10-05", lemma_engine::data! {})
        .expect("evaluate");
    assert_eq!(
        response["r"].explain().root().expect("root").format(),
        Some("14")
    );
}

fn row_field_sourcing_an_instance(source: &str) -> String {
    format!(
        r#"
spec leaf
data y: number

spec inner
data x: number
uses deep: leaf

spec item
uses sub: inner
data amount: number

spec box
uses item
data items: item list

spec test
uses other: inner
  -> with x: 3
uses it: item
  -> with amount: 1
  -> with {source}
uses holder: box
  -> with items: it
rule r:
  holder.items -> sum holder.items.amount
"#
    )
}

#[test]
fn a_copied_row_keeps_its_bound_import() {
    let source = row_field_sourcing_an_instance("sub: other");
    let engine = load_ok(format!(
        "{source}\nrule nested: holder.items -> sum holder.items.sub.x\n"
    ));
    let answer = evaluate(&engine, "test", Data::new());
    assert_eq!(value(&answer, "r"), "1");
    assert_eq!(value(&answer, "nested"), "3");
}

#[test]
fn row_field_sourcing_a_nested_instance_is_planning_error() {
    let error = document::load_planning_err(&row_field_sourcing_an_instance("amount: other.deep"));
    assert_eq!(
        &error,
        "source-1.lemma:241..264: duplicate binding for amount (previously bound at source-1.lemma:221..235)"
    );
}

// A list of the owner's own spec cannot carry sealed rows, so a rule read on
// self-list rows never needs an owner-scope source.
#[test]
fn self_list_with_sealed_rows_is_planning_error() {
    let error = document::load_planning_err(
        r#"
spec node
data amount: number
data children: node list
  -> add amount: base
rule base:
  5
rule doubled:
  amount * 2
rule total:
  children -> sum doubled
"#,
    );
    assert_eq!(
        &error,
        "source-1.lemma:31..77: self-list children cannot have written rows"
    );
}

#[test]
fn self_list_row_rule_reads_run_data() {
    let engine = load_ok(
        r#"
spec node
data amount: number
data children: node list
rule base:
  5
rule doubled:
  amount * 2
rule total:
  children -> sum children.doubled
"#,
    );
    let response = evaluate(
        &engine,
        "node",
        data([
            ("amount", InputValue::Integer(1)),
            (
                "children",
                InputValue::Rows(vec![
                    data([("amount", InputValue::Integer(4))]),
                    data([("amount", InputValue::Integer(6))]),
                ]),
            ),
        ]),
    );
    assert_eq!(value(&response, "total"), "20");
}

// A self-list row's rule yields rows the child row builds and seals to its own rule.
fn self_list_rule_yielding_sealed_rows() -> &'static str {
    r#"
spec item
data target: number

spec box
uses item
data items: item list

spec node
data amount: number
data children: node list
uses i1: item
  -> with target: base
uses holder: box
  -> with items: i1
rule base:
  amount * 10
rule picked:
  holder.items
rule amounts:
  children -> sum (children.picked -> sum children.picked.target)
"#
}

fn self_list_children() -> lemma_engine::Data {
    lemma_engine::data! {"amount":0,"children":[{"amount":1},{"amount":2}]}
}
#[test]
fn self_list_row_rule_yields_rows_sealed_in_the_row() {
    let engine = document::load_ok(self_list_rule_yielding_sealed_rows());
    let response = engine
        .evaluate("node", "2026-10-05", "2026-10-05", self_list_children())
        .expect("evaluate");
    assert_eq!(response["amounts"], 30);
}

#[test]
fn self_list_row_rule_yields_rows_sealed_in_the_row_explain() {
    let engine = document::load_ok(self_list_rule_yielding_sealed_rows());
    let response = engine
        .evaluate("node", "2026-10-05", "2026-10-05", self_list_children())
        .expect("evaluate");
    assert_eq!(
        response["amounts"].explain().root().expect("root").format(),
        Some("30")
    );
}

// A rule takes the rows a self-list row's rule yields; it walks before that rule.
fn self_list_member_rows() -> &'static str {
    r#"
spec item
data target: number

spec box
uses item
data items: item list

spec node
data amount: number
data children: node list
uses i1: item
  -> with target: base
uses holder: box
  -> with items: i1
rule base:
  amount * 10
rule picked:
  holder.items
rule a_rows:
  (children -> first).picked
rule a_total:
  a_rows -> sum a_rows.target
"#
}
#[test]
fn self_list_member_rows_from_row_rule() {
    let engine = document::load_ok(self_list_member_rows());
    let response = engine
        .evaluate("node", "2026-10-05", "2026-10-05", self_list_children())
        .expect("evaluate");
    assert_eq!(response["a_total"], 10);
}

#[test]
fn self_list_member_rows_from_row_rule_explain() {
    let engine = document::load_ok(self_list_member_rows());
    let response = engine
        .evaluate("node", "2026-10-05", "2026-10-05", self_list_children())
        .expect("evaluate");
    assert_eq!(
        response["a_total"].explain().root().expect("root").format(),
        Some("10")
    );
}

// An appended row's field holds rows sealed to a rule of the owner.
fn appended_row_with_sealed_rows() -> &'static str {
    r#"
spec item
data target: number

spec box
uses item
data items: item list

spec owner
uses box
data crates: box list
uses i1: item
  -> with target: base
uses holder: box
  -> with items: i1
rule base:
  7
rule a_boxes:
  crates -> add items: holder.items
rule a_total:
  a_boxes -> sum (a_boxes.items -> sum a_boxes.items.target)
"#
}

fn no_crates() -> lemma_engine::Data {
    lemma_engine::data! {"crates":lemma_engine::InputValue::Rows(Vec::new())}
}
#[test]
fn appended_row_field_holds_sealed_rows() {
    let source = appended_row_with_sealed_rows();
    let original = document::load_ok(source);
    let answer = evaluate(&original, "owner", no_crates());
    assert_eq!(answer["a_total"], 7);
    assert_eq!(
        answer["a_total"].explain().root().unwrap().format(),
        Some("7")
    );
    let engine = document::load_ok(source.replace(
        "uses item\ndata items: item list",
        "uses article: item\ndata items: article list",
    ));
    let response = engine
        .evaluate("owner", "2026-10-05", "2026-10-05", no_crates())
        .expect("evaluate");
    assert_eq!(response["a_total"], 7);
}

#[test]
fn appended_row_field_holds_sealed_rows_explain() {
    let source = appended_row_with_sealed_rows();
    let original = document::load_ok(source);
    let answer = evaluate(&original, "owner", no_crates());
    assert_eq!(answer["a_total"], 7);
    assert_eq!(
        answer["a_total"].explain().root().unwrap().format(),
        Some("7")
    );
    let engine = document::load_ok(source.replace(
        "uses item\ndata items: item list",
        "uses article: item\ndata items: article list",
    ));
    let response = engine
        .evaluate("owner", "2026-10-05", "2026-10-05", no_crates())
        .expect("evaluate");
    assert_eq!(
        response["a_total"].explain().root().expect("root").format(),
        Some("7")
    );
}

// A rule of the row spec reading a field the appended row binds to rows of an owner
// instance evaluates the sealed rows through the row's bindings: their deferred
// references resolve in the frame that wrote them, as for scalar bindings
// (`appended_row_rule_over_written_numbers_runs_in_the_row`).
fn appended_row_rule_over_owner_instances(reader: &str) -> String {
    format!(
        r#"
spec item
data target: number

spec box
uses item
data items: item list
rule total:
  items -> sum target

spec owner
uses box
data crates: box list
uses i1: item
  -> with target: base
uses holder: box
  -> with items: i1
rule base:
  7
rule a_boxes:
  crates -> add items: holder.items
rule a_total:
  {reader}
"#
    )
}
#[test]
fn appended_row_rule_reading_owner_instances_evaluates() {
    let engine = document::load_ok(appended_row_rule_over_owner_instances(
        "a_boxes -> sum total",
    ));
    assert_eq!(evaluate(&engine, "owner", no_crates())["a_total"], 7);
}

#[test]
fn appended_row_member_rule_reading_owner_instances_evaluates() {
    let engine = document::load_ok(appended_row_rule_over_owner_instances(
        "(a_boxes -> first).total",
    ));
    assert_eq!(evaluate(&engine, "owner", no_crates())["a_total"], 7);
}
// A rule of a used spec appending a row whose field holds that spec's own sealed rows:
// the row's rule reads them, through the row, in the used instance's context.
fn used_spec_appends_row_over_its_instances() -> &'static str {
    r#"
spec item
data target: number

spec box
uses item
data items: item list
rule total:
  items -> sum target

spec shelf
uses box
data crates: box list
uses i1: item
  -> with target: base
uses holder: box
  -> with items: i1
rule base:
  7
rule extended:
  crates -> add items: holder.items
rule shelf_total:
  extended -> sum total

spec owner
uses shelf
uses s: shelf
rule a_total:
  s.shelf_total
"#
}
#[test]
fn used_spec_appended_row_reading_its_instances_evaluates() {
    let engine = document::load_ok(used_spec_appends_row_over_its_instances());
    let response = evaluate(
        &engine,
        "owner",
        lemma_engine::data! {"s.crates":lemma_engine::InputValue::Rows(Vec::new())},
    );
    assert_eq!(response["a_total"], 7);
}

#[test]
fn used_spec_appended_row_reading_its_instances_checks_the_shelf_directly() {
    let engine = document::load_ok(used_spec_appends_row_over_its_instances());
    let response = evaluate(
        &engine,
        "shelf",
        lemma_engine::data! {"crates":lemma_engine::InputValue::Rows(Vec::new())},
    );
    assert_eq!(response["shelf_total"], 7);
}

#[test]
fn used_spec_appended_row_reading_its_instances_explain() {
    let engine = document::load_ok(used_spec_appends_row_over_its_instances());
    let response = evaluate(
        &engine,
        "owner",
        lemma_engine::data! {"s.crates":lemma_engine::InputValue::Rows(Vec::new())},
    );
    assert_eq!(
        response["a_total"].explain().root().expect("root").format(),
        Some("7")
    );
}

#[test]
fn appended_row_rule_over_written_numbers_runs_in_the_row() {
    let engine = load_ok(
        r#"
spec item
data target: number
rule doubled:
  target * 2

spec owner
uses item
data picks: item list
rule base:
  7
rule a_picks:
  picks -> add target: base
rule a_doubled:
  a_picks -> sum doubled
rule first_doubled:
  (a_picks -> first).doubled
"#,
    );
    let response = evaluate(
        &engine,
        "owner",
        data([("picks", InputValue::Rows(Vec::new()))]),
    );
    assert_eq!(value(&response, "a_doubled"), "14");
    assert_eq!(value(&response, "first_doubled"), "14");
}

// `or` keeps the row on its left operand, so the sealed `target` is never read.

fn where_or_skips_sealed_field() -> &'static str {
    r#"
spec item
data size: number
data target: number

spec box
uses item
data items: item list

spec owner
uses i1: item
  -> with size: 5, target: base
uses holder: box
  -> with items: i1
rule base:
  7
rule picked:
  holder.items -> where(holder.items.size > 1 or holder.items.target > 3)
rule matched:
  picked -> count
"#
}

#[test]
fn where_or_skipping_sealed_field() {
    let engine = document::load_ok(where_or_skips_sealed_field());
    let response = engine
        .evaluate("owner", "2026-10-05", "2026-10-05", lemma_engine::data! {})
        .expect("evaluate");
    assert_eq!(response["matched"], 1);
}

#[test]
fn where_or_skipping_sealed_field_explain() {
    let engine = document::load_ok(where_or_skips_sealed_field());
    let response = engine
        .evaluate("owner", "2026-10-05", "2026-10-05", lemma_engine::data! {})
        .expect("evaluate");
    assert_eq!(
        response["matched"].explain().root().expect("root").format(),
        Some("1")
    );
    let text = response["picked"].explain().to_string();
    assert!(text.ends_with("holder.items.1.size: 5"), "{text}");
    assert!(response["picked"]
        .explain()
        .iter()
        .all(|step| step.path() != "holder.items.1.target"));
}

/// Two rows with 30 and 20 in a row with 100.
fn nested_shares(rule: &str) -> String {
    format!(
        "spec part
data share: number
data parts: part list

spec order
uses part
data share: number
data lines: part list
  -> add share: 30
  -> add share: 20

spec root
uses part
uses order
uses a: part
  -> with share: 30
uses b: part
  -> with share: 20
uses whole: part
  -> with share: 100
  -> with parts: a, b
data parts: part list
  -> add whole
data orders: order list
  -> add share: 100
rule r: {rule}
"
    )
}

#[test]
fn a_list_name_with_one_valid_reading_names_its_row() {
    for (rule, expected) in [
        // The row has a list of the same name, which has no `share` itself.
        ("parts -> sum parts.share", 100),
        ("parts -> sum (parts.parts -> sum parts.parts.share)", 50),
        (
            "parts -> sum (parts.share * (parts.parts -> sum parts.parts.share))",
            5000,
        ),
        ("orders -> sum (orders.lines -> sum lines.share)", 50),
        ("orders -> sum (orders.lines -> sum orders.share)", 200),
    ] {
        let response = document::evaluate(&nested_shares(rule), "root");
        assert_eq!(response["r"], expected, "{rule}");
    }
}

#[test]
fn a_list_name_with_two_valid_readings_is_planning_error() {
    for (rule, path) in [
        // The inner row by its short name, or the outer row by its full name.
        (
            "parts -> sum (parts.parts -> sum parts.share)",
            "parts.share",
        ),
        // Both commands read the same list.
        ("orders -> sum (orders -> sum orders.share)", "orders.share"),
    ] {
        let err = document::load_planning_err(&nested_shares(rule));
        document::assert_contains(&err, &format!("qualify ambiguous row field {path}"));
    }
}

#[test]
fn a_list_name_shared_with_an_instance_of_the_row() {
    let spec = |field: &str, read: &str| {
        format!(
            "spec detail
data share: number

spec part
data {field}: number
uses parts: detail
  -> with share: 7

spec root
uses part
data parts: part list
  -> add {field}: 100
rule r: parts -> sum {read}
"
        )
    };
    let err = document::load_planning_err(&spec("share", "parts.share"));
    document::assert_contains(&err, "qualify ambiguous row field parts.share");
    for (field, read, expected) in [
        ("share", "share", 100),
        ("share", "parts.parts.share", 7),
        ("other", "parts.share", 7),
        ("other", "parts.other", 100),
    ] {
        let response = document::evaluate(&spec(field, read), "root");
        assert_eq!(response["r"], expected, "{field}: {read}");
    }
}

#[test]
fn nested_sums_keep_the_share_at_each_binder_depth() {
    let source = "spec line
data share: number

spec order
uses line
data share: number
data lines: line list
  -> add share: 2
  -> add share: 3

spec batch
uses order
data share: number
data orders: order list
  -> add share: 10

spec ledger
uses batch
data batches: batch list
  -> add share: 100
rule total: batches -> sum (orders -> sum (lines -> sum (batches.share + orders.share + lines.share)))";
    let response = document::evaluate(source, "ledger");
    assert_eq!(response["total"], 225);
}
