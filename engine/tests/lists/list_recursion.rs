//! Self-lists: bicycle, offer bundle, shift chain, planning Errors, limits.

use crate::document;

use crate::lists::*;
#[test]
fn nested_source_rows_beyond_spec_dependency_depth_are_planning_error() {
    // The dependency chain runs from vault through bin to item.
    let code = r#"
spec item
data code: text

spec bin
uses item
data items: item list

spec vault
uses i1: item
  -> with code: "x"
uses b1: bin
  -> with items: i1
uses bin
data bins: bin list
  -> with b1
"#;
    let limits = lemma_engine::ResourceLimits {
        max_spec_dependency_depth: 1,
        ..Default::default()
    };
    let err = lemma_engine::compile_plan(
        "vault.lemma",
        code,
        lemma_engine::Selection {
            repository: None,
            name: "vault",
            instant: 0,
        },
        lemma_engine::Limits {
            steps: 5000,
            rows: 5,
        },
        &limits,
    )
    .err()
    .expect("depth limit");
    let lemma_engine::Error::Source { at, message } = err else {
        panic!("{err}")
    };
    assert_eq!(
        message,
        "spec dependency depth exceeds the configured limit"
    );
    assert_eq!(&code[at.start..at.end], "uses item");
}

#[test]
fn appended_row_beyond_spec_dependency_depth_is_planning_error() {
    // Same nesting, produced by a `-> with` append instead of a stored row.
    let code = r#"
spec item
data code: text

spec bin
uses item
data items: item list

spec vault
uses i1: item
  -> with code: "x"
uses b1: bin
  -> with items: i1
uses bin
data bins: bin list
rule extended:
  bins -> with b1
"#;
    let limits = lemma_engine::ResourceLimits {
        max_spec_dependency_depth: 1,
        ..Default::default()
    };
    let err = lemma_engine::compile_plan(
        "vault.lemma",
        code,
        lemma_engine::Selection {
            repository: None,
            name: "vault",
            instant: 0,
        },
        lemma_engine::Limits {
            steps: 5000,
            rows: 5,
        },
        &limits,
    )
    .err()
    .expect("depth limit");
    let lemma_engine::Error::Source { at, message } = err else {
        panic!("{err}")
    };
    assert_eq!(
        message,
        "spec dependency depth exceeds the configured limit"
    );
    assert_eq!(&code[at.start..at.end], "uses item");
}

fn part_spec() -> &'static str {
    r#"
spec part
data money: measure
  -> unit eur: 1.00
data components: part list
data quantity: number
data own_cost: money
rule unit_cost:
  own_cost + (components -> sum(components.quantity * components.unit_cost))
"#
}

#[test]
fn bicycle_unit_cost_is_361_eur() {
    let engine = load_ok(part_spec());
    let spoke = data([
        ("quantity", InputValue::Integer(32)),
        (
            "own_cost",
            InputValue::Amount(
                rust_decimal::Decimal::from_str_exact("0.25").unwrap(),
                "eur".into(),
            ),
        ),
    ]);
    let nipple = data([
        ("quantity", InputValue::Integer(1)),
        ("own_cost", InputValue::Amount(22.into(), "eur".into())),
    ]);
    let hub = data([
        ("quantity", InputValue::Integer(1)),
        ("own_cost", InputValue::Amount(18.into(), "eur".into())),
    ]);
    let rim = data([
        ("quantity", InputValue::Integer(1)),
        ("own_cost", InputValue::Amount(5.into(), "eur".into())),
    ]);
    let wheel = data([
        ("quantity", InputValue::Integer(2)),
        ("own_cost", InputValue::Amount(0.into(), "eur".into())),
        (
            "components",
            InputValue::Rows(vec![rim, hub, spoke, nipple]),
        ),
    ]);
    let chainring = data([
        ("quantity", InputValue::Integer(1)),
        ("own_cost", InputValue::Amount(25.into(), "eur".into())),
    ]);
    let cassette = data([
        ("quantity", InputValue::Integer(1)),
        ("own_cost", InputValue::Amount(60.into(), "eur".into())),
    ]);
    let crank = data([
        ("quantity", InputValue::Integer(1)),
        ("own_cost", InputValue::Amount(10.into(), "eur".into())),
    ]);
    let drivetrain = data([
        ("quantity", InputValue::Integer(1)),
        ("own_cost", InputValue::Amount(0.into(), "eur".into())),
        (
            "components",
            InputValue::Rows(vec![crank, chainring, cassette]),
        ),
    ]);
    let frame = data([
        ("quantity", InputValue::Integer(1)),
        ("own_cost", InputValue::Amount(40.into(), "eur".into())),
    ]);
    let fork = data([
        ("quantity", InputValue::Integer(1)),
        ("own_cost", InputValue::Amount(120.into(), "eur".into())),
    ]);
    let response = evaluate(
        &engine,
        "part",
        data([
            ("quantity", InputValue::Integer(1)),
            ("own_cost", InputValue::Amount(0.into(), "eur".into())),
            (
                "components",
                InputValue::Rows(vec![frame, wheel, fork, drivetrain]),
            ),
        ]),
    );
    assert_eq!(value(&response, "unit_cost"), "361 eur");
}

#[test]
fn rules_reading_a_recursive_rule_through_rows_take_its_whole_type() {
    let engine = load_ok(
        r#"
spec part
data money: measure
  -> unit eur: 1.00
data components: part list
data own_cost: money
rule a_children_cost:
  components -> sum components.unit_cost
rule b_doubled_children:
  a_children_cost * 2
rule unit_cost:
  own_cost + (components -> sum components.unit_cost)
"#,
    );
    let leaf = data([("own_cost", InputValue::Amount(3.into(), "eur".into()))]);
    let middle = data([
        ("own_cost", InputValue::Amount(4.into(), "eur".into())),
        ("components", InputValue::Rows(vec![leaf])),
    ]);
    let response = evaluate(
        &engine,
        "part",
        data([
            ("own_cost", InputValue::Amount(5.into(), "eur".into())),
            ("components", InputValue::Rows(vec![middle])),
        ]),
    );
    assert_eq!(value(&response, "a_children_cost"), "7 eur");
    assert_eq!(value(&response, "b_doubled_children"), "14 eur");
    assert_eq!(value(&response, "unit_cost"), "12 eur");
}

#[test]
fn uses_aliases_seal_recursive_instance_list_without_evaluation_data() {
    let engine = load_ok(format!(
        "{}
spec recipe
uses mix: part
  -> with quantity: 1, own_cost: 1 eur, components: left, right
uses left: part
  -> with quantity: 2, own_cost: 5 eur
uses right: part
  -> with quantity: 1, own_cost: 9 eur
rule total: mix.unit_cost
rule first_cost: (mix.components -> first).own_cost
",
        part_spec()
    ));
    let response = evaluate(&engine, "recipe", Data::new());
    assert_eq!(value(&response, "total"), "20 eur");
    assert_eq!(value(&response, "first_cost"), "5 eur");
}

#[test]
fn sealed_uses_alias_instance_list_rejects_evaluation_data() {
    let engine = load_ok(format!(
        "{}
spec recipe
uses mix: part
  -> with quantity: 1, own_cost: 1 eur, components: left
uses left: part
  -> with quantity: 2, own_cost: 5 eur
rule total: mix.unit_cost
",
        part_spec()
    ));
    let err = evaluate_err(
        &engine,
        "recipe",
        data([("mix.components", InputValue::Rows(Vec::new()))]),
    );
    assert_eq!(err.to_string(), "invalid request: Intake");
}

#[test]
fn instance_list_binding_rejects_alias_of_wrong_spec() {
    let err = document::load_planning_err(&format!(
        "{}
spec ingredient
data price: number
spec recipe
uses mix: part
  -> with quantity: 1, own_cost: 1 eur, components: sugar
uses sugar: ingredient
  -> with price: 2
",
        part_spec()
    ));
    assert_eq!(
        &err,
        "source-1.lemma:317..334: row type or key does not match the receiving list"
    );
}

#[test]
fn cyclic_uses_alias_instance_list_wiring_is_planning_error() {
    let err = document::load_planning_err(&format!(
        "{}
spec recipe
uses mix: part
  -> with quantity: 1, own_cost: 1 eur, components: left
uses left: part
  -> with quantity: 1, own_cost: 5 eur, components: mix
rule total: mix.unit_cost
",
        part_spec()
    ));
    assert_eq!(
        &err,
        "Circular dependency at source-1.lemma:282..298 at source-1.lemma:355..370"
    );
}

#[test]
fn offer_bundle_is_47_77_eur() {
    let engine = load_ok(
        r#"
spec offer
data money: measure
  -> unit eur: 1.00
data items: offer list
data list_price: money
data bundle_discount: ratio
rule price:
  list_price
  unless items -> count > 0 then (items -> sum items.price) * (100% - bundle_discount)
"#,
    );
    let internet = data([(
        "list_price",
        InputValue::Amount(
            rust_decimal::Decimal::from_str_exact("40.00").unwrap(),
            "eur".into(),
        ),
    )]);
    let tv_base = data([(
        "list_price",
        InputValue::Amount(
            rust_decimal::Decimal::from_str_exact("10.00").unwrap(),
            "eur".into(),
        ),
    )]);
    let extra = data([(
        "list_price",
        InputValue::Amount(
            rust_decimal::Decimal::from_str_exact("8.00").unwrap(),
            "eur".into(),
        ),
    )]);
    let tv = data([
        ("bundle_discount", InputValue::Percent(10.into())),
        ("items", InputValue::Rows(vec![tv_base, extra])),
    ]);
    let response = evaluate(
        &engine,
        "offer",
        data([
            ("bundle_discount", InputValue::Percent(15.into())),
            ("items", InputValue::Rows(vec![internet, tv])),
        ]),
    );
    assert_eq!(value(&response, "price"), "47.77 eur");
}

#[test]
fn shift_chain_all_rested() {
    let engine = load_ok(
        r#"
spec shift
uses lemma std
data next: shift list
data start: date
data end: date
rule enough_rest:
  true
  unless next -> count > 0 then (next -> first).start >= end + 11 hour
rule all_rested:
  enough_rest
  unless next -> count > 0 then enough_rest and (next -> all next.all_rested)
"#,
    );
    let later = data([
        ("start", InputValue::Date("2026-10-06".into())),
        ("end", InputValue::Date("2026-10-06".into())),
    ]);
    let response = evaluate(
        &engine,
        "shift",
        data([
            ("start", InputValue::Date("2026-10-05".into())),
            ("end", InputValue::Date("2026-10-05".into())),
            ("next", InputValue::Rows(vec![later])),
        ]),
    );
    assert_eq!(value(&response, "all_rested"), "true");
}

#[test]
fn source_rows_on_self_list_are_planning_error() {
    let err = document::load_planning_err(
        r#"
spec part
data components: part list
  -> with quantity: 1
data quantity: number
"#,
    );
    assert_eq!(
        &err,
        "source-1.lemma:11..59: self-list components cannot have written rows"
    );
}

#[test]
fn single_instance_self_uses_is_planning_error() {
    let err = document::load_err(
        r#"
spec part
uses child: part
"#,
    );
    assert_eq!(
        &err,
        "part cannot reference itself at source-1.lemma:1..10 at source-1.lemma:11..27"
    );
}

#[test]
fn mutual_recursion_is_planning_error() {
    let err = document::load_planning_err(
        r#"
spec a
uses b
data items: b list
spec b
uses a
data items: a list
"#,
    );
    assert_eq!(
        &err,
        "Spec dependency cycle: b depends on a at source-1.lemma:1..7 at source-1.lemma:41..47"
    );
}

#[test]
fn same_row_cycle_is_planning_error() {
    let err = document::load_planning_err(
        r#"
spec part
data components: part list
rule unit_cost:
  unit_cost + 1
"#,
    );
    assert_eq!(
        &err,
        "Circular dependency (rules: unit_cost) at source-1.lemma:56..69 at source-1.lemma:56..65"
    );
}

#[test]
fn recursive_rule_without_seed_is_planning_error() {
    let err = document::load_planning_err(
        r#"
spec part
data components: part list
rule unit_cost:
  components -> sum components.unit_cost
"#,
    );
    assert_eq!(
        &err,
        "source-1.lemma:56..94: cannot infer the type of this recursive member"
    );
}

#[test]
fn factored_self_list_two_rules_evaluates() {
    let engine = load_ok(
        r#"
spec part
data money: measure
  -> unit eur: 1.00
data components: part list
data quantity: number
data own_cost: money
rule children_cost:
  components -> sum(components.quantity * components.unit_cost)
rule unit_cost:
  own_cost + children_cost
"#,
    );
    let response = evaluate(
        &engine,
        "part",
        data([
            ("quantity", InputValue::Integer(1)),
            ("own_cost", InputValue::Amount(1.into(), "eur".into())),
            (
                "components",
                InputValue::Rows(vec![data([
                    ("quantity", InputValue::Integer(3)),
                    ("own_cost", InputValue::Amount(2.into(), "eur".into())),
                ])]),
            ),
        ]),
    );
    assert_eq!(value(&response, "unit_cost"), "7 eur");
}

#[test]
fn factored_self_list_three_rules_evaluates() {
    let engine = load_ok(
        r#"
spec part
data money: measure
  -> unit eur: 1.00
data components: part list
data quantity: number
data own_cost: money
rule children_cost:
  components -> sum(components.quantity * components.unit_cost)
rule base:
  own_cost
  unless components -> count > 0 then children_cost
rule unit_cost:
  base
"#,
    );
    let response = evaluate(
        &engine,
        "part",
        data([
            ("quantity", InputValue::Integer(1)),
            ("own_cost", InputValue::Amount(1.into(), "eur".into())),
            (
                "components",
                InputValue::Rows(vec![data([
                    ("quantity", InputValue::Integer(3)),
                    ("own_cost", InputValue::Amount(2.into(), "eur".into())),
                ])]),
            ),
        ]),
    );
    // Non-leaf chooses children_cost only: 3 × 2 eur.
    assert_eq!(value(&response, "unit_cost"), "6 eur");
}

#[test]
fn factored_self_list_line_total_multiply_evaluates() {
    // Recipe-style: row rollup is line_total, which multiplies into unit_cost
    // (same-instance) before unit_cost adds the children rollup.
    let engine = load_ok(
        r#"
spec part
data money: measure
  -> unit eur: 1.00
data components: part list
data quantity: number
data own_cost: money
rule children_cost:
  components -> sum components.line_total
rule line_total:
  quantity * unit_cost
rule unit_cost:
  own_cost + children_cost
"#,
    );
    let response = evaluate(
        &engine,
        "part",
        data([
            ("quantity", InputValue::Integer(1)),
            ("own_cost", InputValue::Amount(1.into(), "eur".into())),
            (
                "components",
                InputValue::Rows(vec![data([
                    ("quantity", InputValue::Integer(3)),
                    ("own_cost", InputValue::Amount(2.into(), "eur".into())),
                ])]),
            ),
        ]),
    );
    // Leaf unit_cost = 2, line_total = 3*2 = 6; parent unit_cost = 1+6 = 7.
    assert_eq!(value(&response, "unit_cost"), "7 eur");
    assert_eq!(value(&response, "line_total"), "7 eur");
}

#[test]
fn stacked_self_list_row_rollups_evaluate() {
    let engine = load_ok(
        r#"
spec part
data money: measure
  -> unit eur: 1.00
data components: part list
data own_cost: money
rule rollup_top:
  components -> sum components.mid
rule mid:
  components -> sum components.unit_cost
rule unit_cost:
  own_cost
"#,
    );
    let leaf = data([("own_cost", InputValue::Amount(2.into(), "eur".into()))]);
    let mid_row = data([
        ("own_cost", InputValue::Amount(0.into(), "eur".into())),
        ("components", InputValue::Rows(vec![leaf])),
    ]);
    let response = evaluate(
        &engine,
        "part",
        data([
            ("own_cost", InputValue::Amount(0.into(), "eur".into())),
            ("components", InputValue::Rows(vec![mid_row])),
        ]),
    );
    // Root mid sums child unit_cost (own_cost 0). Root rollup_top sums child mid
    // (child mid = leaf unit_cost = 2).
    assert_eq!(value(&response, "unit_cost"), "0 eur");
    assert_eq!(value(&response, "mid"), "0 eur");
    assert_eq!(value(&response, "rollup_top"), "2 eur");
}

#[test]
fn factored_self_list_first_member_multiply_evaluates() {
    let engine = load_ok(
        r#"
spec part
data money: measure
  -> unit eur: 1.00
data components: part list
data quantity: number
data own_cost: money
rule children:
  components -> sum components.line_total
rule line_total:
  quantity * (components -> first).unit_cost
  unless components -> count is 0 then quantity * own_cost
rule unit_cost:
  own_cost + children
"#,
    );
    let response = evaluate(
        &engine,
        "part",
        data([
            ("quantity", InputValue::Integer(1)),
            ("own_cost", InputValue::Amount(1.into(), "eur".into())),
            (
                "components",
                InputValue::Rows(vec![data([
                    ("quantity", InputValue::Integer(3)),
                    ("own_cost", InputValue::Amount(2.into(), "eur".into())),
                ])]),
            ),
        ]),
    );
    // Leaf: no children → line_total = 3 * 2 = 6; parent unit_cost = 1 + 6 = 7.
    assert_eq!(value(&response, "unit_cost"), "7 eur");
}

#[test]
fn factored_self_list_data_ref_multiply_evaluates() {
    // `-> with amount: unit_cost` is a data→rule reference; line_total seeds through that path.
    let engine = load_ok(
        r#"
spec holder
data money: measure
  -> unit eur: 1.00
data amount: money

spec part
uses holder: holder
  -> with amount: unit_cost
data components: part list
data quantity: number
data own_cost: holder.money
rule children_cost:
  components -> sum components.line_total
rule line_total:
  quantity * holder.amount
rule unit_cost:
  own_cost + children_cost
"#,
    );
    let response = evaluate(
        &engine,
        "part",
        data([
            ("quantity", InputValue::Integer(1)),
            ("own_cost", InputValue::Amount(1.into(), "eur".into())),
            (
                "components",
                InputValue::Rows(vec![data([
                    ("quantity", InputValue::Integer(3)),
                    ("own_cost", InputValue::Amount(2.into(), "eur".into())),
                ])]),
            ),
        ]),
    );
    assert_eq!(value(&response, "unit_cost"), "7 eur");
    assert_eq!(value(&response, "line_total"), "7 eur");
}

#[test]
fn missing_data_uses_row_number_paths_post_order() {
    let engine = load_ok(part_spec());
    let leaf = data([("quantity", InputValue::Integer(1))]);
    let parent = data([
        ("quantity", InputValue::Integer(1)),
        ("own_cost", InputValue::Amount(40.into(), "eur".into())),
        (
            "components",
            InputValue::Rows(vec![leaf, data([("quantity", InputValue::Integer(1))])]),
        ),
    ]);
    let response = evaluate(
        &engine,
        "part",
        data([
            ("quantity", InputValue::Integer(1)),
            ("own_cost", InputValue::Amount(0.into(), "eur".into())),
            ("components", InputValue::Rows(vec![parent])),
        ]),
    );
    let paths = present_paths(&response, "unit_cost");
    let first = paths
        .iter()
        .position(|path| path == "components.1.components.1.own_cost")
        .expect("first missing leaf");
    let second = paths
        .iter()
        .position(|path| path == "components.1.components.2.own_cost")
        .expect("second missing leaf");
    assert!(first < second, "post-order missing_data: {paths:?}");
}

#[test]
fn deep_chain_evaluates() {
    let engine = load_ok(part_spec());
    let mut tree = data([
        ("quantity", InputValue::Integer(1)),
        ("own_cost", InputValue::Amount(1.into(), "eur".into())),
    ]);
    for _ in 0..3 {
        tree = data([
            ("quantity", InputValue::Integer(1)),
            ("own_cost", InputValue::Amount(1.into(), "eur".into())),
            ("components", InputValue::Rows(vec![tree])),
        ]);
    }
    let response = evaluate(&engine, "part", tree);
    assert_eq!(value(&response, "unit_cost"), "4 eur");
}

#[test]
fn nested_rows_preserve_leaf_input() {
    let engine = load_ok(part_spec());
    let nested = data([(
        "components",
        InputValue::Rows(vec![data([(
            "components",
            InputValue::Rows(vec![data([(
                "own_cost",
                InputValue::Amount(1.into(), "eur".into()),
            )])]),
        )])]),
    )]);
    let answer = evaluate(&engine, "part", nested);
    assert_eq!(
        value(&answer, "components.1.components.1.own_cost"),
        "1 eur"
    );
    assert!(answer["unit_cost"].needed().contains("own_cost"));
}

#[test]
fn self_list_inside_another_consumer_evaluates() {
    let engine = load_ok(
        r#"
spec part
data money: measure
  -> unit eur: 1.00
data components: part list
data quantity: number
data own_cost: money
rule unit_cost:
  own_cost + (components -> sum(components.quantity * components.unit_cost))

spec bike
uses part
data parts: part list
rule total:
  parts -> sum(parts.quantity * parts.unit_cost)
"#,
    );
    let spoke = data([
        ("quantity", InputValue::Integer(32)),
        (
            "own_cost",
            InputValue::Amount(
                rust_decimal::Decimal::from_str_exact("0.25").unwrap(),
                "eur".into(),
            ),
        ),
    ]);
    let nipple = data([
        ("quantity", InputValue::Integer(1)),
        ("own_cost", InputValue::Amount(22.into(), "eur".into())),
    ]);
    let hub = data([
        ("quantity", InputValue::Integer(1)),
        ("own_cost", InputValue::Amount(18.into(), "eur".into())),
    ]);
    let rim = data([
        ("quantity", InputValue::Integer(1)),
        ("own_cost", InputValue::Amount(5.into(), "eur".into())),
    ]);
    let wheel = data([
        ("quantity", InputValue::Integer(2)),
        ("own_cost", InputValue::Amount(0.into(), "eur".into())),
        (
            "components",
            InputValue::Rows(vec![rim, hub, spoke, nipple]),
        ),
    ]);
    let chainring = data([
        ("quantity", InputValue::Integer(1)),
        ("own_cost", InputValue::Amount(25.into(), "eur".into())),
    ]);
    let cassette = data([
        ("quantity", InputValue::Integer(1)),
        ("own_cost", InputValue::Amount(60.into(), "eur".into())),
    ]);
    let crank = data([
        ("quantity", InputValue::Integer(1)),
        ("own_cost", InputValue::Amount(10.into(), "eur".into())),
    ]);
    let drivetrain = data([
        ("quantity", InputValue::Integer(1)),
        ("own_cost", InputValue::Amount(0.into(), "eur".into())),
        (
            "components",
            InputValue::Rows(vec![crank, chainring, cassette]),
        ),
    ]);
    let frame = data([
        ("quantity", InputValue::Integer(1)),
        ("own_cost", InputValue::Amount(40.into(), "eur".into())),
    ]);
    let fork = data([
        ("quantity", InputValue::Integer(1)),
        ("own_cost", InputValue::Amount(120.into(), "eur".into())),
    ]);
    let response = evaluate(
        &engine,
        "bike",
        data([(
            "parts",
            InputValue::Rows(vec![frame, wheel, fork, drivetrain]),
        )]),
    );
    assert_eq!(value(&response, "total"), "361 eur");
}

#[test]
fn nested_self_list_contributes_to_outer_total() {
    let engine = load_ok(
        r#"
spec part
data money: measure
  -> unit eur: 1.00
data components: part list
data own_cost: money
rule unit_cost:
  own_cost + (components -> sum components.unit_cost)

spec bike
uses part
data parts: part list
rule total:
  parts -> sum parts.unit_cost
"#,
    );
    let answer = evaluate(
        &engine,
        "bike",
        data([(
            "parts",
            InputValue::Rows(vec![data([
                ("own_cost", InputValue::Amount(1.into(), "eur".into())),
                (
                    "components",
                    InputValue::Rows(vec![data([(
                        "own_cost",
                        InputValue::Amount(1.into(), "eur".into()),
                    )])]),
                ),
            ])]),
        )]),
    );
    assert_eq!(value(&answer, "total"), "2 eur");
}

#[test]
fn keyed_self_list_find_on_children() {
    let engine = load_ok(
        r#"
spec part
data money: measure
  -> unit eur: 1.00
data sku: text
data components: part list
  -> key sku
data own_cost: money
rule unit_cost:
  own_cost + (components -> sum components.unit_cost)
rule child_cost:
  (components -> find "spoke").unit_cost
"#,
    );
    let response = evaluate(
        &engine,
        "part",
        data([
            ("sku", InputValue::Text("bike".into())),
            ("own_cost", InputValue::Amount(0.into(), "eur".into())),
            (
                "components",
                InputValue::Rows(vec![
                    data([
                        ("sku", InputValue::Text("rim".into())),
                        ("own_cost", InputValue::Amount(5.into(), "eur".into())),
                    ]),
                    data([
                        ("sku", InputValue::Text("spoke".into())),
                        ("own_cost", InputValue::Amount(2.into(), "eur".into())),
                    ]),
                ]),
            ),
        ]),
    );
    assert_eq!(value(&response, "child_cost"), "2 eur");
    assert_eq!(value(&response, "unit_cost"), "7 eur");
}

#[test]
fn keyed_self_list_nested_duplicate_key_vetoes() {
    let engine = load_ok(
        r#"
spec part
data money: measure
  -> unit eur: 1.00
data sku: text
data components: part list
  -> key sku
data own_cost: money
rule unit_cost:
  own_cost + (components -> sum components.unit_cost)
"#,
    );
    let response = evaluate(
        &engine,
        "part",
        data([
            ("sku", InputValue::Text("root".into())),
            ("own_cost", InputValue::Amount(0.into(), "eur".into())),
            (
                "components",
                InputValue::Rows(vec![data([
                    ("sku", InputValue::Text("wheel".into())),
                    ("own_cost", InputValue::Amount(0.into(), "eur".into())),
                    (
                        "components",
                        InputValue::Rows(vec![
                            data([
                                ("sku", InputValue::Text("spoke".into())),
                                ("own_cost", InputValue::Amount(1.into(), "eur".into())),
                            ]),
                            data([
                                ("sku", InputValue::Text("spoke".into())),
                                ("own_cost", InputValue::Amount(2.into(), "eur".into())),
                            ]),
                        ]),
                    ),
                ])]),
            ),
        ]),
    );
    assert_requirement(&response, "unit_cost", Requirement::Stated);
}

#[test]
fn recursion_via_first_member_read_evaluates() {
    let engine = load_ok(
        r#"
spec part
data money: measure
  -> unit eur: 1.00
data components: part list
data own_cost: money
rule unit_cost:
  own_cost
  unless components -> count > 0 then own_cost + (components -> first).unit_cost
"#,
    );
    let leaf = data([("own_cost", InputValue::Amount(1.into(), "eur".into()))]);
    let mid = data([
        ("own_cost", InputValue::Amount(1.into(), "eur".into())),
        ("components", InputValue::Rows(vec![leaf])),
    ]);
    let response = evaluate(
        &engine,
        "part",
        data([
            ("own_cost", InputValue::Amount(1.into(), "eur".into())),
            ("components", InputValue::Rows(vec![mid])),
        ]),
    );
    assert_eq!(value(&response, "unit_cost"), "3 eur");
}

#[test]
fn data_reference_to_recursive_rule_types_and_evaluates() {
    let engine = load_ok(
        r#"
spec holder
data money: measure
  -> unit eur: 1.00
data amount: money

spec part
uses holder: holder
  -> with amount: unit_cost
data components: part list
data own_cost: holder.money
rule unit_cost:
  own_cost + (components -> sum components.unit_cost)
rule bill:
  own_cost + (components -> sum components.holder.amount)
"#,
    );
    let response = evaluate(
        &engine,
        "part",
        data([
            ("own_cost", InputValue::Amount(1.into(), "eur".into())),
            (
                "components",
                InputValue::Rows(vec![data([(
                    "own_cost",
                    InputValue::Amount(2.into(), "eur".into()),
                )])]),
            ),
        ]),
    );
    assert_eq!(value(&response, "bill"), "3 eur");
}

const ORDER_WITH_ROW_ITEM: &str = r#"
spec product_info
data price: measure
  -> unit eur: 1.00
spec line
uses item: product_info
data qty: number
spec order
uses line
data lines: line list
  -> with qty: 1, item.price: 2 eur
rule first_item:
  (lines -> first).item
rule first_price:
  first_item.price
"#;

#[test]
fn first_member_explains_its_row_bound_uses_instance() {
    let answer = document::evaluate(ORDER_WITH_ROW_ITEM, "order");
    assert_eq!(answer["first_price"].format(), Some("2 eur"));
    assert!(matches!(
        answer["first_item"].value(),
        Some(lemma_engine::Value::Instance)
    ));
    let graph = answer["first_price"].explain();
    let price = graph
        .iter()
        .find(|step| step.path() == "lines.1.item.price")
        .expect("price in the row's item");
    assert_eq!(price.spec, "product_info");
    assert_eq!(price.format(), Some("2 eur"));
}

#[test]
fn first_member_can_return_its_row_bound_uses_instance() {
    let engine = load_ok(ORDER_WITH_ROW_ITEM);
    let response = evaluate(&engine, "order", Data::new());
    assert_eq!(value(&response, "first_price"), "2 eur");

    assert_instance(
        &response,
        "first_item.price",
        "product_info",
        "lines.1.item",
        "2 eur",
    );
}

#[test]
fn first_member_can_return_nested_row_bound_uses_instance() {
    let engine = load_ok(
        r#"
spec holder
data money: measure
  -> unit eur: 1.00
data amount: money

spec wrapper
uses holder: holder
  -> with amount: 5 eur

spec line
uses wrapper: wrapper
data quantity: number

spec order
uses line
data lines: line list
  -> with quantity: 1
rule first_holder:
  (lines -> first).wrapper.holder
rule first_amount:
  first_holder.amount
"#,
    );
    let response = evaluate(&engine, "order", Data::new());
    assert_eq!(value(&response, "first_amount"), "5 eur");
    assert_instance(
        &response,
        "first_holder.amount",
        "holder",
        "lines.1.wrapper.holder",
        "5 eur",
    );
}

#[test]
fn row_bound_uses_instance_resolves_rule_overlay_in_row_context() {
    let engine = load_ok(
        r#"
spec product_info
data money: measure
  -> unit eur: 1.00
data price: money

spec line
uses item: product_info
  -> with price: item_price
data base_price: item.money
rule item_price:
  base_price

spec order
uses line
data lines: line list
  -> with base_price: 2 eur
rule first_item:
  (lines -> first).item
rule first_price:
  first_item.price
"#,
    );
    let response = evaluate(&engine, "order", Data::new());
    assert_eq!(value(&response, "first_price"), "2 eur");
}

#[test]
fn reducing_row_bound_uses_instance_is_type_error() {
    let code = r#"
spec product_info
data price: measure
  -> unit eur: 1.00
spec line
uses item: product_info
data qty: number
spec order
uses line
data lines: line list
  -> with qty: 1, item.price: 2 eur
rule item_total:
  lines -> sum lines.item
"#;
    assert_eq!(
        document::load_planning_err(code),
        "source-1.lemma:208..231: incompatible row expression"
    );
}

#[test]
fn uses_instance_cannot_be_an_instance_list_key() {
    let code = r#"
spec product_info
data code: text

spec line
uses item: product_info

spec order
uses line
data lines: line list
  -> key item
"#;
    let err = document::plan_all(&mut Engine::new(), code).expect_err("invalid key");
    let lemma_engine::Error::Admission(lemma_engine::runtime::LoadError::Rejected(reports)) = err
    else {
        panic!("{err}")
    };
    assert!(reports.iter().any(|d| matches!(
        d.report.reason,
        lemma_engine::core::plan::reports::Reason::KeyNotPart
    )));
}

#[test]
fn source_row_cannot_bind_a_uses_instance_as_a_whole() {
    let err = document::load_planning_err(
        r#"
spec product_info
data code: text

spec line
uses item: product_info

spec order
uses line
data lines: line list
  -> with item: "not-an-instance"
"#,
    );
    assert_eq!(
        &err,
        "source-1.lemma:119..147: expected an open row field item"
    );
}

#[test]
fn first_self_list_member_reads_literal_uses_data() {
    let engine = load_ok(
        r#"
spec holder
data money: measure
  -> unit eur: 1.00
data amount: money

spec part
uses holder: holder
  -> with amount: 5 eur
data components: part list
data own_cost: holder.money
rule probe:
  (components -> first).holder.amount
  unless components -> count is 0 then own_cost
"#,
    );
    let response = evaluate(
        &engine,
        "part",
        data([
            ("own_cost", InputValue::Amount(1.into(), "eur".into())),
            (
                "components",
                InputValue::Rows(vec![data([(
                    "own_cost",
                    InputValue::Amount(2.into(), "eur".into()),
                )])]),
            ),
        ]),
    );
    assert_eq!(value(&response, "probe"), "5 eur");
}

#[test]
fn first_self_list_member_reads_recursive_uses_reference() {
    let engine = load_ok(
        r#"
spec holder
data money: measure
  -> unit eur: 1.00
data amount: money

spec part
uses holder: holder
  -> with amount: unit_cost
data components: part list
data quantity: number
data own_cost: holder.money
rule children:
  components -> sum components.line_total
rule line_total:
  quantity * (components -> first).holder.amount
  unless components -> count is 0 then quantity * own_cost
rule unit_cost:
  own_cost + children
"#,
    );
    let response = evaluate(
        &engine,
        "part",
        data([
            ("quantity", InputValue::Integer(1)),
            ("own_cost", InputValue::Amount(1.into(), "eur".into())),
            (
                "components",
                InputValue::Rows(vec![data([
                    ("quantity", InputValue::Integer(3)),
                    ("own_cost", InputValue::Amount(2.into(), "eur".into())),
                ])]),
            ),
        ]),
    );
    assert_eq!(value(&response, "unit_cost"), "7 eur");
}

#[test]
fn first_self_list_member_reads_uses_rule() {
    let engine = load_ok(
        r#"
spec holder
data money: measure
  -> unit eur: 1.00
rule amount:
  5 eur

spec part
uses holder: holder
data components: part list
data own_cost: holder.money
rule probe:
  (components -> first).holder.amount
  unless components -> count is 0 then own_cost
"#,
    );
    let response = evaluate(
        &engine,
        "part",
        data([
            ("own_cost", InputValue::Amount(1.into(), "eur".into())),
            (
                "components",
                InputValue::Rows(vec![data([(
                    "own_cost",
                    InputValue::Amount(2.into(), "eur".into()),
                )])]),
            ),
        ]),
    );
    assert_eq!(value(&response, "probe"), "5 eur");
}

#[test]
fn expression_with_named_instance_appends_row() {
    let engine = crate::document::load_ok(
        r#"
spec employee
data name: text
spec payroll
uses ada: employee
  -> with name: "Ada"
uses employee
data staff: employee list
  -> with name: "Grace"
rule extended:
  staff -> with ada
rule n:
  extended -> count
rule last_name:
  (extended -> last).name
"#,
    );
    let response = engine
        .evaluate("payroll", "2026-10-05", lemma_engine::data! {})
        .expect("evaluate");
    assert_eq!(response["n"], 2);
    assert!(
        matches!(response["last_name"].value(), Some(lemma_engine::Value::Text(s)) if s == "Ada")
    );
}

#[test]
fn uses_wire_list_slot_from_local_data_list() {
    let engine = document::load_ok(
        r#"
spec line
data qty: number
spec order
uses line
data lines: line list
rule total: lines -> sum qty
spec wrapper
uses o: order
  -> with lines: extras
uses line
data extras: line list
  -> with qty: 1
rule out: o.total
"#,
    );
    assert_eq!(
        engine
            .evaluate("wrapper", "2026-10-05", lemma_engine::data! {})
            .expect("evaluate")["out"],
        1
    );
}

#[test]
fn binding_through_instance_list_is_planning_error() {
    let err = document::load_planning_err(
        r#"
spec line
data qty: number
spec order
uses line
data lines: line list
spec wrapper
uses o: order
  -> with lines.qty: 1
"#,
    );
    assert_eq!(
        &err,
        "source-1.lemma:103..120: expected an imported instance at lines"
    );
}

#[test]
fn pinned_self_list_uses_pinned_body() {
    // Shared undated money family so 2024 and 2025 part versions can add costs.
    let engine = load_files(&[(
        "part.lemma",
        r#"
spec units
data money: measure
  -> unit eur: 1.00

spec part 2024-01-01
uses units
data components: part list
data own_cost: units.money
rule unit_cost:
  own_cost * 2

spec part 2025-01-01
uses units
uses part 2024-01-01
data components: part list
data own_cost: units.money
rule unit_cost:
  own_cost + (components -> sum components.unit_cost)
"#,
    )]);
    let response = engine
        .evaluate(
            "part",
            &crate::temporal::date(2025, 6, 1),
            data([
                ("own_cost", InputValue::Amount(1.into(), "eur".into())),
                (
                    "components",
                    InputValue::Rows(vec![data([(
                        "own_cost",
                        InputValue::Amount(5.into(), "eur".into()),
                    )])]),
                ),
            ]),
        )
        .unwrap();
    // child uses 2024 body: 5*2=10; parent 2025: 1+10=11
    assert_eq!(value(&response, "unit_cost"), "11 eur");
}

#[test]
fn mutual_recursion_through_rows_evaluates_bottom_up() {
    let engine = load_ok(
        r#"
spec node
data children: node list
rule a:
  1 + (children -> sum children.b)
rule b:
  1 + (children -> sum children.a)
"#,
    );
    let leaf = Data::new();
    let response = evaluate(
        &engine,
        "node",
        data([("children", InputValue::Rows(vec![leaf]))]),
    );
    // Leaf: a = 1, b = 1. Parent: a = 1 + b_child = 2, b = 1 + a_child = 2.
    assert_eq!(value(&response, "a"), "2");
    assert_eq!(value(&response, "b"), "2");
}

#[test]
fn one_rule_evaluates_at_every_depth_of_a_row_tree() {
    let engine = load_ok(
        r#"
spec node
data amount: number
data children: node list
rule total:
  amount + (children -> sum children.total)
"#,
    );
    let leaf = |amount: &str| data([("amount", InputValue::Integer(amount.parse().unwrap()))]);
    let branch = |amount: &str, children| {
        data([
            ("amount", InputValue::Integer(amount.parse().unwrap())),
            ("children", InputValue::Rows(children)),
        ])
    };
    let response = evaluate(
        &engine,
        "node",
        data([
            ("amount", InputValue::Integer(1)),
            (
                "children",
                InputValue::Rows(vec![
                    branch("10", vec![branch("100", vec![leaf("1000")]), leaf("200")]),
                    leaf("20"),
                ]),
            ),
        ]),
    );
    assert_eq!(value(&response, "total"), "1331");
}

#[test]
fn recursive_seed_type_mismatch_is_planning_error() {
    let err = document::load_planning_err(
        r#"
spec part
data money: measure
  -> unit eur: 1.00
data components: part list
data own_cost: number
rule unit_cost:
  (components -> sum components.unit_cost) * 1 eur
  unless components -> count is 0 then own_cost
"#,
    );
    assert_eq!(
        &err,
        "source-1.lemma:206..214: branch result differs from the rule type"
    );
}

#[test]
fn explanation_on_recursive_rule_uses_row_number_labels() {
    let engine = document::load_ok(part_spec());
    use lemma_engine::{data, InputValue::Amount};
    let answer = engine
        .evaluate(
            "part",
            "2026",
            data! {
                "quantity":1, "own_cost":Amount(1.into(), "eur".into()),
                "components":[{"quantity":1, "own_cost":Amount(2.into(), "eur".into()),
                    "components":[{"quantity":1, "own_cost":Amount(3.into(), "eur".into())}]
                }]
            },
        )
        .expect("evaluate");
    let total = &answer["unit_cost"];
    assert_eq!(total.format(), Some("6 eur"));
    let text = total.explain().to_string();
    for suffix in ["quantity: 1", "unit_cost: 5 eur"] {
        assert!(text.lines().any(|line| line.ends_with(suffix)), "{text}");
    }
    assert!(
        text.lines().any(|line| line
            .split_whitespace()
            .collect::<Vec<_>>()
            .windows(2)
            .any(|words| matches!(words, ["├─" | "└─", "1."]))),
        "numbered rows use tree connectors:\n{text}"
    );
}

#[test]
fn show_on_self_list_spec_lists_components_once() {
    let engine = load_ok(part_spec());
    let plan = engine.plan("part", "2026").unwrap();
    let keys = plan
        .show()
        .declaration
        .data
        .iter()
        .map(|d| d.reference.to_string())
        .filter(|name| name.split('.').next() == Some("components"))
        .collect::<Vec<_>>();
    assert_eq!(keys, ["components"]);
}

#[test]
fn recursive_root_typed_during_seeding_gets_full_body_type() {
    let engine = load_ok(
        r#"
spec part
data money: measure
  -> unit eur: 1.00
data components: part list
data quantity: number
data own_cost: money
rule unit_cost:
  own_cost + (components -> sum(components.quantity * components.unit_cost))
rule doubled: unit_cost * 2
"#,
    );
    let rim = data([
        ("quantity", InputValue::Integer(2)),
        ("own_cost", InputValue::Amount(3.into(), "eur".into())),
    ]);
    let response = evaluate(
        &engine,
        "part",
        data([
            ("quantity", InputValue::Integer(1)),
            ("own_cost", InputValue::Amount(0.into(), "eur".into())),
            ("components", InputValue::Rows(vec![rim])),
        ]),
    );
    assert_eq!(value(&response, "unit_cost"), "6 eur");
    assert_eq!(value(&response, "doubled"), "12 eur");

    let plan = engine.plan("part", "2026").unwrap();
    assert_eq!(plan.measure_name("unit_cost"), Some("money"));
}

#[test]
fn row_dependent_cell_is_recomputed_per_row() {
    let engine = load_ok(
        r#"
spec part
data components: part list
data quantity: number
rule weight: quantity * 10
rule total_weight: components -> sum(components.weight)
rule total_doubled: components -> sum(components.weight * 2)
"#,
    );
    let rows = InputValue::Rows(vec![
        data([("quantity", InputValue::Integer(1))]),
        data([("quantity", InputValue::Integer(2))]),
        data([("quantity", InputValue::Integer(3))]),
    ]);
    let response = evaluate(
        &engine,
        "part",
        data([("quantity", InputValue::Integer(0)), ("components", rows)]),
    );
    assert_eq!(value(&response, "total_weight"), "60");
    assert_eq!(value(&response, "total_doubled"), "120");
}

fn parts_plan(source: &str, depth: usize) -> lemma_engine::runtime::ExecutionPlan {
    lemma_engine::compile_plan(
        "parts.lemma",
        source,
        lemma_engine::Selection {
            repository: None,
            name: "part",
            instant: 0,
        },
        lemma_engine::Limits {
            steps: lemma_engine::core::plan::bound::LONGEST,
            rows: depth,
        },
        &Default::default(),
    )
    .unwrap_or_else(|error| {
        use lemma_engine::core::plan::reports::Reason;
        if let lemma_engine::Error::Admission(lemma_engine::runtime::LoadError::Rejected(reports)) =
            &error
        {
            for diagnostic in reports {
                match diagnostic.report.reason {
                    Reason::RoomAboveLimit => panic!("depth {depth} exceeds planner room"),
                    Reason::BoundAboveSteps | Reason::BoundAboveLongest => {
                        panic!("depth {depth} exceeds planner steps")
                    }
                    _ => {}
                }
            }
        }
        panic!("cannot plan depth {depth}: {error}")
    })
}

fn component_chain(depth: usize, missing_leaf: bool) {
    use lemma_engine::core::{
        eval::{
            cells::{num_of, path_segments},
            heap::Seg,
            outcome::Outcome,
            query::machine::MustKeys,
            request::ReqFactor,
        },
        math::rationals::{from_i64, small_integer},
    };
    use lemma_engine::runtime::{Input, ReqVal};
    let plan = parts_plan(part_spec(), depth);
    let (measure, unit) = plan.sources().definitions[0]
        .sizes
        .iter()
        .find_map(|(&key, decl)| (decl.name == "eur").then_some(key))
        .expect("eur");
    let cost = Seg::Label(plan.label("own_cost").unwrap());
    let components = Seg::Label(plan.label("components").unwrap());
    let quantity = Seg::Label(plan.label("quantity").unwrap());
    let total = plan.label("unit_cost").unwrap();
    let mut input = Input::default();
    input.paths.push(Vec::new());
    let mut path = 0;
    for level in 0..=depth {
        if level != 0 {
            let count = input.extend_path(path, vec![quantity]);
            input.supply_at(count, ReqVal::Num(from_i64(1)));
        }
        if level != depth || !missing_leaf {
            let price = input.extend_path(path, vec![cost]);
            input.supply_at(
                price,
                ReqVal::Amount(
                    from_i64(1),
                    vec![ReqFactor {
                        path,
                        measure,
                        unit,
                        exponent: 1,
                    }],
                ),
            );
        }
        if level < depth {
            let list = input.extend_path(path, vec![components]);
            input.supply_at(list, ReqVal::Rows(1));
            path = input.extend_path(list, vec![Seg::Position(1)]);
        }
    }
    let mut prefix = [components, Seg::Position(1)].repeat(depth);
    prefix.push(cost);
    let mut answer = plan.evaluate(input).expect("evaluate parts");
    match answer.outcome(total).expect("unit cost") {
        Outcome::Violation(_) => assert!(missing_leaf),
        Outcome::Val(id) => {
            assert!(!missing_leaf);
            assert_eq!(
                small_integer(&num_of(answer.heap(), id).unwrap()),
                Some(depth as i128 + 1)
            );
        }
    }
    let (needed, known) = answer.query(total).expect("part dependencies");
    assert_eq!(needed.spells(&prefix), missing_leaf);
    assert_eq!(known.spells(&prefix), !missing_leaf);
    assert!(known.spells(&[cost]));
    assert!(known.spells(&[components]));
    assert!(!needed.spells(&[components]));
    assert!(!known.spells(&[quantity]));
    let Some(MustKeys::Keys(keys)) = answer.must(total) else {
        panic!("a part can have a cost without components")
    };
    assert_eq!(keys.len(), 1);
    assert!(
        matches!(path_segments(answer.heap(), keys[0]).as_slice(), [Seg::Label(l)] if *l == plan.label("own_cost").unwrap())
    );
}

#[test]
fn component_chain_1_missing_cost_true() {
    component_chain(1, true);
}

#[test]
fn component_chain_1_missing_cost_false() {
    component_chain(1, false);
}

#[test]
fn component_chain_10_missing_cost_true() {
    component_chain(10, true);
}

#[test]
fn component_chain_10_missing_cost_false() {
    component_chain(10, false);
}

#[test]
fn component_chain_100_missing_cost_true() {
    component_chain(100, true);
}

#[test]
fn component_chain_100_missing_cost_false() {
    component_chain(100, false);
}

#[test]
fn component_chain_10000_missing_cost_true() {
    component_chain(10000, true);
}

#[test]
fn component_chain_10000_missing_cost_false() {
    component_chain(10000, false);
}

#[test]
fn required_component_cost_tracks_the_actual_row() {
    use lemma_engine::core::eval::{outcome::Outcome, query::machine::MustKeys};
    use lemma_engine::runtime::{Input, ReqVal, Segment};
    let plan = parts_plan(
        "spec part
data components: part list
data cost: number
rule initial_cost: (components -> first).cost",
        2,
    );
    let initial = plan.label("initial_cost").unwrap();
    let mut input = Input::default();
    input.set(&plan, "components", ReqVal::Rows(2)).unwrap();
    let mut answer = plan.evaluate(input).unwrap();
    assert!(matches!(
        answer.outcome(initial),
        Some(Outcome::Violation(_))
    ));
    let (needed, known) = answer.query(initial).unwrap();
    let rows = Segment::Member("components".into());
    let cost = |position| {
        plan.key(&[
            rows.clone(),
            Segment::Position(position),
            Segment::Member("cost".into()),
        ])
        .unwrap()
    };
    assert!(needed.spells(&cost(1)));
    assert!(!needed.spells(&cost(2)));
    assert!(known.spells(&plan.key(&[rows]).unwrap()));
    let Some(MustKeys::Keys(keys)) = answer.must(initial) else {
        panic!("one priced component suffices")
    };
    assert!(keys.is_empty());
}

#[test]
fn alternative_component_lists_only_require_the_selector() {
    use lemma_engine::core::eval::{cells::path_segments, query::machine::MustKeys};
    use lemma_engine::runtime::{Input, ReqVal, Segment};
    let plan = parts_plan(
        "spec part
data primary: part list
data substitutes: part list
data cost: number
data substitute: boolean
rule selected_cost: (primary -> first).cost unless substitute then (substitutes -> first).cost",
        2,
    );
    let selected = plan.label("selected_cost").unwrap();
    let selector = [Segment::Member("substitute".into())];
    for substitute in [true, false] {
        let mut input = Input::default();
        for list in ["primary", "substitutes"] {
            input.set(&plan, list, ReqVal::Rows(1)).unwrap();
        }
        input
            .set(&plan, "substitute", ReqVal::Bool(substitute))
            .unwrap();
        let mut answer = plan.evaluate(input).unwrap();
        let (needed, known) = answer.query(selected).unwrap();
        for (list, active) in [("primary", !substitute), ("substitutes", substitute)] {
            let path = [
                Segment::Member(list.into()),
                Segment::Position(1),
                Segment::Member("cost".into()),
            ];
            assert_eq!(needed.spells(&plan.key(&path).unwrap()), active);
        }
        assert!(known.spells(&plan.key(&selector).unwrap()));
        let Some(MustKeys::Keys(keys)) = answer.must(selected) else {
            panic!("either priced component suffices")
        };
        assert_eq!(keys.len(), 1);
        assert_eq!(
            plan.caller_path(&path_segments(answer.heap(), keys[0]))
                .unwrap(),
            selector
        );
    }
}

#[test]
fn impossible_component_projection_requires_all_keys() {
    use lemma_engine::core::eval::{outcome::Outcome, query::machine::MustKeys};
    use lemma_engine::runtime::{Input, ReqVal};
    let plan = parts_plan(
        "spec part
data components: part list
rule price: veto \"withdrawn from sale\"
rule chargeable: price > 0
rule initial_price: (components -> first).price",
        1,
    );
    let price = plan.label("initial_price").unwrap();
    for count in [0, 1] {
        let mut input = Input::default();
        input.set(&plan, "components", ReqVal::Rows(count)).unwrap();
        let mut answer = plan.evaluate(input).unwrap();
        assert!(matches!(answer.outcome(price), Some(Outcome::Violation(_))));
        assert!(matches!(answer.must(price), Some(MustKeys::All)));
    }
}

#[test]
fn alternating_component_costs_follow_only_the_selected_member_at_each_depth() {
    use lemma_engine::core::{
        eval::{cells::path_segments, heap::Seg, outcome::Outcome, query::machine::MustKeys},
        math::rationals::from_i64,
    };
    use lemma_engine::runtime::{Input, ReqVal};
    let plan = parts_plan(
        "spec part
data components: part list
data assembly: number
data labour: number
rule assembled: assembly + (components -> sum components.worked)
rule worked: labour + (components -> sum components.assembled)",
        2,
    );
    let field = |name| Seg::Label(plan.label(name).unwrap());
    let assembly = field("assembly");
    let labour = field("labour");
    let components = field("components");
    let first = Seg::Position(1);
    let mut input = Input::default();
    input.supply(vec![assembly], ReqVal::Num(from_i64(50)));
    input.supply(vec![components], ReqVal::Rows(1));
    input.supply(vec![components, first, labour], ReqVal::Num(from_i64(10)));
    input.supply(vec![components, first, components], ReqVal::Rows(1));
    let total = plan.label("assembled").unwrap();
    let mut answer = plan.evaluate(input).unwrap();
    assert!(matches!(answer.outcome(total), Some(Outcome::Violation(_))));
    let (needed, known) = answer.query(total).unwrap();
    assert!(known.spells(&[assembly]));
    assert!(known.spells(&[components, first, labour]));
    assert!(needed.spells(&[components, first, components, first, assembly]));
    for other in [
        vec![labour],
        vec![components, first, assembly],
        vec![components, first, components, first, labour],
    ] {
        assert!(!known.spells(&other));
        assert!(!needed.spells(&other));
    }
    let Some(MustKeys::Keys(keys)) = answer.must(total) else {
        panic!("assembly suffices when a part has no components")
    };
    assert_eq!(keys.len(), 1);
    assert!(
        matches!(path_segments(answer.heap(), keys[0]).as_slice(), [Seg::Label(l)] if *l == plan.label("assembly").unwrap())
    );
}
