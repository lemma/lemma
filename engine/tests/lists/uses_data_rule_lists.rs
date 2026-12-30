//! Input ownership, row bindings and constructed lists.
//!
//! - `data` is overridable input
//! - Constructed rows supply the fields their consumers read.
//! - `uses` is import only; never asks; `-> with` is sealed on that instance and
//!   applies to rows that name its alias.
//! - no `uses x list`; instance lists are `data` or a list-valued rule

use crate::document;

use crate::lists::*;

const ITEM: &str = r#"
spec item
data name: text
data score: number
data bonus: number
data ath: number
rule beat_ath:
  score + bonus > ath
rule scaled:
  score * bonus
"#;

fn missing_sorted(response: &Answer, rule: &str) -> Vec<String> {
    let mut keys = present_paths(response, rule);
    keys.sort();
    keys
}

// --- uses never asks; item asks ---
#[test]
fn open_singleton_item_asks_score_bonus_ath() {
    let engine = load_ok(format!(
        "{ITEM}
spec cart
uses item
rule check:
  item.beat_ath
"
    ));
    let response = evaluate(&engine, "cart", Data::new());
    assert_eq!(
        missing_sorted(&response, "check"),
        vec![
            "item.ath".to_string(),
            "item.bonus".to_string(),
            "item.score".to_string()
        ]
    );
}

#[test]
fn uses_constant_ath_sealed_item_does_not_ask_ath() {
    let engine = load_ok(format!(
        "{ITEM}
spec cart
uses item
  -> with ath: 1200
rule check:
  item.beat_ath
"
    ));
    let response = evaluate(&engine, "cart", Data::new());
    assert_eq!(
        missing_sorted(&response, "check"),
        vec!["item.bonus".to_string(), "item.score".to_string()]
    );
}

#[test]
fn sending_sealed_uses_ath_is_request_error() {
    let engine = crate::document::load_ok(format!(
        "{ITEM}
spec cart
uses item
  -> with ath: 1200
rule check:
  item.ath
"
    ));
    let err = engine
        .evaluate(
            "cart",
            "2026-10-05",
            "2026-10-05",
            lemma_engine::data! {"item.ath": 1},
        )
        .err()
        .expect("expected input error");
    assert_eq!(err.to_string(), "The request could not be processed.");
}

#[test]
fn leave_bonus_open_asks_item_bonus_only() {
    let engine = load_ok(format!(
        "{ITEM}
spec cart
uses item
  -> with ath: 1200
  -> with score: 1500
rule check:
  item.beat_ath
"
    ));
    let response = evaluate(&engine, "cart", Data::new());
    assert_eq!(
        missing_sorted(&response, "check"),
        vec!["item.bonus".to_string()]
    );
}

#[test]
fn wire_to_local_data_asks_extra_not_item_bonus() {
    let engine = load_ok(format!(
        "{ITEM}
spec cart
uses item
  -> with bonus: extra
data extra: number
rule check:
  item.beat_ath
"
    ));
    let response = evaluate(&engine, "cart", Data::new());
    let missing = missing_sorted(&response, "check");
    assert!(
        missing.contains(&"extra".to_string()),
        "expected extra in {missing:?}"
    );
    assert!(
        missing.contains(&"item.score".to_string()),
        "expected item.score in {missing:?}"
    );
    assert!(
        missing.contains(&"item.ath".to_string()),
        "expected item.ath in {missing:?}"
    );
    assert!(
        !missing.contains(&"item.bonus".to_string()),
        "must not ask item.bonus when wired to extra: {missing:?}"
    );
}

#[test]
fn sending_wired_item_bonus_is_request_error() {
    let engine = crate::document::load_ok(format!(
        "{ITEM}
spec cart
uses item
  -> with bonus: extra
  -> with score: 1
  -> with ath: 0
data extra: number
rule check:
  item.beat_ath
"
    ));
    let err = engine
        .evaluate(
            "cart",
            "2026-10-05",
            "2026-10-05",
            lemma_engine::data! {"extra": 5, "item.bonus": 9},
        )
        .err()
        .expect("expected input error");
    assert_eq!(err.to_string(), "The request could not be processed.");
}

#[test]
fn wire_shared_across_two_imports_asks_extra_once() {
    let engine = load_ok(format!(
        "{ITEM}
spec other
data bonus: number
rule doubled:
  bonus * 2

spec cart
uses item
  -> with bonus: extra
uses other
  -> with bonus: extra
data extra: number
rule out:
  item.scaled + other.doubled
"
    ));
    let response = evaluate(&engine, "cart", Data::new());
    let missing = missing_sorted(&response, "out");
    assert_eq!(
        missing.iter().filter(|k| *k == "extra").count(),
        1,
        "extra once: {missing:?}"
    );
    assert!(
        missing.contains(&"item.score".to_string()),
        "expected item.score in {missing:?}"
    );
}

#[test]
fn wire_to_rule_is_not_input_check_evaluates() {
    let engine = document::load_ok(format!(
        "{ITEM}
spec cart
uses item
  -> with bonus: computed
  -> with score: 10
  -> with ath: 0
rule computed:
  5
rule check:
  item.beat_ath
"
    ));
    let response = engine
        .evaluate("cart", "2026-10-05", "2026-10-05", lemma_engine::data! {})
        .expect("evaluate");
    assert!(
        response["check"].open().is_empty(),
        "{:?}",
        response["check"]
    );
    assert!(matches!(
        response["check"].value(),
        Some(lemma_engine::Value::Boolean(true))
    ));
}

#[test]
fn sealed_literal_uses_key_absent_from_show_data() {
    let code = r#"
spec inner
data v: number

spec outer
uses i: inner
  -> with v: 42
rule r: i.v
"#;
    let mut engine = Engine::new();
    engine.load(code).unwrap();

    let plan = engine.plan("outer").unwrap();
    assert!(plan
        .show("2026")
        .unwrap()
        .declaration
        .data
        .iter()
        .all(|d| d.reference.to_string() != "i.v"));
    assert!(!plan.evaluate("2026", "2026", Data::new()).unwrap()["r"]
        .open()
        .contains("i.v"));
}

#[test]
fn evaluate_cannot_override_wired_uses_slot() {
    let code = r#"
spec inner
data a: number -> suggest 1
data b: number

spec outer
uses i: inner
  -> with a: i.b
data input: number
rule r: i.a + input
"#;
    let mut engine = Engine::new();
    engine.load(code).unwrap();

    let response = evaluate(&engine, "outer", Data::new());
    let mut missing = present_paths(&response, "r");
    missing.sort();
    assert_eq!(
        missing,
        vec!["i.b".to_string(), "input".to_string()],
        "open inputs are wire target and local data, not sealed i.a"
    );
    let plan = engine.plan("outer").unwrap();
    assert!(plan
        .show("2026")
        .unwrap()
        .declaration
        .data
        .iter()
        .all(|d| d.reference.to_string() != "i.a"));
    assert!(!plan.evaluate("2026", "2026", Data::new()).unwrap()["r"]
        .open()
        .contains("i.a"));
}

#[test]
fn sending_sealed_uses_literal_is_request_error_not_override() {
    let code = r#"
spec a
data x: number
  -> minimum 4

spec b
uses a
  -> with x: 6

spec c
uses b
rule z: b.a.x
"#;
    let mut engine = Engine::new();
    engine.load(code).expect("load");

    let mut data = Data::new();
    data.insert("b.a.x", 8);
    let err = engine
        .evaluate("c", "2026", "2026", data)
        .err()
        .expect("sealed uses key is a request error");
    assert_eq!(err.to_string(), "The request could not be processed.");
}

#[test]
fn wire_to_rule_slot_cannot_be_supplied() {
    let code = r#"
spec source_spec
data x: number
rule computed: x * 2

spec inner
data slot: number

spec outer
uses src: source_spec
uses i: inner
  -> with slot: src.computed
rule r: i.slot
"#;
    let mut engine = Engine::new();
    engine.load(code).expect("loads");
    let mut data = Data::new();
    data.insert("i.slot", 10);

    let err = engine
        .evaluate("outer", "2026", "2026", data)
        .err()
        .expect("sealed uses wire is a request error");
    assert_eq!(err.to_string(), "The request could not be processed.");
}

#[test]
fn rule_bound_import_slot_ignores_runtime_override_as_request_error() {
    let code = r#"
spec inner
data slot: number -> maximum 100

spec outer
rule big: 150
uses i: inner
  -> with slot: big
rule direct_read: i.slot
"#;
    let mut engine = Engine::new();
    engine.load(code).expect("plan");

    let mut data = Data::new();
    data.insert("i.slot", 50);
    let err = engine
        .evaluate("outer", "2026", "2026", data)
        .err()
        .expect("sealed uses key is a request error");
    assert_eq!(err.to_string(), "The request could not be processed.");
}

#[test]
fn rule_bound_import_slot_without_override_uses_wire() {
    let code = r#"
spec inner
data slot: number

spec outer
rule big: 42
uses i: inner
  -> with slot: big
rule direct_read: i.slot
"#;
    let result = document::load_ok(code)
        .evaluate("outer", "2026-10-05", "2026-10-05", lemma_engine::data! {})
        .expect("evaluate");
    assert_eq!(result["direct_read"], 42);
}

// --- no uses x list ---

#[test]
fn uses_items_item_list_is_error() {
    let err = document::load_err(format!(
        "{ITEM}
spec cart
uses items: item list
"
    ));
    assert_eq!(&err, "source-1.lemma:13:18: `uses items: item list` is not valid; `uses` imports one sealed item Write `uses items: item` for one item, or `data items: item list` for a caller-owned list, or a list-valued rule for a sealed catalog");
}

#[test]
fn uses_items_item_list_with_rows_is_error() {
    let err = document::load_err(format!(
        "{ITEM}
spec cart
uses items: item list
  -> add name: \"Ben\", score: 1500, bonus: 50, ath: 1200
"
    ));
    assert_eq!(&err, "source-1.lemma:13:18: `uses items: item list` is not valid; `uses` imports one sealed item Write `uses items: item` for one item, or `data items: item list` for a caller-owned list, or a list-valued rule for a sealed catalog");
}

#[test]
fn sealed_list_is_a_rule_not_uses_list() {
    let engine = document::load_ok(format!(
        "{ITEM}
spec cart
uses item
rule items:
  item list
    -> add name: \"Ben\", score: 1500, bonus: 50, ath: 1200
rule winners:
  items -> where beat_ath -> count
"
    ));
    let response = engine
        .evaluate("cart", "2026-10-05", "2026-10-05", lemma_engine::data! {})
        .expect("evaluate");
    assert!(
        response["winners"].open().is_empty(),
        "{:?}",
        response["winners"]
    );
    assert_eq!(response["winners"], 1);
}

// --- data instance lists ---

#[test]
fn data_items_caller_rows_ask_per_row_fields() {
    let engine = load_ok(format!(
        "{ITEM}
spec cart
uses item
data items: item list
rule winners:
  items -> where beat_ath
"
    ));
    let response = evaluate(
        &engine,
        "cart",
        data([(
            "items",
            InputValue::Rows(vec![data([
                ("name", InputValue::Text("Ben".into())),
                ("score", InputValue::Integer(1500)),
            ])]),
        )]),
    );
    assert_eq!(
        missing_sorted(&response, "winners"),
        vec!["items.1.ath".to_string(), "items.1.bonus".to_string()]
    );
}

#[test]
fn per_row_key_fills_unbound_field() {
    let engine = document::load_ok(format!(
        "{ITEM}
spec cart
uses item
data items: item list
  -> add name: \"Ben\", score: 1500, ath: 0
rule winners:
  items -> where beat_ath -> count
"
    ));
    let response = engine
        .evaluate(
            "cart",
            "2026-10-05",
            "2026-10-05",
            lemma_engine::data! {"items.1.bonus":50},
        )
        .expect("evaluate");
    assert!(
        response["winners"].open().is_empty(),
        "{:?}",
        response["winners"]
    );
    assert_eq!(response["winners"], 1);
}

#[test]
fn dotted_and_whole_list_same_request_is_error() {
    let engine = load_ok(format!(
        "{ITEM}
spec cart
uses item
  -> with ath: 0
data items: item list
  -> add name: \"Ben\", score: 1500
rule winners:
  items -> where beat_ath -> count
"
    ));
    let err = evaluate_err(
        &engine,
        "cart",
        data([
            (
                "items",
                InputValue::Rows(vec![data([
                    ("name", InputValue::Text("Ben".into())),
                    ("score", InputValue::Integer(1500)),
                    ("bonus", InputValue::Integer(50)),
                ])]),
            ),
            ("items.1.bonus", InputValue::Integer(50)),
        ]),
    );
    assert_eq!(err.to_string(), "Duplicate input key at index 4.");
}

#[test]
fn dotted_row_out_of_range_is_error() {
    let engine = crate::document::load_ok(format!(
        "{ITEM}
spec cart
uses item
  -> with ath: 0
data items: item list
  -> add name: \"Ben\", score: 1500
rule winners:
  items -> where beat_ath -> count
"
    ));
    let err = engine
        .evaluate(
            "cart",
            "2026-10-05",
            "2026-10-05",
            lemma_engine::data! {"items.9.bonus": 50},
        )
        .err()
        .expect("expected input error");
    assert_eq!(
        err.to_string(),
        "The request has no row 'items.9'. Supply the list with all of its rows."
    );
}

#[test]
fn dotted_sealed_field_is_error() {
    let source = |row: &str| {
        format!(
            "{ITEM}
spec cart
uses item
  -> with ath: 1200
data items: item list
  -> add {row}
rule winners:
  items -> where beat_ath -> count
"
        )
    };
    let engine = load_ok(source("name: \"Ben\", score: 1500, bonus: 50"));
    let err = evaluate_err(&engine, "cart", data([("items.1.ath", 1.into())]));
    assert_eq!(err.to_string(), "Unknown input path 'items.1.ath'.");
    assert_eq!(
        load_planning_err(&source("name: \"Ben\", score: 1500, bonus: 50, ath: 1200")),
        "source-1.lemma:257..266: expected an open row field ath"
    );
}

#[test]
fn uses_template_applies_to_data_rows_ath_sealed() {
    let engine = load_ok(format!(
        "{ITEM}
spec cart
uses item
  -> with ath: 1200
data items: item list
rule winners:
  items -> where beat_ath
"
    ));
    let response = evaluate(
        &engine,
        "cart",
        data([(
            "items",
            InputValue::Rows(vec![data([
                ("name", InputValue::Text("Ben".into())),
                ("score", InputValue::Integer(1500)),
            ])]),
        )]),
    );
    assert_eq!(
        missing_sorted(&response, "winners"),
        vec!["items.1.bonus".to_string()]
    );
    let with_ath = evaluate_err(
        &engine,
        "cart",
        data([(
            "items",
            InputValue::Rows(vec![data([
                ("name", InputValue::Text("Ben".into())),
                ("score", InputValue::Integer(1500)),
                ("ath", InputValue::Integer(1)),
            ])]),
        )]),
    );
    assert_eq!(with_ath.to_string(), "Unknown input path 'items.1.ath'.");
}

#[test]
fn data_list_default_rows_still_replaceable() {
    let engine = load_ok(format!(
        "{ITEM}
spec cart
uses item
  -> with ath: 1200
data items: item list
  -> add name: \"Ben\", score: 1500
rule winners:
  items -> where beat_ath
rule n:
  winners -> count
"
    ));
    let response = evaluate(&engine, "cart", Data::new());
    assert_eq!(
        missing_sorted(&response, "winners"),
        vec!["items.1.bonus".to_string()]
    );
    let cleared = evaluate(&engine, "cart", data([("items", InputValue::Rows(vec![]))]));
    assert_eq!(value(&cleared, "n"), "0");
}

#[test]
fn two_data_lists_ask_separate_row_keys() {
    let engine = load_ok(format!(
        "{ITEM}
spec cart
uses item
  -> with ath: 1200
data low: item list
  -> add name: \"Ben\", score: 1500
data high: item list
  -> add name: \"Ben\", score: 1600
rule winners:
  (low -> any beat_ath) and (high -> all beat_ath)
"
    ));
    let response = evaluate(&engine, "cart", Data::new());
    assert_eq!(
        missing_sorted(&response, "winners"),
        vec!["high.1.bonus".to_string(), "low.1.bonus".to_string()]
    );
}

#[test]
fn key_on_data_instance_list_plans() {
    let engine = document::load_ok(format!(
        "{ITEM}
spec cart
uses item
data items: item list
  -> key name
  -> add name: \"Ben\", score: 1500, bonus: 50, ath: 0
rule picked:
  (items -> find \"Ben\").score
"
    ));
    assert_eq!(
        engine
            .evaluate("cart", "2026-10-05", "2026-10-05", lemma_engine::data! {})
            .expect("evaluate")["picked"],
        1500
    );
}

// --- rule builds lists ---

#[test]
fn rule_built_winners_asks_nothing_when_row_complete() {
    let engine = document::load_ok(format!(
        "{ITEM}
spec cart
uses item
rule winners:
  item list
    -> add name: \"Ben\", score: 1500, bonus: 50, ath: 1200
    -> where beat_ath
    -> count
"
    ));
    let response = engine
        .evaluate("cart", "2026-10-05", "2026-10-05", lemma_engine::data! {})
        .expect("evaluate");
    assert!(
        response["winners"].open().is_empty(),
        "{:?}",
        response["winners"]
    );
    assert_eq!(response["winners"], 1);
}

#[test]
fn rule_built_row_must_close_bonus() {
    let err = document::load_planning_err(&format!(
        "{ITEM}
spec cart
uses item
rule winners:
  item list
    -> add name: \"Ben\", score: 1500, ath: 1200
    -> where beat_ath
"
    ));
    assert_eq!(
        &err,
        "source-1.lemma:185..241: winners row 1 leaves bonus open"
    );
}

#[test]
fn unused_field_may_be_omitted_on_rule_built_row() {
    let engine = document::load_ok(format!(
        "{ITEM}
spec cart
uses item
rule average:
  item list
    -> add score: 5
    -> avg score
"
    ));
    let response = evaluate(&engine, "cart", Data::new());
    assert_eq!(response["average"], 5);
    assert!(response["average"].open().paths().is_empty());
}

#[test]
fn downstream_reader_does_not_reopen_built() {
    let engine = document::load_ok(format!(
        "{ITEM}
spec cart
uses item
rule built:
  item list -> add score: 5, bonus: 2
rule later:
  built -> avg scaled
"
    ));
    let response = evaluate(&engine, "cart", Data::new());
    assert_eq!(response["later"], 10);
    assert!(response["later"].open().paths().is_empty());
}

#[test]
fn rule_built_rows_take_what_the_uses_writes() {
    let error = document::load_planning_err(&format!(
        "{ITEM}
spec cart
uses item
  -> with bonus: 2
rule built:
  item list -> add score: 5, bonus: 3
rule later:
  built -> avg scaled
"
    ));
    assert!(error.contains("a value is filled once"), "{error}");
    let engine = document::load_ok(format!(
        "{ITEM}
spec cart
uses item
  -> with bonus: 2
rule built:
  item list -> add score: 5
rule later:
  built -> avg scaled
"
    ));
    assert_eq!(evaluate(&engine, "cart", Data::new())["later"], 10);
}

#[test]
fn full_row_also_plans() {
    let engine = document::load_ok(format!(
        "{ITEM}
spec cart
uses item
rule average_full:
  item list
    -> add score: 5, bonus: 2, ath: 0, name: \"x\"
    -> avg score
"
    ));
    let response = engine
        .evaluate("cart", "2026-10-05", "2026-10-05", lemma_engine::data! {})
        .expect("evaluate");
    assert!(
        response["average_full"].open().is_empty(),
        "{:?}",
        response["average_full"]
    );
    assert_eq!(response["average_full"], 5);
}

#[test]
fn unless_arms_are_expressions_flag_is_only_input() {
    let engine = document::load_ok(format!(
        "{ITEM}
spec cart
uses item
data flag: boolean
rule total:
  item list -> add score: 1500, bonus: 50, ath: 1200 -> any beat_ath
  unless flag then
    item list -> add score: 300, bonus: 10, ath: 1200 -> any beat_ath
"
    ));
    let response = evaluate(&engine, "cart", Data::new());
    assert_eq!(missing_sorted(&response, "total"), ["flag"]);
    for flag in [true, false] {
        assert_eq!(
            evaluate(&engine, "cart", lemma_engine::data! {"flag":flag})["total"].format(),
            Some(if flag { "false" } else { "true" })
        );
    }
}

#[test]
fn house_omits_bonus_asks_item_bonus_not_menu_row() {
    let err = document::load_planning_err(&format!(
        "{ITEM}
spec cart
uses item
data extras: item list
rule menu:
  item list
    -> add name: \"House\", score: 100, ath: 1200
    -> add extras
rule winners:
  menu -> where beat_ath
"
    ));
    assert_eq!(
        &err,
        "source-1.lemma:205..262: menu row 1 leaves bonus open"
    );
}

#[test]
fn two_item_lists_in_one_rule_both_finished() {
    let code = format!(
        "{ITEM}
spec cart
uses item
rule winners:
  (item list -> add score: 1500, bonus: 50, ath: 1200 -> any beat_ath)
  and
  (item list -> add score: 1600, bonus: 10, ath: 1200 -> all beat_ath)
"
    );
    let partial = document::load_ok(&code);
    assert_eq!(
        evaluate(&partial, "cart", Data::new())["winners"].format(),
        Some("true")
    );
    let engine = document::load_ok(
        code.replace("with score: 1500", "with name: \"Ada\", score: 1500")
            .replace("with score: 1600", "with name: \"Grace\", score: 1600"),
    );
    let response = engine
        .evaluate("cart", "2026-10-05", "2026-10-05", lemma_engine::data! {})
        .expect("evaluate");
    assert!(
        response["winners"].open().is_empty(),
        "{:?}",
        response["winners"]
    );
    assert!(matches!(
        response["winners"].value(),
        Some(lemma_engine::Value::Boolean(true))
    ));
}

#[test]
fn two_item_lists_first_row_must_be_closed() {
    let code = format!(
        "{ITEM}
spec cart
uses item
rule winners:
  (item list -> add score: 1500, ath: 1200 -> any beat_ath)
  and
  (item list -> add score: 1600, bonus: 10, ath: 1200 -> all beat_ath)
"
    );
    let error = document::plan_all(&mut Engine::new(), &code).unwrap_err();
    let lemma_engine::Error::Source(issue) = error else {
        panic!("{error}")
    };
    let at = issue.source.unwrap();
    let message = issue.message;
    assert_eq!(message, "winners row 1 leaves bonus open");
    assert_eq!(
        code[at.start..at.end].split_whitespace().next(),
        Some("item")
    );
}

#[test]
fn local_data_does_not_bind_to_local_rule_menu_drink() {
    let err = document::load_err(
        r#"
spec menu_item
data drink: text
  -> options "espresso", "latte"
data price: number

spec coffee_order
uses menu_item
rule menu:
  menu_item list
    -> key drink
    -> add drink: "espresso", price: 2.50
    -> add drink: "latte",    price: 3.50
data ordered: menu.drink
rule selected_drink:
  menu -> find ordered
"#,
    );
    assert_eq!(
        &err,
        "source-1.lemma:248..272: 'menu' is not a `uses` import alias"
    );
}

#[test]
fn type_position_uses_imported_spec_field() {
    let engine = crate::document::load_ok(
        r#"
spec menu_item
data drink: text
  -> options "espresso", "latte"
data price: number

spec coffee_order
uses menu_item
rule menu:
  menu_item list
    -> key drink
    -> add drink: "espresso", price: 2.50
    -> add drink: "latte",    price: 3.50
data ordered: menu_item.drink
rule selected_drink:
  (menu -> find ordered).drink
"#,
    );
    assert!(
        matches!(engine.evaluate("coffee_order","2026-10-05","2026-10-05",lemma_engine::data!{"ordered": "espresso"}).expect("evaluate")["selected_drink"].value(), Some(lemma_engine::Value::Text(s)) if s == "espresso")
    );
}

#[test]
fn type_position_through_data_list_alias_plans() {
    let engine = load_ok(
        r#"
spec menu_item
data drink: text
  -> options "espresso", "latte"
data price: number

spec coffee_order
uses menu_item
data menu: menu_item list
  -> key drink
data ordered: menu.drink
rule selected_drink:
  (menu -> find ordered).drink
"#,
    );
    assert_eq!(
        value(
            &evaluate(
                &engine,
                "coffee_order",
                data([
                    (
                        "menu",
                        InputValue::Rows(vec![
                            data([
                                ("drink", InputValue::Text("espresso".into())),
                                ("price", InputValue::Decimal("2.50".parse().unwrap()))
                            ]),
                            data([
                                ("drink", InputValue::Text("latte".into())),
                                ("price", InputValue::Decimal("3.50".parse().unwrap()))
                            ]),
                        ]),
                    ),
                    ("ordered", InputValue::Text("latte".into())),
                ])
            ),
            "selected_drink"
        ),
        "latte"
    );
}

#[test]
fn key_on_rule_built_list() {
    let engine = document::load_ok(
        r#"
spec rate
data band: number range
data price: number

spec shipping
uses rate
rule rates:
  rate list
    -> key band
    -> add band: 0...2, price: 5
    -> add band: 2...10, price: 7
rule cost:
  (rates -> find 1).price
"#,
    );
    assert_eq!(
        engine
            .evaluate(
                "shipping",
                "2026-10-05",
                "2026-10-05",
                lemma_engine::data! {}
            )
            .expect("evaluate")["cost"],
        5
    );
}

// --- extend and merge ---

#[test]
fn append_caller_rows_to_constructed_list() {
    let engine = load_ok(format!(
        "{ITEM}
spec cart
uses item
data extras: item list
rule menu:
  item list
    -> add name: \"House\", score: 100, bonus: 0, ath: 1200
    -> add extras
rule winners:
  menu -> where beat_ath
rule n:
  menu -> count
"
    ));
    let empty = evaluate(
        &engine,
        "cart",
        data([("extras", InputValue::Rows(vec![]))]),
    );
    assert_eq!(value(&empty, "n"), "1");
    let response = evaluate(
        &engine,
        "cart",
        data([(
            "extras",
            InputValue::Rows(vec![data([
                ("name", InputValue::Text("Guest".into())),
                ("score", InputValue::Integer(1500)),
            ])]),
        )]),
    );
    assert_eq!(
        missing_sorted(&response, "winners"),
        vec!["extras.1.ath".to_string(), "extras.1.bonus".to_string()]
    );
}

#[test]
fn join_two_list_valued_rules() {
    let engine = document::load_ok(format!(
        "{ITEM}
spec cart
uses item
  -> with ath: 1200
rule house:
  item list -> add score: 100, bonus: 0
rule guests:
  item list -> add score: 1500, bonus: 50
rule menu:
  house -> add guests
rule n:
  menu -> count
"
    ));
    let response = evaluate(&engine, "cart", Data::new());
    assert_eq!(response["n"], 2);
    assert!(response["n"].open().paths().is_empty());
}

#[test]
fn join_two_data_lists() {
    let engine = load_ok(format!(
        "{ITEM}
spec cart
uses item
data low: item list
data high: item list
rule joined:
  low -> add high
rule n:
  joined -> count
"
    ));
    let response = evaluate(
        &engine,
        "cart",
        data([
            (
                "low",
                InputValue::Rows(vec![data([
                    ("score", InputValue::Integer(1)),
                    ("bonus", InputValue::Integer(0)),
                    ("ath", InputValue::Integer(0)),
                ])]),
            ),
            (
                "high",
                InputValue::Rows(vec![data([
                    ("score", InputValue::Integer(2)),
                    ("bonus", InputValue::Integer(0)),
                    ("ath", InputValue::Integer(0)),
                ])]),
            ),
        ]),
    );
    assert_eq!(value(&response, "n"), "2");
}

#[test]
fn named_instances_as_rows() {
    let engine = document::load_ok(format!(
        "{ITEM}
spec cart
uses item
uses ada: item
  -> with name: \"Ada\", score: 1500, bonus: 50, ath: 0
uses grace: item
  -> with name: \"Grace\", score: 1600, bonus: 10, ath: 0
rule staff:
  item list -> add ada, grace
rule total:
  staff -> sum score
"
    ));
    assert_eq!(
        engine
            .evaluate("cart", "2026-10-05", "2026-10-05", lemma_engine::data! {})
            .expect("evaluate")["total"],
        3100
    );
}

#[test]
fn named_instance_open_bonus_asks_source_bonus() {
    let engine = load_ok(format!(
        "{ITEM}
spec cart
uses item
uses ada: item
  -> with name: \"Ada\", score: 1500, ath: 0
uses grace: item
  -> with name: \"Grace\", score: 1600, bonus: 10, ath: 0
rule staff:
  item list -> add ada, grace
rule total:
  staff -> sum scaled
"
    ));
    let response = evaluate(&engine, "cart", Data::new());
    assert_eq!(
        missing_sorted(&response, "total"),
        vec!["ada.bonus".to_string()]
    );
}

#[test]
fn uses_wire_list_slot_from_list_valued_rule() {
    let engine = document::load_ok(
        r#"
spec row
data n: number

spec catalog
uses row
rule rows: row list -> add n: 5

spec consumer
uses row
data rows: row list
rule total: rows -> sum n

spec root
uses catalog
uses c: consumer
  -> with rows: catalog.rows
rule out: c.total
"#,
    );
    assert_eq!(
        engine
            .evaluate("root", "2026-10-05", "2026-10-05", lemma_engine::data! {})
            .expect("evaluate")["out"],
        5
    );
}

#[test]
fn uses_wire_list_slot_from_sealed_data_list() {
    let engine = document::load_ok(
        r#"
spec item
data target: number

spec box
uses item
data items: item list

spec consumer
uses item
data items: item list
rule total: items -> sum target

spec root
uses i1: item
  -> with target: 7
uses holder: box
  -> with items: i1
uses c: consumer
  -> with items: holder.items
rule out: c.total
"#,
    );
    assert_eq!(
        engine
            .evaluate("root", "2026-10-05", "2026-10-05", lemma_engine::data! {})
            .expect("evaluate")["out"],
        7
    );
}

#[test]
fn uses_wire_list_slot_wrong_row_spec_is_planning_error() {
    let err = document::load_planning_err(
        r#"
spec line
data qty: number
spec other
data name: text
spec order
uses line
data lines: line list
spec catalog
uses other
data rows: other list
  -> add name: "x"
spec wrapper
uses catalog
uses o: order
  -> with lines: catalog.rows
"#,
    );
    assert_eq!(
        &err,
        "source-1.lemma:208..232: The row spec or key does not match the receiving list."
    );
}

#[test]
fn uses_wire_list_slot_rejects_evaluate_data() {
    let engine = crate::document::load_ok(
        r#"
spec row
data n: number

spec catalog
uses row
rule rows: row list -> add n: 5

spec consumer
uses row
data rows: row list
rule total: rows -> sum n

spec root
uses catalog
uses c: consumer
  -> with rows: catalog.rows
rule out: c.total
"#,
    );
    let err = engine
        .evaluate(
            "root",
            "2026-10-05",
            "2026-10-05",
            lemma_engine::data! {"c.rows": [{"n": 1}]},
        )
        .err()
        .expect("expected input error");
    assert_eq!(err.to_string(), "The request could not be processed.");
}

#[test]
fn uses_wire_list_slot_mixed_alias_and_reference_is_planning_error() {
    let err = document::load_planning_err(
        r#"
spec item
data target: number

spec box
uses item
data items: item list

spec root
uses i1: item
  -> with target: 1
uses holder: box
  -> with items: i1
uses c: box
  -> with items: i1, holder.items
"#,
    );
    assert_eq!(
        &err,
        "source-1.lemma:172..200: expected one list or a sequence of named uses"
    );
}

#[test]
fn uses_wire_list_slot_scalar_target_is_planning_error() {
    let err = document::load_planning_err(
        r#"
spec item
data target: number

spec box
uses item
data items: item list

spec root
uses src: item
  -> with target: 9
uses c: box
  -> with items: src.target
"#,
    );
    assert_eq!(
        &err,
        "source-1.lemma:136..158: expected a list or named use"
    );
}

#[test]
fn uses_wire_list_slot_cycle_is_planning_error() {
    let err = document::load_planning_err(
        r#"
spec item
data target: number

spec box
uses item
data items: item list

spec root
uses a: box
  -> with items: b.items
uses b: box
  -> with items: a.items
rule out: a.items -> count
"#,
    );
    assert_eq!(
        &err,
        "source-1.lemma:101..120: Circular dependency\nsource-1.lemma:138..157: Related dependency"
    );
}

#[test]
fn uses_wire_list_slot_open_data_list_asks_row_fields() {
    // `data extras: item list` with no rows is empty, never missing data.
    // Wire copies that list; evaluate data can replace the whole list.
    let engine = load_ok(
        r#"
spec item
data target: number

spec box
uses item
data items: item list
rule total: items -> sum target

spec root
uses item
uses c: box
  -> with items: extras
data extras: item list
rule out: c.total
"#,
    );
    let empty = evaluate(&engine, "root", Data::new());
    assert!(
        empty["out"].open().is_empty(),
        "list without rows is empty, not missing: {:?}",
        present_paths(&empty, "out")
    );
    assert_eq!(value(&empty, "out"), "0");
    let response = evaluate(
        &engine,
        "root",
        data([(
            "extras",
            InputValue::Rows(vec![data([("target", InputValue::Integer(3))])]),
        )]),
    );
    assert_eq!(value(&response, "out"), "3");
}

#[test]
fn uses_wire_list_slot_empty_list_rule_sums_zero() {
    let engine = document::load_ok(
        r#"
spec item
data target: number

spec catalog
uses item
rule rows: item list

spec consumer
uses item
data items: item list
rule total: items -> sum target

spec root
uses catalog
uses c: consumer
  -> with items: catalog.rows
rule out: c.total
"#,
    );
    assert_eq!(
        engine
            .evaluate("root", "2026-10-05", "2026-10-05", lemma_engine::data! {})
            .expect("evaluate")["out"],
        0
    );
}

#[test]
fn uses_wire_list_slot_multi_row_list_rule() {
    let engine = document::load_ok(
        r#"
spec row
data n: number

spec catalog
uses row
rule rows:
  row list
  -> add n: 2
  -> add n: 3

spec consumer
uses row
data rows: row list
rule total: rows -> sum n

spec root
uses catalog
uses c: consumer
  -> with rows: catalog.rows
rule out: c.total
"#,
    );
    assert_eq!(
        engine
            .evaluate("root", "2026-10-05", "2026-10-05", lemma_engine::data! {})
            .expect("evaluate")["out"],
        5
    );
}

#[test]
fn uses_wire_list_slot_chained_deferred_wires() {
    let engine = document::load_ok(
        r#"
spec item
data target: number

spec box
uses item
data items: item list
rule total: items -> sum target

spec root
uses i1: item
  -> with target: 7
uses holder: box
  -> with items: i1
uses mid: box
  -> with items: holder.items
uses c: box
  -> with items: mid.items
rule out: c.total
"#,
    );
    assert_eq!(
        engine
            .evaluate("root", "2026-10-05", "2026-10-05", lemma_engine::data! {})
            .expect("evaluate")["out"],
        7
    );
}

#[test]
fn uses_wire_list_slot_explain_evaluates() {
    let engine = document::load_ok(
        r#"
spec item
data target: number

spec box
uses item
data items: item list
rule total: items -> sum target

spec root
uses i1: item
  -> with target: 7
uses holder: box
  -> with items: i1
uses c: box
  -> with items: holder.items
rule out: c.total
"#,
    );
    let answer = engine
        .evaluate("root", "2026", "2026", lemma_engine::data! {})
        .expect("evaluate");
    assert_eq!(answer["out"].format(), Some("7"));
    assert_eq!(answer["out"].explain().root().unwrap().format(), Some("7"));
}

#[test]
fn catalog_row_keeps_omitted_list_defaults() {
    let engine = load_ok(
        r#"
spec radio
data band: text
data countries: text list
data services: text list
  -> add "voice", "sms"
rule country_count: countries -> count
rule service_count: services -> count

spec catalog
uses radio
rule radios:
  radio list
  -> key band
  -> add band: "B20"
rule countries_served: radios -> sum country_count
rule services_available: radios -> sum service_count
"#,
    );
    let answer = evaluate(&engine, "catalog", lemma_engine::data! {});
    assert_eq!(answer["countries_served"], 0);
    assert_eq!(answer["services_available"], 2);
}

#[test]
fn catalog_row_using_units_frequency_does_not_require_the_clock() {
    let engine = load_ok(
        r#"
spec radio
uses lemma units
data band: text
data bandwidth: units.frequency
  -> unit megahertz: 1000000 hertz

spec catalog
uses radio
rule radios:
  radio list
  -> key band
  -> add band: "B20", bandwidth: 20 megahertz
rule total_bandwidth: radios -> sum bandwidth
"#,
    );
    let answer = evaluate(&engine, "catalog", lemma_engine::data! {});
    assert_eq!(value(&answer, "total_bandwidth"), "20000000 hertz");
}

#[test]
fn catalog_rows_read_one_book_input() {
    let engine = load_ok(
        r#"
spec policy
data rate: number
spec employee
uses global policy
data salary: number
rule tax: salary * policy.rate
spec payroll
uses employee
rule staff:
  employee list
  -> add salary: 3000
  -> add salary: 5000
rule total: staff -> sum tax
"#,
    );
    let missing = evaluate(&engine, "payroll", lemma_engine::data! {});
    assert_eq!(missing_sorted(&missing, "total"), ["policy.rate"]);
    let answer = evaluate(
        &engine,
        "payroll",
        lemma_engine::data! {"policy.rate": rust_decimal::Decimal::new(25, 2)},
    );
    assert_eq!(answer["total"], 2000);
}

#[test]
fn catalog_row_checks_required_fields_inside_list_defaults() {
    assert_open_rule_row(
        r#"
spec service
data name: text
data price: number
spec subscription
uses service
data plan: text
data services: service list
  -> add name: "voice"
spec catalog
uses subscription
rule plans:
  subscription list
  -> add plan: "prepaid"
"#,
        "plans",
        "price",
    );
}

// `box` holds a list inside an import and a list of its own spec.
const BOX: &str = r#"
spec item
data price: number
rule cost: price * 2

spec layer
uses item
data items: item list
rule total: items -> sum items.cost

spec box
uses layer
data fee: number
data boxes: box list
rule total: layer.total + fee + (boxes -> sum boxes.total)
"#;

#[test]
fn list_inside_an_import_takes_a_use_bound_to_a_rule() {
    let engine = load_ok(format!(
        "{BOX}
spec template
uses inner: box
  -> with fee: 0

spec root
uses i: item
  -> with price: amount
uses direct: box
  -> with fee: 1
  -> with layer.items: i, i
uses t: template
  -> with inner.layer.items: i
rule amount: 3
rule one_level: direct.total
rule two_levels: t.inner.total
"
    ));
    let response = evaluate(&engine, "root", Data::new());
    assert_eq!(value(&response, "one_level"), "13");
    assert_eq!(value(&response, "two_levels"), "6");
}

#[test]
fn row_copy_keeps_a_list_bound_inside_an_import() {
    // The second source leaves its nested list unbound, so it is empty.
    let engine = load_ok(format!(
        "{BOX}
spec crate
uses box
data boxes: box list
rule total: boxes -> sum boxes.total

spec root
uses i: item
  -> with price: amount
uses filled: box
  -> with fee: 1
  -> with layer.items: i
uses empty: box
  -> with fee: 10
uses c: crate
  -> with boxes: filled, empty
uses nested: box
  -> with fee: 100
  -> with boxes: filled, empty
rule amount: 3
rule other_spec: c.total
rule own_spec: nested.total
"
    ));
    let response = evaluate(&engine, "root", Data::new());
    assert_eq!(value(&response, "other_spec"), "17");
    assert_eq!(value(&response, "own_spec"), "117");
}

#[test]
fn row_copy_keeps_a_self_list_bound_through_a_template() {
    let engine = load_ok(format!(
        "{BOX}
spec template
uses inner: box
  -> with fee: 0
uses outer: box
  -> with fee: 0
  -> with boxes: inner

spec root
uses i: item
  -> with price: 3
uses own: box
  -> with fee: 1
  -> with layer.items: i
uses plain: box
  -> with fee: 5
uses t: template
  -> with inner.boxes: own
uses p: template
  -> with inner.boxes: plain
rule source: own.total
rule inner: t.inner.total
rule outer: t.outer.total
rule outer_plain: p.outer.total
"
    ));
    let response = evaluate(&engine, "root", Data::new());
    assert_eq!(value(&response, "source"), "7");
    assert_eq!(value(&response, "inner"), "7");
    assert_eq!(value(&response, "outer"), "7");
    assert_eq!(value(&response, "outer_plain"), "5");
}

#[test]
fn row_copy_reads_the_supplied_self_list_of_its_source() {
    let engine = load_ok(
        r#"
spec node
data amount: number
data children: node list
rule total: amount + (children -> sum children.total)

spec root
uses source: node
uses copy: node
  -> with amount: 100
  -> with children: source
rule original: source.total
rule copied: copy.total
"#,
    );
    let leaf = data([("amount", InputValue::Integer(10))]);
    let child = data([
        ("amount", InputValue::Integer(5)),
        ("children", InputValue::Rows(vec![leaf])),
    ]);
    let response = evaluate(
        &engine,
        "root",
        data([
            ("source.amount", InputValue::Integer(1)),
            ("source.children", InputValue::Rows(vec![child])),
        ]),
    );
    assert_eq!(value(&response, "original"), "16");
    assert_eq!(value(&response, "copied"), "116");
}

#[test]
fn rows_copied_from_two_sources_keep_their_own_nested_lists() {
    let engine = load_ok(format!(
        "{BOX}
spec crate
uses box
data boxes: box list
rule total: boxes -> sum boxes.total

spec root
uses i: item
  -> with price: 3
uses open_a: box
uses open_b: box
uses bound: box
  -> with fee: 0
  -> with layer.items: i, i
uses c: crate
  -> with boxes: open_a, bound, open_b
rule total: c.total
"
    ));
    let priced = |price| InputValue::Rows(vec![data([("price", InputValue::Integer(price))])]);
    let child = data([
        ("fee", InputValue::Integer(1000)),
        ("layer.items", InputValue::Rows(Vec::new())),
    ]);
    let response = evaluate(
        &engine,
        "root",
        data([
            ("open_a.fee", InputValue::Integer(1)),
            ("open_a.layer.items", priced(5)),
            ("open_b.fee", InputValue::Integer(100)),
            ("open_b.layer.items", priced(50)),
            ("open_b.boxes", InputValue::Rows(vec![child])),
        ]),
    );
    // 1 + 10, then 12, then 100 + 100 + 1000.
    assert_eq!(value(&response, "total"), "1223");
}

#[test]
fn nested_import_takes_an_instance_and_only_demands_the_inputs_it_reads() {
    for source in ["contract", "selected"] {
        let engine = load_ok(format!(
            "spec charges
data amount: number

spec rates
uses charges
  -> with amount: price
data price: number
data unused: number
rule total: charges.amount

spec shipping
uses rates
rule cost: rates.total

spec sale
uses contract: rates
  -> with price: negotiated
data negotiated: number
rule selected: contract
uses shipping
  -> with rates: {source}
rule total: shipping.cost
"
        ));
        let empty = evaluate(&engine, "sale", Data::new());
        assert_eq!(missing_sorted(&empty, "total"), ["negotiated"]);
        let answer = evaluate(&engine, "sale", lemma_engine::data! {"negotiated":42});
        assert_eq!(value(&answer, "total"), "42");
        assert_eq!(
            answer["total"].explain().root().unwrap().format(),
            Some("42")
        );
        assert!(engine
            .evaluate(
                "sale",
                "2026",
                "2026",
                lemma_engine::data! {"shipping.rates.price":1}
            )
            .is_err());
    }
}

#[test]
fn projected_instance_and_instance_rule_supply_a_single_row() {
    for source in ["template.inner", "template.chosen"] {
        let engine = load_ok(format!(
            "spec part
data price: number

spec package
uses part
data parts: part list
rule count_parts: parts -> count
rule total: parts -> sum price

spec template
uses inner: part
  -> with price: quoted
data quoted: number
rule chosen: inner

spec sale
uses template
uses shipment: package
  -> with parts: {source}
rule count_parts: shipment.count_parts
rule total: shipment.total
"
        ));
        let empty = evaluate(&engine, "sale", Data::new());
        assert_eq!(value(&empty, "count_parts"), "1");
        assert_eq!(missing_sorted(&empty, "total"), ["template.quoted"]);
        let answer = evaluate(&engine, "sale", lemma_engine::data! {"template.quoted":3});
        assert_eq!(value(&answer, "total"), "3");
        assert_eq!(
            answer["total"].explain().root().unwrap().format(),
            Some("3")
        );
    }
}

#[test]
fn matching_fields_do_not_make_two_specs_interchangeable() {
    let source = "spec rates
data price: number
spec fees
data price: number
spec shipping
uses rates
spec sale
uses fees
uses shipping
  -> with rates: fees
";
    assert_eq!(
        load_planning_err(source),
        "source-1.lemma:123..139: rates requires an instance of rates, got fees"
    );
}

#[test]
fn an_instance_rule_keeps_the_selected_binding_in_both_destinations() {
    let source = "spec part
data price: number
spec order
uses part
data parts: part list
rule direct: part.price
rule listed: parts -> sum price
spec sale
data imported: boolean
uses local: part
  -> with price: 4
uses overseas: part
  -> with price: 9
rule selected: local
  unless imported then overseas
uses order
  -> with part: selected
  -> with parts: selected
rule direct: order.direct
rule listed: order.listed
";
    let engine = load_ok(source);
    for (flag, expected) in [(true, "9"), (false, "4")] {
        let answer = evaluate(&engine, "sale", lemma_engine::data! {"imported": flag});
        assert_eq!(value(&answer, "direct"), expected);
        assert_eq!(value(&answer, "listed"), expected);
    }
}

#[test]
fn an_import_transfers_nested_lists_and_keeps_other_instances_independent() {
    let source = "spec part
data price: number
spec order
uses part
data parts: part list
rule total: parts -> sum price
spec invoice
uses order
rule total: order.total
spec sale
uses item: part
  -> with price: 8
uses filled: order
  -> with parts: item
uses invoice
  -> with order: filled
uses separate: invoice
rule copied: invoice.total
rule other: separate.total
";
    let engine = load_ok(source);
    let answer = evaluate(
        &engine,
        "sale",
        lemma_engine::data! {"separate.order.parts":[{"price": 11}]},
    );
    assert_eq!(value(&answer, "copied"), "8");
    assert_eq!(value(&answer, "other"), "11");
}

#[test]
fn an_import_cannot_replace_a_different_effective_version() {
    let source = "spec rates 2025
data price: number
spec rates 2026
data price: number
spec shipping
uses rates 2026
spec sale
uses earlier: rates 2025
uses shipping
  -> with rates: earlier
";
    let error = load_planning_err(source);
    assert_eq!(error, "source-1.lemma:154..173: rates requires an instance of rates effective 2026-01-01T00:00:00Z, got rates effective 2025-01-01T00:00:00Z");
}

#[test]
fn a_whole_instance_cannot_replace_or_complement_sealed_bindings() {
    for field in ["weight", "volume"] {
        let source = format!(
            "spec units
data weight: number
data volume: number

spec logistics
uses units
  -> with weight: 10

spec order
uses u: units
  -> with {field}: 20
uses logistics
  -> with units: u"
        );
        let start = source.rfind("with units: u").unwrap();
        assert_eq!(
            load_planning_err(&source),
            format!(
                "source-1.lemma:{start}..{}: units already has bindings",
                source.len()
            )
        );
    }
}
