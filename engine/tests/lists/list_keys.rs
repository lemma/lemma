//! Field, range, composite, and numbered keys.

use crate::document;

use crate::lists::*;
#[test]
fn duplicate_source_key_is_planning_error() {
    let err = document::load_planning_err(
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
  -> add drink: "espresso", price: 3.00 eur
"#,
    );
    assert_eq!(
        &err,
        "source-1.lemma:193..234: duplicate or overlapping literal key"
    );
}

#[test]
fn sealed_alias_rows_use_their_literal_keys() {
    let engine = document::load_ok(
        r#"
spec item
data name: text
data children: item list
  -> key name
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
    assert_eq!(
        engine
            .evaluate(
                "catalog",
                "2026-10-05",
                "2026-10-05",
                lemma_engine::data! {}
            )
            .expect("evaluate")["child_count"],
        2
    );
}

#[test]
fn find_on_sealed_alias_nested_rows() {
    let engine = crate::document::load_ok(
        r#"
spec item
data name: text
data children: item list
  -> key name
spec catalog
uses root: item
  -> with name: "root", children: left, right
uses left: item
  -> with name: "left"
uses right: item
  -> with name: "right"
rule found: (root.children -> find "right").name
"#,
    );
    assert!(
        matches!(engine.evaluate("catalog","2026-10-05","2026-10-05",lemma_engine::data!{}).expect("evaluate")["found"].value(), Some(lemma_engine::Value::Text(s)) if s == "right")
    );
}

#[test]
fn find_on_filtered_keyed_list() {
    let engine = document::load_ok(
        r#"
spec menu_item
data drink: text
data price: number
spec coffee_order
uses menu_item
data menu: menu_item list
  -> key drink
  -> add drink: "espresso", price: 2
  -> add drink: "latte", price: 4
  -> add drink: "mocha", price: 5
rule found: (menu -> where price > 3 -> find "mocha").price
"#,
    );
    assert_eq!(
        engine
            .evaluate(
                "coffee_order",
                "2026-10-05",
                "2026-10-05",
                lemma_engine::data! {}
            )
            .expect("evaluate")["found"],
        5
    );
}

#[test]
fn rule_key_with_duplicate_keys_vetoes() {
    let engine = load_ok(
        r#"
spec menu_item
data drink: text
data price: number
spec coffee_order
uses menu_item
data menu: menu_item list
  -> add drink: "espresso", price: 2
  -> add drink: "espresso", price: 3
rule keyed_count: menu -> key drink -> count
"#,
    );
    let response = evaluate(&engine, "coffee_order", Data::new());
    assert_requirement(&response, "keyed_count", Requirement::Stated);
}

// A keyed `find` whose key scan stops at a row with a missing key field never
// evaluates the wanted key: the explanation narrates the vetoed scan, not the key.
#[test]
fn keyed_find_stopped_by_a_missing_key_explains_without_the_key() {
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
        let sources = found.violations();
        let [source] = sources.as_slice() else {
            panic!("one missing field")
        };
        assert_eq!(source.path, "items.2.code");
        assert_eq!(source.requirement, lemma_engine::Requirement::Present);
        if explain {
            let graph = found.explain();
            let [cause] = graph.root().unwrap().violations() else {
                panic!("one explained missing field")
            };
            assert_eq!(cause.path, source.path);
            assert_eq!(cause.requirement, source.requirement);
        }
        assert_eq!(
            source.to_string(),
            "Required field 'code' was not provided on row 2 of list 'items'."
        );
    }
}

#[test]
fn find_uses_computed_key() {
    let engine = load_ok(
        r#"
spec item
data code: text
rule key_code: code

spec shop
uses item
data items: item list
  -> add code: "a"
rule found: items -> key key_code -> find "a"
"#,
    );
    let response = evaluate(&engine, "shop", Data::new());
    assert_eq!(value(&response, "found.code"), "a");
}

// Appending a row to a list keyed by a name that is not a data field of the row spec
// reports the `-> key` error; the append's key check reads no default for that name.

fn append_under_bad_key(key: &str) -> String {
    format!(
        r#"
spec tag
data label: text

spec item
uses tag
data name: text
data score: number
rule doubled: score * 2

spec catalog
uses item
data items: item list
rule appended:
  items
  -> key {key}
  -> add name: "Ada", score: 10
"#
    )
}

#[test]
fn append_under_key_that_is_no_member_is_a_planning_error() {
    let message = document::load_planning_err(&append_under_bad_key("absent"));
    assert_eq!(
        &message,
        "source-1.lemma:152..222: unknown key field absent"
    );
}

#[test]
fn append_under_computed_key_reads_only_the_key_dependencies() {
    let engine = document::load_ok(format!(
        "{}\nrule score_found: (appended -> find 20).score",
        append_under_bad_key("doubled")
    ));
    assert_eq!(evaluate(&engine, "catalog", Data::new())["score_found"], 10);
}

#[test]
fn append_under_instance_key_leaves_tag_open() {
    let message = document::load_planning_err(&append_under_bad_key("tag"));
    assert_eq!(
        &message,
        "source-1.lemma:169..219: appended row 1 leaves label open"
    );
}

#[test]
fn spec_instance_as_key_value_is_a_planning_error() {
    let message = document::load_planning_err(
        r#"
spec roaster
data name: text
spec menu_item
data drink: text
data price: number
spec coffee_order
uses menu_item
uses house: roaster
data menu: menu_item list
  -> key drink
rule extended: menu -> add drink: house, price: 2 -> count
"#,
    );
    assert_eq!(
        &message,
        "source-1.lemma:209..214: binding data type mismatch: expected text"
    );
}

#[test]
fn stored_row_reference_type_error_points_at_the_row() {
    let message = document::load_planning_err(
        r#"spec menu_item
data drink: text
data price: number
spec coffee_order
uses menu_item
data base_price: 3
data menu: menu_item list
  -> add drink: "espresso", price: 2
  -> add drink: base_price, price: 4
"#,
    );
    assert_eq!(
        &message,
        "source-1.lemma:171..192: binding data type mismatch: expected text"
    );
}

#[test]
fn find_after_rule_key_reads_keyed_row() {
    let engine = document::load_ok(
        r#"
spec menu_item
data drink: text
data price: number
spec coffee_order
uses menu_item
data menu: menu_item list
  -> add drink: "espresso", price: 2
  -> add drink: "latte", price: 4
rule latte: (menu -> key drink -> find "latte").price
"#,
    );
    assert_eq!(
        engine
            .evaluate(
                "coffee_order",
                "2026-10-05",
                "2026-10-05",
                lemma_engine::data! {}
            )
            .expect("evaluate")["latte"],
        4
    );
}

#[test]
fn find_reads_key_supplied_for_spec_written_row() {
    let engine = load_ok(
        r#"
spec menu_item
data drink: "espresso"
data price: number
spec coffee_order
uses menu_item
data menu: menu_item list
  -> key drink
  -> add price: 2
  -> add drink: "latte", price: 4
rule mocha: (menu -> find "mocha").price
rule espresso: (menu -> find "espresso").price
"#,
    );
    let response = evaluate(
        &engine,
        "coffee_order",
        data([("menu.1.drink", InputValue::Text("mocha".into()))]),
    );
    assert_eq!(value(&response, "mocha"), "2");
    assert_requirement(&response, "espresso", Requirement::Match);
}

#[test]
fn duplicate_sealed_alias_key_is_planning_error() {
    let err = document::load_planning_err(
        r#"
spec item
data name: text
data children: item list
  -> key name
spec catalog
uses root: item
  -> with name: "root", children: left, left
uses left: item
  -> with name: "left"
"#,
    );
    assert_eq!(
        err,
        "source-1.lemma:119..139: duplicate or overlapping literal key"
    );
}

#[test]
fn repeated_alias_is_valid_on_numbered_list() {
    let engine = document::load_ok(
        r#"
spec item
data name: text
data children: item list
spec catalog
uses root: item
  -> with name: "root", children: left, left
uses left: item
  -> with name: "left"
rule child_count: root.children -> count
"#,
    );
    assert_eq!(
        engine
            .evaluate(
                "catalog",
                "2026-10-05",
                "2026-10-05",
                lemma_engine::data! {}
            )
            .expect("evaluate")["child_count"],
        2
    );
}

#[test]
fn default_key_value_counts_as_duplicate() {
    let engine = load_ok(
        r#"
spec menu_item
data drink: text
  -> default "espresso"
data price: measure
  -> unit eur: 1.00
spec coffee_order
uses menu_item
data menu: menu_item list
  -> key drink
  -> add price: 2.50 eur
  -> add drink: "espresso", price: 3.00 eur
"#,
    );
    assert_requirement(
        &evaluate(&engine, "coffee_order", Data::new()),
        "menu",
        Requirement::Stated,
    );
}

#[test]
fn source_rows_need_not_cover_every_option() {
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
data ordered: menu_item.drink
rule selected:
  (menu -> find ordered).price
rule n:
  menu -> count
"#,
    );
    let response = evaluate(
        &engine,
        "coffee_order",
        data([("ordered", InputValue::Text("latte".into()))]),
    );
    assert_eq!(value(&response, "n"), "1");
    assert_requirement(&response, "selected", Requirement::Match);
}

#[test]
fn empty_keyed_list_skips_options_coverage() {
    let engine = document::load_ok(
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
rule n:
  menu -> count
"#,
    );
    assert_eq!(
        engine
            .evaluate(
                "coffee_order",
                "2026-10-05",
                "2026-10-05",
                lemma_engine::data! {}
            )
            .expect("evaluate")["n"],
        0
    );
}

#[test]
fn find_succeeds_when_option_has_a_source_row() {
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
  -> add drink: "latte", price: 3.50 eur
data ordered: menu_item.drink
rule selected:
  (menu -> find ordered).price
"#,
    );
    assert_eq!(
        value(
            &evaluate(
                &engine,
                "coffee_order",
                data([("ordered", InputValue::Text("latte".into()))])
            ),
            "selected"
        ),
        "3.5 eur"
    );
}

#[test]
fn evaluate_data_missing_option_vetoes_only_that_find() {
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
data ordered: menu_item.drink
rule selected:
  (menu -> find ordered).price
rule n:
  menu -> count
"#,
    );
    let response = evaluate(
        &engine,
        "coffee_order",
        data([
            (
                "menu",
                InputValue::Rows(vec![data([
                    ("drink", InputValue::Text("espresso".into())),
                    (
                        "price",
                        InputValue::Amount("2.50".parse().unwrap(), "eur".into()),
                    ),
                ])]),
            ),
            ("ordered", InputValue::Text("latte".into())),
        ]),
    );
    assert_eq!(value(&response, "n"), "1");
    assert_requirement(&response, "selected", Requirement::Match);
}

#[test]
fn open_key_find_missing_vetoes() {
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
data ordered: menu_item.drink
rule selected:
  (menu -> find ordered).price
"#,
    );
    let response = evaluate(
        &engine,
        "coffee_order",
        data([("ordered", InputValue::Text("mocha".into()))]),
    );
    assert_requirement(&response, "selected", Requirement::Match);
}

#[test]
fn range_key_contains_and_converts_units() {
    let engine = load_ok(
        r#"
spec rate
data weight: measure
  -> unit kilogram: 1.00
  -> unit gram: 0.001
data money: measure
  -> unit eur: 1.00
data band: weight range
data price: money
spec parcel
uses rate
data rates: rate list
  -> key band
  -> add band: 0 kilogram...2 kilogram, price: 4.95 eur
  -> add band: 2 kilogram...10 kilogram, price: 6.95 eur
data parcel_weight: rate.weight
rule shipping:
  (rates -> find parcel_weight).price
"#,
    );
    assert_eq!(
        value(
            &evaluate(
                &engine,
                "parcel",
                data([(
                    "parcel_weight",
                    InputValue::Amount(1500.into(), "gram".into())
                )])
            ),
            "shipping"
        ),
        "4.95 eur"
    );
}

#[test]
fn range_key_half_open_upper_bound_goes_to_next_row() {
    let engine = load_ok(
        r#"
spec rate
data weight: measure
  -> unit kilogram: 1.00
data money: measure
  -> unit eur: 1.00
data band: weight range
data price: money
spec parcel
uses rate
data rates: rate list
  -> key band
  -> add band: 0 kilogram...2 kilogram, price: 4.95 eur
  -> add band: 2 kilogram...10 kilogram, price: 6.95 eur
data parcel_weight: rate.weight
rule shipping:
  (rates -> find parcel_weight).price
"#,
    );
    assert_eq!(
        value(
            &evaluate(
                &engine,
                "parcel",
                data([(
                    "parcel_weight",
                    InputValue::Amount(2.into(), "kilogram".into())
                )])
            ),
            "shipping"
        ),
        "6.95 eur"
    );
}

#[test]
fn range_key_overlap_is_planning_error() {
    let err = document::load_planning_err(
        r#"
spec rate
data weight: measure
  -> unit kilogram: 1.00
data money: measure
  -> unit eur: 1.00
data band: weight range
data price: money
spec parcel
uses rate
data rates: rate list
  -> key band
  -> add band: 0 kilogram...3 kilogram, price: 4.95 eur
  -> add band: 2 kilogram...10 kilogram, price: 6.95 eur
"#,
    );
    assert_eq!(
        &err,
        "source-1.lemma:255..309: duplicate or overlapping literal key"
    );
}

#[test]
fn range_key_no_containing_range_vetoes() {
    let engine = load_ok(
        r#"
spec rate
data weight: measure
  -> unit kilogram: 1.00
data money: measure
  -> unit eur: 1.00
data band: weight range
data price: money
spec parcel
uses rate
data rates: rate list
  -> key band
  -> add band: 0 kilogram...2 kilogram, price: 4.95 eur
data parcel_weight: rate.weight
rule shipping:
  (rates -> find parcel_weight).price
"#,
    );
    let response = evaluate(
        &engine,
        "parcel",
        data([(
            "parcel_weight",
            InputValue::Amount(9.into(), "kilogram".into()),
        )]),
    );
    assert_requirement(&response, "shipping", Requirement::Match);
}

#[test]
fn composite_find_wrong_value_count_is_planning_error() {
    let err = document::load_planning_err(
        r#"
spec freight_rate
data weight: measure
  -> unit kilogram: 1.00
data volume: measure
  -> unit liter: 1.00
data band: weight range
data volume_band: volume range
data price: measure
  -> unit eur: 1.00
spec freight
uses freight_rate
data rates: freight_rate list
  -> key band, volume_band
  -> add band: 0 kilogram...5 kilogram, volume_band: 0 liter...2 liter, price: 6.95 eur
data parcel_weight: freight_rate.weight
rule shipping:
  (rates -> find parcel_weight).price
"#,
    );
    assert_eq!(
        &err,
        "source-1.lemma:436..465: find requires one argument per declared key field"
    );
}

#[test]
fn composite_find_wrong_type_is_planning_error() {
    let err = document::load_planning_err(
        r#"
spec freight_rate
data weight: measure
  -> unit kilogram: 1.00
data volume: measure
  -> unit liter: 1.00
data band: weight range
data volume_band: volume range
data price: measure
  -> unit eur: 1.00
spec freight
uses freight_rate
data rates: freight_rate list
  -> key band, volume_band
  -> add band: 0 kilogram...5 kilogram, volume_band: 0 liter...2 liter, price: 6.95 eur
data parcel_weight: freight_rate.weight
data label: text
rule shipping:
  (rates -> find parcel_weight, label).price
"#,
    );
    assert_eq!(
        &err,
        "source-1.lemma:483..488: The find argument and the key must have the same data type."
    );
}

#[test]
fn composite_uniqueness_allows_disjoint_ranges() {
    let engine = load_ok(
        r#"
spec freight_rate
data weight: measure
  -> unit kilogram: 1.00
data volume: measure
  -> unit liter: 1.00
data band: weight range
data volume_band: volume range
data price: measure
  -> unit eur: 1.00
spec freight
uses freight_rate
data rates: freight_rate list
  -> key band, volume_band
  -> add band: 0 kilogram...5 kilogram, volume_band: 0 liter...2 liter, price: 6.95 eur
  -> add band: 0 kilogram...5 kilogram, volume_band: 2 liter...20 liter, price: 9.95 eur
data parcel_weight: freight_rate.weight
data parcel_volume: freight_rate.volume
rule shipping:
  (rates -> find parcel_weight, parcel_volume).price
"#,
    );
    for (volume, price) in [
        (0, "6.95 eur"),
        (1, "6.95 eur"),
        (2, "9.95 eur"),
        (19, "9.95 eur"),
    ] {
        let response = evaluate(
            &engine,
            "freight",
            data([
                (
                    "parcel_weight",
                    InputValue::Amount(4.into(), "kilogram".into()),
                ),
                (
                    "parcel_volume",
                    InputValue::Amount(volume.into(), "liter".into()),
                ),
            ]),
        );
        assert_eq!(value(&response, "shipping"), price);
    }
}

#[test]
fn composite_source_rows_need_not_cover_every_combination() {
    let engine = load_ok(
        r#"
spec cell
data band: text
  -> options "light", "heavy"
data volume: text
  -> options "small", "large"
data price: measure
  -> unit eur: 1.00
spec freight
uses cell
data rates: cell list
  -> key band, volume
  -> add band: "light", volume: "small", price: 6.95 eur
  -> add band: "light", volume: "large", price: 9.95 eur
  -> add band: "heavy", volume: "small", price: 14.95 eur
data band: cell.band
data volume: cell.volume
rule selected:
  (rates -> find band, volume).price
rule n:
  rates -> count
"#,
    );
    let response = evaluate(
        &engine,
        "freight",
        data([
            ("band", InputValue::Text("heavy".into())),
            ("volume", InputValue::Text("large".into())),
        ]),
    );
    assert_eq!(value(&response, "n"), "3");
    assert_requirement(&response, "selected", Requirement::Match);
}

#[test]
fn same_field_twice_in_key_is_planning_error() {
    let err = document::load_planning_err(
        r#"
spec rate
data band: text
spec parcel
uses rate
data rates: rate list
  -> key band, band
"#,
    );
    assert_eq!(&err, "source-1.lemma:73..90: duplicate key field band");
}

#[test]
fn numbered_find_zero_violates() {
    let engine = load_ok(
        r#"
spec fares_card
data fares: number list
  -> add 1, 2
rule picked:
  fares -> find 0
"#,
    );
    assert_requirement(
        &evaluate(&engine, "fares_card", Data::new()),
        "picked",
        Requirement::Stated,
    );
}

#[test]
fn numbered_find_negative_violates() {
    let engine = load_ok(
        r#"
spec fares_card
data fares: number list
  -> add 1, 2
rule picked:
  fares -> find(-1)
"#,
    );
    assert_requirement(
        &evaluate(&engine, "fares_card", Data::new()),
        "picked",
        Requirement::Stated,
    );
}

#[test]
fn numbered_find_fractional_violates() {
    let engine = load_ok(
        r#"
spec fares_card
data fares: number list
  -> add 1, 2
rule picked:
  fares -> find 1.5
"#,
    );
    assert_requirement(
        &evaluate(&engine, "fares_card", Data::new()),
        "picked",
        Requirement::CountWhole,
    );
}

#[test]
fn numbered_find_out_of_range_vetoes() {
    let engine = load_ok(
        r#"
spec fares_card
data fares: number list
  -> add 1, 2
rule third:
  fares -> find 3
"#,
    );
    assert_requirement(
        &evaluate(&engine, "fares_card", Data::new()),
        "third",
        Requirement::Stated,
    );
}

#[test]
fn temporal_key_change_breaks_unpinned_consumers() {
    let err = document::files_planning_error(&[
        (
            "menu_item.lemma",
            r#"
spec menu_item
data drink: text
data size: text
data price: number
"#,
        ),
        (
            "menu_card.lemma",
            r#"
spec menu_card 2024-01-01
uses menu_item
data menu: menu_item list
  -> key drink

spec menu_card 2025-01-01
uses menu_item
data menu: menu_item list
  -> key drink, size
"#,
        ),
        (
            "order.lemma",
            r#"
spec coffee_order
uses card: menu_card
rule drinks:
  card.menu -> count
"#,
        ),
    ]);
    assert_eq!(&err, "order.lemma:19..39: 'coffee_order' depends on 'menu_card', but 'coffee_order' has no effective date and the first 'menu_card' starts at 2024-01-01. Give 'coffee_order' an effective_from on or after 2024-01-01, or add a 'menu_card' without effective_from.");
}

#[test]
fn temporal_key_options_change_keeps_compatible_consumers() {
    let engine = load_files(&[
        (
            "menu_item.lemma",
            r#"
spec menu_item 2024-01-01
data drink: text
  -> options "espresso", "latte"

spec menu_item 2025-01-01
data drink: text
  -> options "espresso", "latte", "mocha"
"#,
        ),
        (
            "order.lemma",
            r#"
spec coffee_order 2024-01-01
uses menu_item
data menu: menu_item list
  -> key drink
  -> add drink: "espresso"
  -> add drink: "latte"
"#,
        ),
    ]);
    for year in ["2024", "2025"] {
        let response = engine
            .evaluate("coffee_order", year, year, Data::new())
            .unwrap();
        assert_eq!(value(&response, "menu.1.drink"), "espresso");
        assert_eq!(value(&response, "menu.2.drink"), "latte");
    }
}

#[test]
fn data_key_before_with_is_ok() {
    let engine = document::load_ok(
        r#"
spec row
data name: text
data score: number
spec catalog
uses row
data items: row list
  -> key name
  -> add name: "Ada", score: 10
rule n:
  items -> count
"#,
    );
    assert_eq!(
        engine
            .evaluate(
                "catalog",
                "2026-10-05",
                "2026-10-05",
                lemma_engine::data! {}
            )
            .expect("evaluate")["n"],
        1
    );
}

#[test]
fn data_with_before_key_is_parse_error() {
    let err = document::load_parse_err(
        r#"
spec row
data name: text
data score: number
spec catalog
uses row
data items: row list
  -> add name: "Ada", score: 10
  -> key name
"#,
    );
    assert_eq!(
        &err,
        "source-1.lemma:9:6: `-> key` on `items` must come before the first `-> add`"
    );
}

#[test]
fn data_second_key_is_parse_error() {
    let err = document::load_parse_err(
        r#"
spec row
data name: text
data tag: text
spec catalog
uses row
data items: row list
  -> key name
  -> key tag
  -> add name: "Ada", tag: "a"
"#,
    );
    assert_eq!(
        &err,
        "source-1.lemma:9:6: `items` declares `-> key` twice; list every key field in one `-> key`"
    );
}

#[test]
fn rule_second_key_is_planning_error() {
    let err = document::load_planning_err(
        r#"
spec row
data name: text
data tag: text
spec catalog
uses row
rule items:
  row list
  -> key name
  -> key tag
  -> add name: "Ada", tag: "a"
"#,
    );
    assert_eq!(&err, "source-1.lemma:63..143: a list has one key");
}

#[test]
fn rule_with_before_key_builds_keyed_list() {
    let engine = load_ok(
        r#"
spec row
data name: text
data score: number
spec catalog
uses row
rule items:
  row list
  -> add name: "Ada", score: 10
  -> key name
"#,
    );
    assert_eq!(
        value(&evaluate(&engine, "catalog", Data::new()), "items.1.name"),
        "Ada"
    );
}

#[test]
fn rule_key_after_where_preserves_rows() {
    let engine = load_ok(
        r#"
spec row
data name: text
data score: number
spec catalog
uses row
data items: row list
  -> add name: "Ada", score: 10
  -> add name: "Grace", score: 20
rule keyed:
  items -> where score > 5 -> key name
"#,
    );
    let answer = evaluate(&engine, "catalog", Data::new());
    assert_eq!(value(&answer, "keyed.1.name"), "Ada");
    assert_eq!(value(&answer, "keyed.2.name"), "Grace");
}

#[test]
fn sealed_catalog_uses_row_definition() {
    let engine = load_ok(
        r#"
spec row
data name: text
data score: number
spec catalog
uses row
rule items:
  row list
  -> key name
  -> add name: "Ada", score: 10
"#,
    );
    assert_eq!(
        value(&evaluate(&engine, "catalog", Data::new()), "items.1.name"),
        "Ada"
    );
}

#[test]
fn pinned_row_spec_ignores_later_interface_change() {
    let engine = load_files(&[
        (
            "menu_item.lemma",
            r#"
spec menu_item 2024-01-01
data drink: text
data price: number

spec menu_item 2025-01-01
data drink: text
data size: text
data price: number
"#,
        ),
        (
            "order.lemma",
            r#"
spec coffee_order
uses menu_item 2024
data menu: menu_item list
  -> key drink
  -> add drink: "espresso", price: 1
rule n:
  menu -> count
"#,
        ),
    ]);
    let response = engine
        .evaluate(
            "coffee_order",
            &crate::temporal::date(2026, 1, 1),
            &crate::temporal::date(2026, 1, 1),
            Data::new(),
        )
        .unwrap();
    assert_eq!(value(&response, "n"), "1");
}

// Explaining a `find` on a keyed instance list narrates the found row without its
// context: the lookup goes through the key index, and fields without dynamic units
// need no scale.
#[test]
fn find_on_keyed_list_explains_the_found_row() {
    let engine = document::load_ok(
        r#"
spec item
data name: text
data qty: number

spec order
uses item
data wanted: item.name
  -> default "a"
data items: item list
  -> key name
  -> add name: "a", qty: 1
  -> add name: "b", qty: 2
rule listed: items -> find wanted
"#,
    );
    let answer = engine
        .evaluate("order", "2026", "2026", lemma_engine::data! {})
        .expect("evaluate");
    let graph = answer["listed"].explain();
    assert!(matches!(
        graph.root().unwrap().value(),
        Some(lemma_engine::Value::Instance)
    ));
    let qty = answer
        .get("listed.qty")
        .expect("quantity of the selected row");
    assert_eq!(qty, 1);
    assert_eq!(qty.explain().root().unwrap().instance(), "items.1");
}

#[test]
fn composite_permuted_keys_match_three_half_open_ranges_and_exact_service() {
    let source = r#"
spec rate
data mass: measure
  -> unit kilogram: 1.00
  -> unit gram: 0.001
data weight: mass range
data service: text
data width: number range
data height: number range
data code: text
spec courier
uses rate
data rates: rate list
  -> key weight, service, width, height
  -> add weight: 0 kilogram...5 kilogram, service: "air", width: 0...40, height: 0...20, code: "letter"
  -> add weight: 0 kilogram...5 kilogram, service: "air", width: 0...40, height: 20...60, code: "box"
  -> add weight: 0 kilogram...5 kilogram, service: "rail", width: 0...40, height: 0...60, code: "standard"
data parcel_weight: rate.mass
data parcel_height: number
rule selected: (rates -> find parcel_weight, "air", 10, parcel_height).code
"#;
    let permuted = source
        .replace(
            "key weight, service, width, height",
            "key height, width, weight, service",
        )
        .replace(
            r#"find parcel_weight, "air", 10, parcel_height"#,
            r#"find parcel_height, 10, parcel_weight, "air""#,
        );
    for code in [source, &permuted] {
        let engine = load_ok(code);
        let shipment = |weight: i64, height: i64| {
            evaluate(
                &engine,
                "courier",
                data([
                    (
                        "parcel_weight",
                        InputValue::Amount(weight.into(), "gram".into()),
                    ),
                    ("parcel_height", InputValue::Number(height.into())),
                ]),
            )
        };
        assert_eq!(value(&shipment(4000, 0), "selected"), "letter");
        assert_eq!(value(&shipment(4999, 20), "selected"), "box");
        assert_requirement(&shipment(5000, 20), "selected", Requirement::Match);
        assert_requirement(&shipment(4000, 60), "selected", Requirement::Match);
        let missing = evaluate(&engine, "courier", Data::new());
        let expected = if code == source {
            ["parcel_weight", "parcel_height"]
        } else {
            ["parcel_height", "parcel_weight"]
        };
        assert_eq!(present_paths(&missing, "selected"), expected);
        let overlap = code.replace("20...60", "19...60");
        let err = load_planning_err(&overlap);
        assert!(
            err.ends_with(": duplicate or overlapping literal key"),
            "{err}"
        );
    }
}

#[test]
fn composite_supplied_rows_overlap_only_when_all_coordinates_intersect() {
    let engine = load_ok(
        r#"
spec cell
data width: number range
data height: number range
data code: text
spec sizes
uses cell
data cells: cell list
  -> key width, height
rule selected: (cells -> find 10, 20).code
"#,
    );
    let band = |lo: i64, hi: i64| {
        InputValue::Range(Box::new((
            InputValue::Number(lo.into()),
            InputValue::Number(hi.into()),
        )))
    };
    let probe = |start, end| {
        evaluate(
            &engine,
            "sizes",
            data([(
                "cells",
                InputValue::Rows(vec![
                    data([
                        ("width", band(0, 40)),
                        ("height", band(0, 20)),
                        ("code", InputValue::Text("small".into())),
                    ]),
                    data([
                        ("width", band(5, 30)),
                        ("height", band(start, end)),
                        ("code", InputValue::Text("large".into())),
                    ]),
                ]),
            )]),
        )
    };
    assert_eq!(value(&probe(20, 40), "selected"), "large");
    let overlap = probe(19, 40);
    // The compiler checks uniqueness before constructing the table and
    // reports a duplicate as the declared failure of the entire list.
    assert_requirement(&overlap, "selected", Requirement::Stated);
    assert_eq!(overlap["selected"].violations()[0].path, "cells");
    assert_requirement(&probe(20, 20), "selected", Requirement::KeyContainsValue);
}

#[test]
fn computed_range_keys_check_every_dimension_before_matching() {
    let source = r#"
spec carton
data width: number range
data height: number range
data code: text
rule inner_width: width
rule inner_height: height

spec packing
uses carton
data cartons: carton list
  -> add width: 0...40, height: 0...20, code: "flat"
  -> add width: 5...30, height: 20...40, code: "tall"
rule sizes: cartons -> key inner_height, inner_width
rule selected: (sizes -> find 20, 10).code
"#;
    let engine = load_ok(source);
    let response = evaluate(&engine, "packing", Data::new());
    assert_eq!(value(&response, "selected"), "tall");

    let overlapping = load_ok(source.replace("20...40", "19...40"));
    let response = evaluate(&overlapping, "packing", Data::new());
    assert_requirement(&response, "selected", Requirement::Stated);
    assert_eq!(response["selected"].violations()[0].path, "sizes");
}

/// A rule named as a `-> key` field is a planning error before `find` reads its type.
#[test]
fn a_rule_can_be_the_key_field_of_a_find() {
    let engine = load_ok(
        r#"
spec item
data code: text
rule key_code: code

spec shop
uses item
data items: item list
  -> add code: "a"
rule found: (items -> key key_code -> find "a").code
"#,
    );
    let response = evaluate(&engine, "shop", Data::new());
    assert_eq!(value(&response, "found"), "a");
}

/// `winkel` declares the keyed list `artikelen`; `probe` fills it from the instances
/// `x` and `y` and reads it through `w`.
fn keyed_list_filled_from_outside(winkel: &str, probe: &str) -> String {
    format!(
        r#"
spec artikel
data code: text
  -> default "A"
data prijs: number

spec winkel
uses artikel
data artikelen: artikel list
  -> key code
{winkel}

spec tussen
uses w: winkel

spec probe
uses artikel
uses x: artikel
  -> with code: "C", prijs: 5
uses y: artikel
  -> with code: "D", prijs: 7
{probe}
"#
    )
}

fn found(source: &str) -> String {
    let engine = load_ok(source);
    value(&evaluate(&engine, "probe", Data::new()), "prijs_c")
}

#[test]
fn find_on_a_keyed_list_of_a_uses_filled_from_instances() {
    let source = keyed_list_filled_from_outside(
        "",
        r#"uses w: winkel
  -> with artikelen: x, y
rule prijs_c: (w.artikelen -> find "C").prijs"#,
    );
    assert_eq!(found(&source), "5");
}

#[test]
fn find_on_a_keyed_list_two_uses_down() {
    let source = keyed_list_filled_from_outside(
        "",
        r#"uses t: tussen
  -> with w.artikelen: x, y
rule prijs_c: (t.w.artikelen -> find "C").prijs"#,
    );
    assert_eq!(found(&source), "5");
}

#[test]
fn find_on_a_rule_that_reads_the_keyed_list_of_a_uses() {
    let source = keyed_list_filled_from_outside(
        "",
        r#"uses w: winkel
  -> with artikelen: x, y
rule alle: w.artikelen
rule prijs_c: (alle -> find "C").prijs"#,
    );
    assert_eq!(found(&source), "5");
}

#[test]
fn find_on_a_keyed_list_rule_of_a_uses() {
    let source = keyed_list_filled_from_outside(
        "rule alle: artikelen",
        r#"uses w: winkel
  -> with artikelen: x, y
rule prijs_c: (w.alle -> find "C").prijs"#,
    );
    assert_eq!(found(&source), "5");
}

#[test]
fn find_after_a_filter_on_a_keyed_list_of_a_uses() {
    let source = keyed_list_filled_from_outside(
        "",
        r#"uses w: winkel
  -> with artikelen: x, y
rule prijs_c: (w.artikelen -> where prijs > 0 -> find "C").prijs"#,
    );
    assert_eq!(found(&source), "5");
}

#[test]
fn find_on_a_choice_between_keyed_lists_of_uses() {
    let source = keyed_list_filled_from_outside(
        "",
        r#"uses w: winkel
  -> with artikelen: x
uses z: winkel
  -> with artikelen: y
data eerst: true
rule keuze: z.artikelen
  unless eerst then w.artikelen
rule prijs_c: (keuze -> find "C").prijs"#,
    );
    assert_eq!(found(&source), "5");
}

#[test]
fn find_on_a_keyed_list_of_a_uses_that_declares_its_rows() {
    let source = keyed_list_filled_from_outside(
        "  -> add code: \"C\", prijs: 5\n  -> add prijs: 1",
        r#"uses w: winkel
rule prijs_c: (w.artikelen -> find "C").prijs"#,
    );
    assert_eq!(found(&source), "5");
}

#[test]
fn find_on_a_keyed_list_of_a_uses_bound_to_a_list_of_this_spec() {
    let source = keyed_list_filled_from_outside(
        "",
        r#"data bron: artikel list
  -> key code
  -> add x, y
uses w: winkel
  -> with artikelen: bron
rule prijs_c: (w.artikelen -> find "C").prijs"#,
    );
    assert_eq!(found(&source), "5");
}

#[test]
fn find_on_a_keyed_list_of_a_list_row() {
    let source = keyed_list_filled_from_outside(
        "",
        r#"uses winkel
uses w: winkel
  -> with artikelen: x, y
data winkels: winkel list
  -> add w
rule prijs_c: ((winkels -> first).artikelen -> find "C").prijs"#,
    );
    assert_eq!(found(&source), "5");
}

#[test]
fn find_on_a_choice_between_a_list_of_this_spec_and_of_a_uses() {
    let source = keyed_list_filled_from_outside(
        "",
        r#"data eigen: artikel list
  -> key code
  -> add y
uses w: winkel
  -> with artikelen: x
data eerst: true
rule keuze: eigen
  unless eerst then w.artikelen
rule prijs_c: (keuze -> find "C").prijs"#,
    );
    assert_eq!(found(&source), "5");
}

#[test]
fn append_to_a_keyed_list_of_a_uses_then_find() {
    let source = keyed_list_filled_from_outside(
        "",
        r#"uses w: winkel
  -> with artikelen: x
rule alle: w.artikelen -> add y
rule prijs_c: (alle -> find "C").prijs"#,
    );
    assert_eq!(found(&source), "5");
}

#[test]
fn append_to_a_keyed_list_of_this_spec_then_find() {
    let source = keyed_list_filled_from_outside(
        "",
        r#"data eigen: artikel list
  -> key code
  -> add x
rule alle: eigen -> add y
rule prijs_c: (alle -> find "C").prijs"#,
    );
    assert_eq!(found(&source), "5");
}

#[test]
fn find_on_a_rule_of_a_uses_that_appends_to_its_keyed_list() {
    let source = keyed_list_filled_from_outside(
        r#"uses z: artikel
  -> with code: "Z", prijs: 9
rule alle: artikelen -> add z
rule prijs_z: (alle -> find "Z").prijs"#,
        r#"uses w: winkel
  -> with artikelen: x
rule prijs_c: w.prijs_z - 4"#,
    );
    assert_eq!(found(&source), "5");
}

#[test]
fn find_in_a_used_spec_on_its_keyed_list_bound_from_outside() {
    let source = keyed_list_filled_from_outside(
        "rule prijs_d: (artikelen -> find \"D\").prijs",
        r#"uses w: winkel
  -> with artikelen: x, y
rule prijs_c: w.prijs_d - 2"#,
    );
    assert_eq!(found(&source), "5");
}

/// A tariff per zone and weight band with these written rows.
fn zone_band_rates(rows: &[&str]) -> String {
    let mut source = String::from(
        "spec rate
data zone: text
  -> options \"domestic\", \"europe\"
data charge: measure
  -> unit eur: 1.00
data limit: charge
data band: number range
data price: number
spec parcel
uses rate
data rates: rate list
  -> key zone, band, limit",
    );
    for row in rows {
        source.push_str("\n  -> add ");
        source.push_str(row);
    }
    source
}

/// The row of a planning error, as written, and its message.
fn rejected_row(source: &str) -> (String, String) {
    let error = document::load_planning_err(source);
    let (at, message) = error.split_once(": ").expect("location and message");
    let (start, end) = at
        .strip_prefix("source-1.lemma:")
        .and_then(|span| span.split_once(".."))
        .expect("span");
    let span = start.parse::<usize>().expect("start")..end.parse::<usize>().expect("end");
    (source[span].to_string(), message.to_string())
}

#[test]
fn overlapping_bands_are_allowed_under_different_literal_scalars() {
    document::load_ok(zone_band_rates(&[
        "zone: \"domestic\", band: 0...3, limit: 100 eur, price: 5",
        "zone: \"europe\", band: 0...3, limit: 100 eur, price: 9",
        "zone: \"domestic\", band: 0...3, limit: 200 eur, price: 6",
        "zone: \"domestic\", band: 3...10, limit: 100 eur, price: 7",
    ]));
}

#[test]
fn overlapping_bands_under_equal_literal_scalars_name_the_later_row() {
    let (row, message) = rejected_row(&zone_band_rates(&[
        "zone: \"domestic\", band: 0...3, limit: 100 eur, price: 5",
        "zone: \"europe\", band: 0...3, limit: 100 eur, price: 9",
        "zone: \"europe\", band: 2...8, limit: 100 eur, price: 11",
        "zone: \"domestic\", band: 1...2, limit: 100 eur, price: 7",
    ]));
    assert!(row.contains("price: 11"), "{row}");
    assert_eq!(message, "duplicate or overlapping literal key");
}

#[test]
fn bands_written_out_of_order_are_compared_with_every_earlier_row() {
    let row = |band: &str, price: u32| {
        format!("zone: \"domestic\", band: {band}, limit: 100 eur, price: {price}")
    };
    let apart = [row("20...30", 1), row("0...10", 2), row("10...20", 3)];
    document::load_ok(zone_band_rates(&apart.each_ref().map(String::as_str)));
    let nested = [
        row("20...30", 1),
        row("0...10", 2),
        row("40...90", 3),
        row("5...35", 4),
        row("50...60", 5),
    ];
    let (at, message) = rejected_row(&zone_band_rates(&nested.each_ref().map(String::as_str)));
    assert!(at.contains("price: 4"), "{at}");
    assert_eq!(message, "duplicate or overlapping literal key");
}

#[test]
fn the_first_invalid_row_of_a_written_list_is_reported() {
    let duplicate = "zone: \"domestic\", band: 1...2, limit: 100 eur, price: 7";
    let empty = "zone: \"europe\", band: 4...4, limit: 100 eur, price: 9";
    let first = "zone: \"domestic\", band: 0...3, limit: 100 eur, price: 5";
    let (row, message) = rejected_row(&zone_band_rates(&[first, duplicate, empty]));
    assert!(row.contains("price: 7"), "{row}");
    assert_eq!(message, "duplicate or overlapping literal key");
    let (row, message) = rejected_row(&zone_band_rates(&[first, empty, duplicate]));
    assert!(row.contains("price: 9"), "{row}");
    assert_eq!(message, "a literal key range must contain a value");
}
