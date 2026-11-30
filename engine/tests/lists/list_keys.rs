//! Field, range, composite, and numbered keys.

use crate::lists::{
    assert_contains, data, date, evaluate, evaluate_at, evaluate_explain, list, lit, load_files,
    load_files_planning_err, load_ok, load_parse_err, load_planning_err, map, missing_data, now,
    value, veto_reason,
};
use indexmap::IndexMap;

#[test]
fn duplicate_source_key_is_planning_error() {
    let err = load_planning_err(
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
  -> with drink: "espresso", price: 3.00 eur
"#,
    );
    assert_contains(&err, "espresso");
}

#[test]
fn sealed_alias_rows_use_their_literal_keys() {
    let engine = load_ok(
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
        value(&evaluate(&engine, "catalog", data(&[])), "child_count"),
        "2"
    );
}

#[test]
fn find_on_sealed_alias_nested_rows() {
    let engine = load_ok(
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
    assert_eq!(
        value(&evaluate(&engine, "catalog", data(&[])), "found"),
        "right"
    );
}

#[test]
fn find_on_filtered_keyed_list() {
    let engine = load_ok(
        r#"
spec menu_item
data drink: text
data price: number
spec coffee_order
uses menu_item
data menu: menu_item list
  -> key drink
  -> with drink: "espresso", price: 2
  -> with drink: "latte", price: 4
  -> with drink: "mocha", price: 5
rule found: (menu -> where price > 3 -> find "mocha").price
"#,
    );
    assert_eq!(
        value(&evaluate(&engine, "coffee_order", data(&[])), "found"),
        "5"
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
  -> with drink: "espresso", price: 2
  -> with drink: "espresso", price: 3
rule keyed_count: menu -> key drink -> count
"#,
    );
    let response = evaluate(&engine, "coffee_order", data(&[]));
    assert_contains(&veto_reason(&response, "keyed_count"), "espresso");
}

/// A keyed `find` whose key scan stops at a row with a missing key field never
/// evaluates the wanted key: the explanation narrates the vetoed scan, not the key.
#[test]
fn keyed_find_stopped_by_a_missing_key_explains_without_the_key() {
    let engine = load_ok(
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
    let rows = list(vec![
        map(&[("code", lit("a")), ("price", lit("1"))]),
        map(&[("price", lit("2"))]),
        map(&[("code", lit("c")), ("price", lit("3"))]),
    ]);
    for explain in [false, true] {
        let response = evaluate_at(
            &engine,
            "shop",
            &now(),
            data(&[("items", rows.clone())]),
            None,
            explain,
        );
        assert_eq!(
            veto_reason(&response, "found"),
            "Required field 'code' was not provided on row 2 of list 'items'."
        );
        assert_eq!(missing_data(&response, "found"), ["items.2.code"]);
    }
}

/// A rule named as a `-> key` field is a planning error before `find` reads its type.
#[test]
fn rule_as_key_field_before_find_is_a_planning_error() {
    let message = load_planning_err(
        r#"
spec item
data code: text
rule key_code: code

spec shop
uses item
data items: item list
  -> with code: "a"
rule found: items -> key key_code -> find "a"
"#,
    );
    assert_contains(
        &message,
        "`-> key` field `key_code` must be data on `item`, not a rule",
    );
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
  -> with name: "Ada", score: 10
"#
    )
}

#[test]
fn append_under_key_that_is_no_member_is_a_planning_error() {
    let message = load_planning_err(&append_under_bad_key("absent"));
    assert_contains(
        &message,
        "`-> key` field `absent` is not a member of `item`",
    );
}

#[test]
fn append_under_key_that_is_a_rule_is_a_planning_error() {
    let message = load_planning_err(&append_under_bad_key("doubled"));
    assert_contains(
        &message,
        "`-> key` field `doubled` must be data on `item`, not a rule",
    );
}

#[test]
fn append_under_key_that_is_a_uses_instance_is_a_planning_error() {
    let message = load_planning_err(&append_under_bad_key("tag"));
    assert_contains(
        &message,
        "`-> key` field `tag` must be data on `item`, not a uses instance",
    );
}

#[test]
fn spec_instance_as_key_value_is_a_planning_error() {
    let message = load_planning_err(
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
rule extended: menu -> with drink: house, price: 2 -> count
"#,
    );
    assert_contains(
        &message,
        "row field `drink` of `menu_item` is drink, got roaster",
    );
}

#[test]
fn stored_row_reference_type_error_points_at_the_row() {
    let message = load_planning_err(
        r#"spec menu_item
data drink: text
data price: number
spec coffee_order
uses menu_item
data base_price: 3
data menu: menu_item list
  -> with drink: "espresso", price: 2
  -> with drink: base_price, price: 4
"#,
    );
    assert_contains(&message, "Data reference");
    assert_contains(&message, "test.lemma:9:");
}

#[test]
fn find_after_rule_key_reads_keyed_row() {
    let engine = load_ok(
        r#"
spec menu_item
data drink: text
data price: number
spec coffee_order
uses menu_item
data menu: menu_item list
  -> with drink: "espresso", price: 2
  -> with drink: "latte", price: 4
rule latte: (menu -> key drink -> find "latte").price
"#,
    );
    assert_eq!(
        value(&evaluate(&engine, "coffee_order", data(&[])), "latte"),
        "4"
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
  -> with price: 2
  -> with drink: "latte", price: 4
rule mocha: (menu -> find "mocha").price
rule espresso: (menu -> find "espresso").price
"#,
    );
    let response = evaluate(
        &engine,
        "coffee_order",
        data(&[("menu.1.drink", lit("mocha"))]),
    );
    assert_eq!(value(&response, "mocha"), "2");
    assert_contains(&veto_reason(&response, "espresso"), "espresso");
}

#[test]
fn duplicate_sealed_alias_key_is_planning_error() {
    let err = load_planning_err(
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
    assert_contains(&err, "left");
}

#[test]
fn repeated_alias_is_valid_on_numbered_list() {
    let engine = load_ok(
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
        value(&evaluate(&engine, "catalog", data(&[])), "child_count"),
        "2"
    );
}

#[test]
fn default_key_value_counts_as_duplicate() {
    let err = load_planning_err(
        r#"
spec menu_item
data drink: text
  -> with "espresso"
data price: measure
  -> unit eur: 1.00
spec coffee_order
uses menu_item
data menu: menu_item list
  -> key drink
  -> with price: 2.50 eur
  -> with drink: "espresso", price: 3.00 eur
"#,
    );
    assert_contains(&err, "espresso");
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
  -> with drink: "espresso", price: 2.50 eur
data ordered: menu_item.drink
rule selected:
  (menu -> find ordered).price
rule n:
  menu -> count
"#,
    );
    let response = evaluate(&engine, "coffee_order", data(&[("ordered", lit("latte"))]));
    assert_eq!(value(&response, "n"), "1");
    assert_contains(&veto_reason(&response, "selected"), "latte");
}

#[test]
fn empty_keyed_list_skips_options_coverage() {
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
rule n:
  menu -> count
"#,
    );
    assert_eq!(
        value(&evaluate(&engine, "coffee_order", data(&[])), "n"),
        "0"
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
  -> with drink: "espresso", price: 2.50 eur
  -> with drink: "latte", price: 3.50 eur
data ordered: menu_item.drink
rule selected:
  (menu -> find ordered).price
"#,
    );
    assert_eq!(
        value(
            &evaluate(&engine, "coffee_order", data(&[("ordered", lit("latte"))])),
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
        data(&[
            (
                "menu",
                list(vec![map(&[
                    ("drink", lit("espresso")),
                    ("price", lit("2.50 eur")),
                ])]),
            ),
            ("ordered", lit("latte")),
        ]),
    );
    assert_eq!(value(&response, "n"), "1");
    assert_contains(&veto_reason(&response, "selected"), "latte");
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
  -> with drink: "espresso", price: 2.50 eur
data ordered: menu_item.drink
rule selected:
  (menu -> find ordered).price
"#,
    );
    let response = evaluate(&engine, "coffee_order", data(&[("ordered", lit("mocha"))]));
    assert_contains(&veto_reason(&response, "selected"), "mocha");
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
  -> with band: 0 kilogram...2 kilogram, price: 4.95 eur
  -> with band: 2 kilogram...10 kilogram, price: 6.95 eur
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
                data(&[("parcel_weight", lit("1500 gram"))])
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
  -> with band: 0 kilogram...2 kilogram, price: 4.95 eur
  -> with band: 2 kilogram...10 kilogram, price: 6.95 eur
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
                data(&[("parcel_weight", lit("2 kilogram"))])
            ),
            "shipping"
        ),
        "6.95 eur"
    );
}

#[test]
fn range_key_overlap_is_planning_error() {
    let err = load_planning_err(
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
  -> with band: 0 kilogram...3 kilogram, price: 4.95 eur
  -> with band: 2 kilogram...10 kilogram, price: 6.95 eur
"#,
    );
    assert_contains(&err, "overlap");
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
  -> with band: 0 kilogram...2 kilogram, price: 4.95 eur
data parcel_weight: rate.weight
rule shipping:
  (rates -> find parcel_weight).price
"#,
    );
    let response = evaluate(
        &engine,
        "parcel",
        data(&[("parcel_weight", lit("9 kilogram"))]),
    );
    assert_contains(&veto_reason(&response, "shipping"), "9 kilogram");
}

#[test]
fn composite_find_wrong_value_count_is_planning_error() {
    let err = load_planning_err(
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
  -> with band: 0 kilogram...5 kilogram, volume_band: 0 liter...2 liter, price: 6.95 eur
data parcel_weight: freight_rate.weight
rule shipping:
  (rates -> find parcel_weight).price
"#,
    );
    assert_contains(&err, "2 key fields");
}

#[test]
fn composite_find_wrong_type_is_planning_error() {
    let err = load_planning_err(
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
  -> with band: 0 kilogram...5 kilogram, volume_band: 0 liter...2 liter, price: 6.95 eur
data parcel_weight: freight_rate.weight
data label: text
rule shipping:
  (rates -> find parcel_weight, label).price
"#,
    );
    assert_contains(&err, "volume");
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
  -> with band: 0 kilogram...5 kilogram, volume_band: 0 liter...2 liter, price: 6.95 eur
  -> with band: 0 kilogram...5 kilogram, volume_band: 2 liter...20 liter, price: 9.95 eur
data parcel_weight: freight_rate.weight
data parcel_volume: freight_rate.volume
rule shipping:
  (rates -> find parcel_weight, parcel_volume).price
"#,
    );
    assert_eq!(
        value(
            &evaluate(
                &engine,
                "freight",
                data(&[
                    ("parcel_weight", lit("4 kilogram")),
                    ("parcel_volume", lit("1 liter")),
                ])
            ),
            "shipping"
        ),
        "6.95 eur"
    );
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
  -> with band: "light", volume: "small", price: 6.95 eur
  -> with band: "light", volume: "large", price: 9.95 eur
  -> with band: "heavy", volume: "small", price: 14.95 eur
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
        data(&[("band", lit("heavy")), ("volume", lit("large"))]),
    );
    assert_eq!(value(&response, "n"), "3");
    assert_contains(&veto_reason(&response, "selected"), "heavy");
}

#[test]
fn same_field_twice_in_key_is_planning_error() {
    let err = load_planning_err(
        r#"
spec rate
data band: text
spec parcel
uses rate
data rates: rate list
  -> key band, band
"#,
    );
    assert_contains(&err, "band");
}

#[test]
fn numbered_find_zero_is_planning_error() {
    let err = load_planning_err(
        r#"
spec fares_card
data fares: number list
  -> with 1, 2
rule picked:
  fares -> find 0
"#,
    );
    assert_contains(&err, "row number");
}

#[test]
fn numbered_find_negative_is_planning_error() {
    let err = load_planning_err(
        r#"
spec fares_card
data fares: number list
  -> with 1, 2
rule picked:
  fares -> find(-1)
"#,
    );
    assert_contains(&err, "-1");
}

#[test]
fn numbered_find_fractional_is_planning_error() {
    let err = load_planning_err(
        r#"
spec fares_card
data fares: number list
  -> with 1, 2
rule picked:
  fares -> find 1.5
"#,
    );
    assert_contains(&err, "1.5");
}

#[test]
fn numbered_find_out_of_range_vetoes() {
    let engine = load_ok(
        r#"
spec fares_card
data fares: number list
  -> with 1, 2
rule third:
  fares -> find 3
"#,
    );
    assert_contains(
        &veto_reason(&evaluate(&engine, "fares_card", data(&[])), "third"),
        "3",
    );
}

#[test]
fn temporal_key_change_breaks_unpinned_consumers() {
    let err = load_files_planning_err(&[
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
    assert_contains(&err, "drink");
    assert_contains(&err, "size");
}

#[test]
fn temporal_key_options_change_breaks_unpinned_consumers() {
    let err = load_files_planning_err(&[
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
  -> with drink: "espresso"
  -> with drink: "latte"
"#,
        ),
    ]);
    assert_contains(&err, "drink");
    assert_contains(&err, "changed");
}

#[test]
fn data_key_before_with_is_ok() {
    let engine = load_ok(
        r#"
spec row
data name: text
data score: number
spec catalog
uses row
data items: row list
  -> key name
  -> with name: "Ada", score: 10
rule n:
  items -> count
"#,
    );
    assert_eq!(value(&evaluate(&engine, "catalog", data(&[])), "n"), "1");
}

#[test]
fn data_with_before_key_is_parse_error() {
    let err = load_parse_err(
        r#"
spec row
data name: text
data score: number
spec catalog
uses row
data items: row list
  -> with name: "Ada", score: 10
  -> key name
"#,
    );
    assert_contains(&err, "key");
    assert_contains(&err, "with");
}

#[test]
fn data_second_key_is_parse_error() {
    let err = load_parse_err(
        r#"
spec row
data name: text
data tag: text
spec catalog
uses row
data items: row list
  -> key name
  -> key tag
  -> with name: "Ada", tag: "a"
"#,
    );
    assert_contains(&err, "twice");
}

#[test]
fn rule_second_key_is_planning_error() {
    let err = load_planning_err(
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
  -> with name: "Ada", tag: "a"
"#,
    );
    assert_contains(&err, "key");
}

#[test]
fn rule_with_before_key_is_planning_error() {
    let err = load_planning_err(
        r#"
spec row
data name: text
data score: number
spec catalog
uses row
rule items:
  row list
  -> with name: "Ada", score: 10
  -> key name
"#,
    );
    assert_contains(&err, "key");
    assert_contains(&err, "with");
}

#[test]
fn rule_key_after_where_is_planning_error() {
    let err = load_planning_err(
        r#"
spec row
data name: text
data score: number
spec catalog
uses row
data items: row list
  -> with name: "Ada", score: 10
  -> with name: "Grace", score: 20
rule keyed:
  items -> where score > 5 -> key name
"#,
    );
    assert_contains(&err, "key");
}

#[test]
fn sealed_catalog_without_uses_is_planning_error() {
    let err = load_planning_err(
        r#"
spec row
data name: text
data score: number
spec catalog
rule items:
  row list
  -> key name
  -> with name: "Ada", score: 10
"#,
    );
    assert_contains(&err, "uses");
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
  -> with drink: "espresso", price: 1
rule n:
  menu -> count
"#,
        ),
    ]);
    let response = evaluate_at(
        &engine,
        "coffee_order",
        &date(2026, 1, 1),
        IndexMap::new(),
        None,
        false,
    );
    assert_eq!(value(&response, "n"), "1");
}

/// Explaining a `find` on a keyed instance list narrates the found row without its
/// context: the lookup goes through the key index, and fields without dynamic units
/// need no scale.
#[test]
fn find_on_keyed_list_explains_the_found_row() {
    let engine = load_ok(
        r#"
spec item
data name: text
data qty: number

spec order
uses item
data wanted: item.name
  -> with "a"
data items: item list
  -> key name
  -> with name: "a", qty: 1
  -> with name: "b", qty: 2
rule listed: items -> find wanted
"#,
    );
    let response = evaluate_explain(&engine, "order", data(&[]));
    assert_eq!(value(&response, "listed"), "items.1");
}

/// `winkel` declares the keyed list `artikelen`; `probe` fills it from the instances
/// `x` and `y` and reads it through `w`.
fn keyed_list_filled_from_outside(winkel: &str, probe: &str) -> String {
    format!(
        r#"
spec artikel
data code: text
  -> with "A"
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
    value(&evaluate(&engine, "probe", data(&[])), "prijs_c")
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
        "  -> with code: \"C\", prijs: 5\n  -> with prijs: 1",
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
  -> with x, y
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
  -> with w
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
  -> with y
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
rule alle: w.artikelen -> with y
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
  -> with x
rule alle: eigen -> with y
rule prijs_c: (alle -> find "C").prijs"#,
    );
    assert_eq!(found(&source), "5");
}

#[test]
fn find_on_a_rule_of_a_uses_that_appends_to_its_keyed_list() {
    let source = keyed_list_filled_from_outside(
        r#"uses z: artikel
  -> with code: "Z", prijs: 9
rule alle: artikelen -> with z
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
