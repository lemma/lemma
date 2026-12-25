//! Lists with instances of different specs. A row has its own spec, and a member is
//! read by name in each spec that the list can hold.

use crate::lists::*;
use lemma_engine::data;

const SUPPLIERS: &str = r#"
spec currency
data money: measure
  -> unit eur: 1.00

spec alpha
uses currency
data boxes: number
rule quantity: boxes * 10
rule total: boxes * 90 eur + 20 eur
rule fee: 1 eur
rule code: 1

spec beta
uses currency
data pieces: number
rule fee: 7 eur
rule total: pieces * 9.10 eur
rule quantity: pieces
rule code: "text"
rule budget: 1 eur
rule free_returns: true

spec purchase
uses currency
uses alpha
  -> with boxes: 10
uses beta
  -> with pieces: 100
"#;

fn with(rules: &str) -> String {
    format!("{SUPPLIERS}{rules}")
}

/// Evaluate `purchase` with these rules and compare the texts of some of its results.
fn check(rules: &str, data: Data, expected: &[(&str, &str)]) {
    let answer = evaluate(&load_ok(with(rules)), "purchase", data);
    for &(rule, text) in expected {
        assert_eq!(value(&answer, rule), text, "{rule} in {rules}");
    }
}

fn instance(answer: &Answer, rule: &str) -> (String, String) {
    answer[rule].instance().expect("instance")
}

fn planning_error(rules: &str) -> String {
    load_planning_err(&with(rules))
}

#[test]
fn a_list_chooses_among_instances_of_different_specs() {
    check(
        "rule suppliers: list
  -> with alpha, beta
rule affordable: suppliers -> where total <= 10000 eur
rule cheapest: affordable -> sort total asc -> first
rule price: cheapest.total
rule quantity: cheapest.quantity
",
        data! {},
        &[("price", "910 eur"), ("quantity", "100")],
    );
}

#[test]
fn every_command_reads_the_rows_of_each_spec() {
    check(
        "rule suppliers: list -> with alpha, beta
rule fees: suppliers -> sum fee
rule highest: suppliers -> max total
rule lowest: suppliers -> min total
rule mean: suppliers -> avg total
rule cheap: suppliers -> any total < 915 eur
rule each: suppliers -> all total < 915 eur
rule rows: suppliers -> count
rule second: (suppliers -> find 2).fee
rule last_fee: (suppliers -> last).fee
rule top_total: suppliers -> top 1 -> sum total
rule qualified: suppliers -> sum suppliers.total
",
        data! {},
        &[
            ("fees", "8 eur"),
            ("highest", "920 eur"),
            ("lowest", "910 eur"),
            ("mean", "915 eur"),
            ("cheap", "true"),
            ("each", "false"),
            ("rows", "2"),
            ("second", "7 eur"),
            ("last_fee", "7 eur"),
            ("top_total", "920 eur"),
            ("qualified", "1830 eur"),
        ],
    );
}

#[test]
fn a_list_inside_an_expression_has_its_own_specs() {
    check(
        "rule summed: list -> with alpha, beta -> sum total
rule selected: (list -> with alpha, beta -> sort total asc -> first).quantity
rule extended: alpha list -> with alpha -> with beta -> sum total
rule counted: 0
  unless (list -> with alpha, beta -> count) is 2 then 1
",
        data! {},
        &[
            ("summed", "1830 eur"),
            ("selected", "100"),
            ("extended", "1830 eur"),
            ("counted", "1"),
        ],
    );
}

#[test]
fn lists_grow_and_join_across_specs() {
    check(
        "uses small: alpha
  -> with boxes: 1
rule one: alpha list -> with small
rule two: beta list -> with beta
rule joined: one -> with two
rule more: joined -> with alpha
rule joined_total: joined -> sum total
rule more_total: more -> sum total
",
        data! {},
        &[("joined_total", "1020 eur"), ("more_total", "1940 eur")],
    );
}

#[test]
fn branches_return_lists_of_different_specs() {
    for (flag, total) in [(false, "920 eur"), (true, "910 eur")] {
        check(
            "data flag: boolean
rule suppliers: alpha list -> with alpha
  unless flag then beta list -> with beta
rule total: suppliers -> sum total
",
            data! {"flag": flag},
            &[("total", total)],
        );
    }
}

/// The definition of the added rows differs from both lists that the branches give.
#[test]
fn a_list_from_branches_of_one_spec_takes_an_instance_of_another() {
    check(
        "data flag: boolean
uses small: alpha
  -> with boxes: 1
rule one: alpha list -> with alpha
rule two: alpha list -> with small
rule picked: one
  unless flag then two
rule total: picked -> with beta -> sum total
",
        data! {"flag": true},
        &[("total", "1020 eur")],
    );
}

#[test]
fn the_type_of_a_list_builds_its_rows_of_values() {
    let rules = "uses a: alpha
  -> with boxes: 2
rule suppliers: beta list
  -> with a, beta
rule total: suppliers -> sum total
";
    check(rules, data! {}, &[("total", "1110 eur")]);
    let source = SUPPLIERS.replace("uses alpha\n  -> with boxes: 10\n", "");
    let engine = load_ok(format!(
        "{source}uses a: alpha\n  -> with boxes: 2\nrule suppliers: alpha list\n  -> with a, beta\n  -> with boxes: 1\nrule total: suppliers -> sum total\n"
    ));
    let answer = evaluate(&engine, "purchase", data! {});
    assert_eq!(value(&answer, "total"), "1220 eur");
}

#[test]
fn a_data_list_takes_an_instance_of_another_spec_in_a_rule() {
    let source = SUPPLIERS.replace("uses alpha\n  -> with boxes: 10\n", "");
    let engine = load_ok(format!(
        "{source}data offers: alpha list\n  -> with boxes: 1\n  -> with boxes: 2\nrule every: offers -> with beta\nrule total: every -> sum total\nrule fee: (every -> find 3).fee\n"
    ));
    let answer = evaluate(&engine, "purchase", data! {});
    assert_eq!(value(&answer, "total"), "1220 eur");
    assert_eq!(value(&answer, "fee"), "7 eur");
}

/// The rows of `offers` are those of the list that the consumer gives.
#[test]
fn a_bound_list_takes_an_instance_of_another_spec() {
    let engine = load_ok(
        "spec alpha
data boxes: number
rule total: boxes * 90

spec beta
data pieces: number
rule kind: 1
rule total: pieces * 9

spec offers
uses beta
  -> with pieces: 100
data lines: alpha list
rule every: lines -> with beta
rule total: every -> sum total

spec purchase
uses offers
  -> with lines: mine
data mine: alpha list
  -> with boxes: 1
rule total: offers.total
",
    );
    let answer = evaluate(&engine, "purchase", data! {});
    assert_eq!(value(&answer, "total"), "990");
}

#[test]
fn a_rule_that_returns_an_instance_is_a_row() {
    for (flag, total) in [(false, "920 eur"), (true, "910 eur")] {
        check(
            "data flag: boolean
rule selected: alpha
  unless flag then beta
rule suppliers: list -> with selected
rule total: suppliers -> sum total
rule fee: selected.fee
rule absent: selected is veto
",
            data! {"flag": flag},
            &[("total", total), ("absent", "false")],
        );
    }
}

/// Members have different positions in the versions, and `other` has more of them.
#[test]
fn rows_have_different_versions_of_a_spec() {
    let items = "spec item 2025-01-01
data n: number
rule fee: n

spec item 2025-06-01
data label: text
data n: number
rule more: 3
rule fee: n * 10

spec other
rule more: 5
rule fee: 100

";
    let pinned = load_ok(format!(
        "{items}spec purchase
uses early: item 2025-01-01
  -> with n: 1
uses late: item 2025-06-01
  -> with n: 2
uses other
rule items: list -> with early, late, other
rule fees: items -> sum fee
"
    ));
    assert_eq!(
        value(&evaluate(&pinned, "purchase", data! {}), "fees"),
        "121"
    );

    let selected = load_ok(format!(
        "{items}spec purchase
data day: date
uses item
  -> effective day
uses other
rule chosen: item
rule chosen_fee: chosen.fee
rule items: list -> with item, other
rule fees: items -> sum fee
"
    ));
    for (day, fee, fees) in [("2025-02-01", "4", "104"), ("2025-07-01", "40", "140")] {
        let answer = evaluate(
            &selected,
            "purchase",
            data! {"day": InputValue::Date(day.into()), "item.n": 4},
        );
        assert_eq!(value(&answer, "chosen_fee"), fee);
        assert_eq!(value(&answer, "fees"), fees);
    }
}

/// An unpinned use has a row definition for every version. Its row counts in the names
/// of the rows after it.
#[test]
fn rows_follow_the_version_in_force() {
    let engine = load_ok(
        "spec item 2025-01-01
rule fee: 1

spec item 2025-06-01
rule more: 3
rule fee: 7

spec other
rule more: 5
rule fee: 100

spec purchase 2025-01-01
uses item
uses other
rule items: list -> with other, item, other
rule fees: items -> sum fee
rule final_item: items -> last
",
    );
    for (date, fees) in [("2025-03-01", "201"), ("2025-08-01", "207")] {
        let answer = engine
            .evaluate("purchase", date, date, data! {})
            .expect("evaluate");
        assert_eq!(value(&answer, "fees"), fees, "{date}");
        assert_eq!(
            instance(&answer, "final_item"),
            ("other".into(), "items.3".into()),
            "{date}"
        );
    }
}

#[test]
fn rows_hold_lists_and_instances_of_different_specs() {
    let engine = load_ok(
        "spec line
data amount: number

spec short_terms
rule days: 3

spec long_terms
rule note: 1
rule days: 4

spec plain
data extra: number
uses terms: short_terms
data lines: line list
  -> with amount: 1
  -> with amount: 2

spec extended
uses terms: long_terms
uses large: line
  -> with amount: 20
data fixed: line list
  -> with amount: 10
rule lines: fixed -> with large

spec purchase
uses plain
uses extended
rule documents: list -> with plain, extended
rule amounts: documents -> sum (lines -> sum amount)
rule all_days: documents -> sum terms.days
rule final_document: documents -> last
rule last_amount: final_document.lines -> sum amount
rule last_terms: final_document.terms
rule last_days: last_terms.days
",
    );
    let answer = evaluate(&engine, "purchase", data! {});
    for (rule, text) in [
        ("amounts", "33"),
        ("all_days", "7"),
        ("last_amount", "30"),
        ("last_days", "4"),
    ] {
        assert_eq!(value(&answer, rule), text, "{rule}");
    }
}

/// Every level holds instances of two specs.
#[test]
fn instances_of_different_specs_hold_instances_of_different_specs() {
    let engine = load_ok(
        "spec one
data n: number
rule v: n

spec two
rule note: 1
rule v: 2

spec first_choice
uses one
  -> with n: 1
uses two
data flag: boolean
rule chosen: one unless flag then two
rule items: list -> with one, two

spec second_choice
uses two
rule note: 1
rule chosen: two
rule items: two list -> with two

spec purchase
uses first_choice
uses second_choice
rule choices: list -> with first_choice, second_choice
rule chosen_sum: choices -> sum chosen.v
rule total: choices -> sum (items -> sum v)
rule direct: (choices -> first).chosen.v
",
    );
    for (flag, chosen, direct) in [(false, "3", "1"), (true, "4", "2")] {
        let answer = evaluate(&engine, "purchase", data! {"first_choice.flag": flag});
        assert_eq!(value(&answer, "chosen_sum"), chosen);
        assert_eq!(value(&answer, "total"), "5");
        assert_eq!(value(&answer, "direct"), direct);
    }
}

/// The checked rows of a keyed list are not at the label of the list itself.
#[test]
fn a_key_of_a_list_inside_rows_is_checked_in_each_spec() {
    let source = |code: &str| {
        format!(
            "spec line
data code: text
data n: number

spec plain
data lines: line list
  -> key code

spec extended
rule note: 1
data lines: line list
  -> key code
  -> with code: \"a\", n: 5
  -> with code: \"{code}\", n: 6

spec purchase
uses plain
uses extended
rule documents: list -> with plain, extended
rule total: documents -> sum (lines -> sum n)
rule found: ((documents -> last).lines -> find \"b\").n
"
        )
    };
    let engine = load_ok(source("b"));
    let rows =
        |second: &str| data! {"plain.lines": [{"code": "a", "n": 1}, {"code": second, "n": 2}]};
    let answer = evaluate(&engine, "purchase", rows("b"));
    assert_eq!(value(&answer, "total"), "14");
    assert_eq!(value(&answer, "found"), "6");
    let answer = evaluate(&engine, "purchase", rows("a"));
    assert_eq!(answer["total"].format(), None);
    assert_eq!(answer["total"].violations().len(), 1);
}

#[test]
fn a_named_row_takes_data_of_its_use_and_of_its_own() {
    let engine = load_ok(
        SUPPLIERS.replace("  -> with pieces: 100\n", "")
            + "rule suppliers: list -> with alpha, beta\nrule total: suppliers -> sum total\n",
    );
    let answer = evaluate(&engine, "purchase", data! {});
    assert_requirement(&answer, "total", Requirement::Present);
    let answer = evaluate(&engine, "purchase", data! {"beta.pieces": 10});
    assert_eq!(value(&answer, "total"), "1011 eur");
    let input = data! {"beta.pieces": 10, "suppliers.2.pieces": 20};
    let answer = evaluate(&engine, "purchase", input);
    assert_eq!(value(&answer, "total"), "1102 eur");
}

#[test]
fn a_name_of_the_consumer_means_its_own_value_when_a_spec_lacks_it() {
    check(
        "data budget: 915 eur
rule suppliers: list -> with alpha, beta
rule within: suppliers -> where total <= budget -> count
",
        data! {},
        &[("within", "1")],
    );
}

#[test]
fn each_row_reports_its_own_spec() {
    let engine = load_ok(with(
        "rule suppliers: list -> with alpha, beta
rule first_supplier: suppliers -> first
rule cheapest: suppliers -> sort total asc -> first
rule price: cheapest.total
",
    ));
    let answer = evaluate(&engine, "purchase", data! {});
    for (rule, spec, row) in [
        ("first_supplier", "alpha", "suppliers.1"),
        ("cheapest", "beta", "suppliers.2"),
    ] {
        assert_eq!(instance(&answer, rule), (spec.into(), row.into()));
    }
    let text = answer["price"].explain().to_string();
    assert!(text.contains("pieces"), "{text}");
}

#[test]
fn a_member_that_is_read_must_be_in_every_spec() {
    let missing = "alpha lacks free_returns required by purchase";
    for rules in [
        "rule suppliers: list -> with alpha, beta\nrule free: suppliers -> where free_returns\n",
        "rule free: list -> with alpha, beta -> where free_returns\n",
        "rule suppliers: list -> with alpha, beta\nrule free: suppliers -> any suppliers.free_returns\n",
        "rule suppliers: list -> with alpha, beta\nrule free: (suppliers -> first).free_returns\n",
        "data flag: boolean\nrule one: alpha\n  unless flag then beta\nrule free: one.free_returns\n",
    ] {
        let error = planning_error(rules);
        assert!(error.contains(missing), "{rules}: {error}");
    }
}

#[test]
fn a_member_that_is_read_has_one_type() {
    let error = planning_error(
        "rule suppliers: list -> with alpha, beta\nrule codes: suppliers -> max code\n",
    );
    assert!(
        error.contains(
            "code is a number in alpha and a text in beta. Reading it from both needs one type"
        ),
        "{error}"
    );
    let error = load_planning_err(
        "spec left
data money: measure
  -> unit eur: 1
rule total: 1 eur

spec right
data amount: measure
  -> unit eur: 1
rule total: 1 eur

spec purchase
uses left
uses right
rule totals: list -> with left, right -> sum total
",
    );
    assert!(
        error.contains("total is a different measure in left and right"),
        "{error}"
    );
}

#[test]
fn a_key_needs_rows_of_one_spec() {
    let mixed = "a list with a key holds instances of one spec. This list holds instances of alpha and beta";
    for rules in [
        "rule suppliers: list -> with alpha, beta -> key quantity\n",
        "rule suppliers: list -> with alpha, beta\nrule keyed: suppliers -> key quantity\n",
        "rule keyed: alpha list -> with alpha -> key quantity\nrule suppliers: keyed -> with beta\n",
        "data flag: boolean\nrule keyed: alpha list -> with alpha -> key quantity\nrule suppliers: keyed\n  unless flag then beta list -> with beta\n",
    ] {
        let error = planning_error(rules);
        assert!(error.contains(mixed), "{rules}: {error}");
    }
    let source = SUPPLIERS.replace("uses alpha\n  -> with boxes: 10\n", "");
    let engine = load_ok(format!(
        "{source}uses small: alpha\n  -> with boxes: 1\nuses large: alpha\n  -> with boxes: 10\nrule suppliers: list -> with small, large -> key boxes\nrule total: (suppliers -> find 10).total\n"
    ));
    assert_eq!(
        value(&evaluate(&engine, "purchase", data! {}), "total"),
        "920 eur"
    );
}

#[test]
fn a_list_without_a_type_names_its_instances() {
    for rules in [
        "rule suppliers: list\n",
        "rule suppliers: list -> count\n",
        "rule suppliers: list -> with 1, 2\n",
        "rule suppliers: list -> with boxes: 2\n",
    ] {
        let error = planning_error(rules);
        assert!(
            error.contains("`list` holds the instances that it names"),
            "{rules}: {error}"
        );
    }
}

#[test]
fn a_row_of_values_needs_a_spec() {
    let error = planning_error(
        "rule suppliers: list -> with alpha, beta\nrule more: suppliers -> with boxes: 2\n",
    );
    assert!(
        error.contains("a row of values needs the spec that it fills"),
        "{error}"
    );
}

#[test]
fn a_typed_list_input_takes_rows_of_its_spec() {
    let error = load_planning_err(&format!(
        "spec offers\nuses alpha\ndata lines: alpha list\nrule rows: lines -> count\n{SUPPLIERS}uses offers\n  -> with lines: suppliers\nrule suppliers: list -> with alpha, beta\nrule rows: offers.rows\n"
    ));
    assert!(
        error.contains(
            "lines takes instances of alpha. suppliers holds instances of alpha and beta"
        ),
        "{error}"
    );
}

#[test]
fn values_and_instances_do_not_share_a_list() {
    for rules in [
        "rule mixed: number list -> with alpha\n",
        "data numbers: number list\nrule mixed: numbers -> with alpha\n",
        "rule mixed: list -> with alpha, 2\n",
    ] {
        let error = planning_error(rules);
        assert!(
            error.contains("list item has the wrong type"),
            "{rules}: {error}"
        );
    }
}

#[test]
fn a_circular_list_is_a_cycle() {
    for rules in [
        "rule one: list -> with alpha -> with two\nrule two: one\n",
        "rule one: two\nrule two: one\n  unless false then alpha\n",
    ] {
        crate::document::planning_cycle(with(rules).as_str());
    }
}

#[test]
fn a_list_without_a_type_keeps_its_layout() {
    let source = "spec purchase

uses alpha

uses beta

rule suppliers:
  list
    -> with alpha, beta

rule cheapest:
  list
    -> with alpha, beta
    -> sort total asc
    -> first

rule rows:
  1
  unless list -> with alpha, beta -> count > 1 then 2
";
    let formatted = lemma_engine::formatting::format_source(
        source,
        lemma_engine::parsing::source::SourceType::Volatile,
    )
    .expect("format");
    assert_eq!(formatted, source);
}
