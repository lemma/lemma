//! Named instances and lists that a spec gives to a list of another spec, while the
//! row spec or the receiving spec has versions.

use crate::lists::*;
use lemma_engine::{data, Engine};

const VAN: &str = "spec van
data payload: 1
rule cost: 95 * payload

spec van 2027
data payload: 1
rule cost: 200 * payload

";
const BUS: &str = "spec bus
uses van
data vehicles: van list
rule total: vehicles -> sum cost

";
const BUSES: &str = "spec bus
uses van
data vehicles: van list
rule total: vehicles -> sum cost

spec bus 2027
uses van
data vehicles: van list
rule total: (vehicles -> sum cost) * 2

";
const INSTANCES: &str = "spec fleet
uses a: van
  -> with payload: 2
uses b: van
";

fn total(engine: &Engine, spec: &str, year: i32, data: Data) -> String {
    let date = crate::temporal::date(year, 3, 15);
    value(&engine.evaluate(spec, &date, &date, data).unwrap(), "total")
}

/// The total of `fleet` in 2026 and in 2027.
fn check(source: &str, data: fn() -> Data, expected: [&str; 2]) {
    let engine = load_ok(source);
    for (year, expected) in [2026, 2027].into_iter().zip(expected) {
        assert_eq!(
            total(&engine, "fleet", year, data()),
            expected,
            "{year}: {source}"
        );
    }
}

#[test]
fn named_instances_fill_a_list_in_every_version() {
    for (specs, one, two) in [
        (format!("{VAN}{BUS}"), ["190", "400"], ["285", "600"]),
        (format!("{VAN}{BUSES}"), ["190", "800"], ["285", "1200"]),
        (
            format!("spec van\ndata payload: 1\nrule cost: 95 * payload\n\n{BUSES}"),
            ["190", "380"],
            ["285", "570"],
        ),
    ] {
        for (rows, expected) in [("a", one), ("a, b", two)] {
            let fleet =
                format!("{INSTANCES}uses bus\n  -> with vehicles: {rows}\nrule total: bus.total\n");
            check(&format!("{specs}{fleet}"), Data::new, expected);
        }
        check(
            &format!("{specs}{INSTANCES}uses bus\n  -> with vehicles: chosen\nuses van\nrule chosen: van list -> add a, b\nrule total: bus.total\n"),
            Data::new,
            two,
        );
    }
}

#[test]
fn a_supplied_list_fills_a_list_in_every_version() {
    let mine = || data! {"mine": [{"payload": 3}]};
    for (specs, expected) in [
        (format!("{VAN}{BUS}"), ["285", "600"]),
        (format!("{VAN}{BUSES}"), ["285", "1200"]),
    ] {
        check(
            &format!("{specs}spec fleet\nuses van\ndata mine: van list\nuses bus\n  -> with vehicles: mine\nrule total: bus.total\n"),
            mine,
            expected,
        );
    }
}

#[test]
fn a_list_of_the_spec_itself_names_instances_in_every_version() {
    let source = format!(
        "{VAN}{INSTANCES}uses van\ndata mine: van list\n  -> add a, b\nrule total: mine -> sum cost\n"
    );
    check(&source, Data::new, ["285", "600"]);
    check(&source, || data! {"mine": [{"payload": 3}]}, ["285", "600"]);
    check(&source, || data! {"b.payload": 4}, ["570", "1200"]);
}

#[test]
fn the_list_can_be_inside_an_import_of_the_import() {
    check(
        &format!("{VAN}{BUSES}spec wrap\nuses bus\nrule total: bus.total\n\n{INSTANCES}uses wrap\n  -> with bus.vehicles: a, b\nrule total: wrap.total\n"),
        Data::new,
        ["285", "1200"],
    );
}

#[test]
fn a_consumer_of_the_spec_reads_the_version_of_its_own_period() {
    let engine = load_ok(format!(
        "{VAN}{BUSES}{INSTANCES}uses bus\n  -> with vehicles: a\nrule total: bus.total\n\nspec company\nuses fleet\nrule total: fleet.total\n"
    ));
    assert_eq!(total(&engine, "company", 2026, Data::new()), "190");
    assert_eq!(total(&engine, "company", 2027, Data::new()), "800");
}

#[test]
fn the_versions_of_the_consumer_and_its_imports_start_at_different_dates() {
    let engine = load_ok(format!(
        "{VAN}{BUS}{INSTANCES}uses bus\n  -> with vehicles: a\nrule total: bus.total\n\nspec fleet 2028\nuses a: van\n  -> with payload: 3\nuses bus\n  -> with vehicles: a\nrule total: bus.total\n"
    ));
    for (year, expected) in [(2026, "190"), (2027, "400"), (2028, "600")] {
        assert_eq!(total(&engine, "fleet", year, Data::new()), expected);
    }
}

#[test]
fn a_fixed_version_keeps_its_rows() {
    check(
        &format!("{VAN}{BUSES}spec fleet\nuses a: van 2026\nuses bus 2026\n  -> with vehicles: a\nrule total: bus.total\n"),
        Data::new,
        ["95", "95"],
    );
}

#[test]
fn a_date_in_the_data_selects_the_version_of_an_import_beside_the_list() {
    check(
        &format!("{VAN}{BUS}{INSTANCES}data day: date\nuses later: van\n  -> effective day\nuses bus\n  -> with vehicles: a\nrule total: bus.total + later.cost\n"),
        || data! {"day": InputValue::Date("2027-05-01".into())},
        ["390", "600"],
    );
}

#[test]
fn template_bindings_and_keys_apply_in_every_version() {
    let van = "spec van
data payload: number
data plate: text
rule cost: 95 * payload

spec van 2027
data payload: number
data plate: text
rule cost: 200 * payload

";
    check(
        &format!("{van}spec bus\nuses van\n  -> with payload: 3\ndata vehicles: van list\nrule total: vehicles -> sum cost\n\nspec fleet\nuses a: van\nuses bus\n  -> with vehicles: a\nrule total: bus.total\n"),
        Data::new,
        ["285", "600"],
    );
    check(
        &format!("{van}spec bus\nuses van\ndata vehicles: van list\n  -> key plate\nrule total: (vehicles -> find \"x\").cost\n\nspec fleet\nuses a: van\n  -> with payload: 3, plate: \"x\"\nuses bus\n  -> with vehicles: a\nrule total: bus.total\n"),
        Data::new,
        ["285", "600"],
    );
}

#[test]
fn a_list_of_the_specs_own_kind_takes_instances_in_every_version() {
    check(
        "spec node
data own: number
data kids: node list
rule cost: own * 100 + (kids -> sum cost)

spec node 2027
data own: number
data kids: node list
rule cost: own * 200 + (kids -> sum cost)

spec fleet
uses leaf: node
  -> with own: 1
uses outer: node
  -> with own: 2
  -> with kids: leaf
rule total: outer.cost
",
        Data::new,
        ["300", "600"],
    );
}

#[test]
fn a_global_input_is_supplied_once() {
    check(
        &format!("spec rates\ndata factor: number\n\nspec van\nuses global rates\nrule cost: 95 * rates.factor\n\nspec van 2027\nuses global rates\nrule cost: 200 * rates.factor\n\n{BUS}spec fleet\nuses a: van\nuses bus\n  -> with vehicles: a\nrule total: bus.total\n"),
        || data! {"rates.factor": 2},
        ["190", "400"],
    );
}

#[test]
fn rows_of_a_rule_give_a_list_in_every_version() {
    check(
        &format!("{VAN}{BUSES}{INSTANCES}uses van\nrule chosen: van list -> add a, b\nuses bus\nrule buses: bus list -> add vehicles: chosen\nrule total: buses -> sum total\n"),
        Data::new,
        ["285", "1200"],
    );
}

/// Giving rows to one import does not hide that another import changes.
#[test]
fn every_version_of_an_import_still_needs_the_same_members() {
    let fleet = format!("{VAN}{BUS}{INSTANCES}uses tariff\nuses bus\n  -> with vehicles: a\n");
    let common = "The selected versions need a common data type for the result";
    for (rule, first, second, expected) in [
        ("rate", "rule rate: 5", "rule rate: \"free\"", common),
        (
            "rate",
            "rule rate: 5",
            "rule other: 5",
            "has no property 'rate' required by 'fleet'",
        ),
        (
            "rate",
            "data rate: number\n  -> maximum 5",
            "data rate: number\n  -> maximum 10",
            "fleet requires common constraints on rate",
        ),
        (
            "rate",
            "data money: measure\n  -> unit eur 1\ndata rate: 5 eur",
            "data money: measure\n  -> unit usd 1\ndata rate: 5 usd",
            common,
        ),
    ] {
        let error = load_planning_err(&format!(
            "{fleet}rule shown: tariff.{rule}\n\nspec tariff\n{first}\n\nspec tariff 2027\n{second}\n"
        ));
        assert!(error.contains(expected), "{error}");
    }
}

#[test]
fn matching_rows_pass_their_own_payload_and_leave_the_template_unused() {
    let engine = load_ok(
        "spec van
data payload: number
rule cost: 95 * payload
spec bus
uses van
data vehicles: van list
rule total: vehicles -> sum cost
spec fleet
uses a: van -> with payload: 2
uses b: van -> with payload: 3
uses bus -> with vehicles: a, b
rule total: bus.total",
    );
    assert_eq!(total(&engine, "fleet", 2026, Data::new()), "475");
}

#[test]
fn rows_from_a_different_version_cannot_fill_the_list() {
    for source in [
        "uses a: van 2027",
        "uses a: van",
        "uses template: van\ndata a: template list",
        "uses template: van 2027\ndata a: template list",
    ] {
        let error = load_planning_err(&format!("{VAN}{BUS}spec fleet\n{source}\nuses bus 2026 -> with vehicles: a\nrule total: bus.total"));
        assert!(
            error.ends_with("The row spec or key does not match the receiving list."),
            "{error}"
        );
    }
}

#[test]
fn adding_a_missing_row_spec_and_then_a_version_matches_a_fresh_plan() {
    let fleet =
        format!("{BUS}{INSTANCES}uses bus\n  -> with vehicles: a, b\nrule total: bus.total\n");
    let mut engine = Engine::new();
    engine.load(("fleet.lemma", fleet.as_str())).unwrap();
    assert!(engine.plan("fleet").is_err());
    let (first, later) = VAN.split_once("\n\n").unwrap();
    engine.load(("van.lemma", first)).unwrap();
    assert_eq!(total(&engine, "fleet", 2027, Data::new()), "285");
    engine.load(("van-2027.lemma", later)).unwrap();
    let fresh = load_ok(format!("{VAN}{fleet}"));
    for (year, expected) in [(2026, "285"), (2027, "600")] {
        assert_eq!(total(&engine, "fleet", year, Data::new()), expected);
        assert_eq!(total(&fresh, "fleet", year, Data::new()), expected);
    }
}
