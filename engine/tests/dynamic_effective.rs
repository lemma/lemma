#![cfg(feature = "compiler")]

//! `uses … -> effective <date>` selects a temporal dependency body from data.

#[path = "support/document.rs"]
pub mod document;

use document::load_ok as load;
use lemma_engine::{
    data,
    parsing::{CommandArg, DataValue, ParsedValue, TypeConstraintCommand},
    Engine, InputValue, Outcome, Requirement,
};

fn assert_violation(outcome: &Outcome, path: &str, requirement: Requirement) {
    let causes = outcome.violations();
    let [cause] = causes.as_slice() else {
        panic!("expected a single violation for {path}: {outcome:?}")
    };
    assert_eq!(cause.path, path, "{causes:?}");
    assert_eq!(cause.requirement, requirement);
}

fn code_options(engine: &Engine, name: &str, selection: &str) -> Vec<String> {
    let plan = engine.plan(name).unwrap();
    let code = plan
        .show(selection)
        .unwrap()
        .declaration
        .data
        .iter()
        .find(|field| field.reference.name == "code")
        .expect("code");
    let DataValue::Definition {
        constraints: Some(constraints),
        ..
    } = &code.value
    else {
        panic!("code options")
    };
    constraints
        .iter()
        .filter(|c| c.command == TypeConstraintCommand::Option)
        .map(|c| {
            let [CommandArg::Literal(ParsedValue::Text(option))] = c.args.as_slice() else {
                panic!("text option")
            };
            option.clone()
        })
        .collect()
}
#[test]
fn parse_effective_on_uses() {
    let source = r#"
spec alpha2 2020-01-01
data code: text
  -> option "NL"
rule name: "Netherlands"

spec intake
data birth_date: date
data birth_country: text
uses iso: alpha2
  -> effective birth_date
  -> with code: birth_country
rule birth_country_name: iso.name
"#;
    let engine = load(source);
    let response = engine
        .evaluate(
            "intake",
            "2024-01-01",
            "2024-01-01",
            data! {"birth_date":InputValue::Date("2021-06-01".into()),"birth_country":"NL"},
        )
        .unwrap();
    assert_eq!(
        response["birth_country_name"].format().unwrap(),
        "Netherlands"
    );
}

#[test]
fn dynamic_effective_selects_version_by_pin_date() {
    let source = r#"
spec alpha2 2020-01-01
data code: text
  -> option "NL"
  -> option "CS"
rule name:
  veto "unknown"
  unless code is "NL" then "Netherlands"
  unless code is "CS" then "Serbia and Montenegro"

spec alpha2 2023-01-01
data code: text
  -> option "NL"
  -> option "RS"
rule name:
  veto "unknown"
  unless code is "NL" then "Netherlands"
  unless code is "RS" then "Serbia"

spec intake
data birth_date: date
data birth_country: text
uses iso: alpha2
  -> effective birth_date
  -> with code: birth_country
rule birth_country_name: iso.name
"#;
    let engine = load(source);
    let early = engine
        .evaluate(
            "intake",
            "2024-06-01",
            "2024-06-01",
            data! {"birth_date":InputValue::Date("2021-06-01".into()),"birth_country":"CS"},
        )
        .unwrap();
    assert_eq!(
        early["birth_country_name"].format().unwrap(),
        "Serbia and Montenegro"
    );

    let late = engine
        .evaluate(
            "intake",
            "2024-06-01",
            "2024-06-01",
            data! {"birth_date":InputValue::Date("2023-06-01".into()),"birth_country":"RS"},
        )
        .unwrap();
    assert_eq!(late["birth_country_name"].format().unwrap(), "Serbia");

    let wrong_code = engine
        .evaluate(
            "intake",
            "2024-06-01",
            "2024-06-01",
            data! {"birth_date":InputValue::Date("2023-06-01".into()),"birth_country":"CS"},
        )
        .unwrap();
    assert_violation(
        &wrong_code["birth_country_name"],
        "iso.code",
        Requirement::Options,
    );

    let before = engine
        .evaluate(
            "intake",
            "2024-06-01",
            "2024-06-01",
            data! {"birth_date":InputValue::Date("2019-01-01".into()),"birth_country":"NL"},
        )
        .unwrap();
    assert_violation(&before["birth_country_name"], "iso", Requirement::Stated);
}

#[test]
fn reject_literal_pin_with_effective() {
    let err = document::load_err(
        r#"
spec alpha2 2020-01-01
data code: text

spec intake
data birth_date: date
uses iso: alpha2 2020-01-01
  -> effective birth_date
"#,
    );
    assert_eq!(err,"source-1.lemma:8:6: Cannot combine a literal effective pin on the `uses` target with `-> effective`. Remove the date after the spec name, or remove `-> effective`.");
}

#[test]
fn reject_two_effective_commands() {
    let err = document::load_err(
        r#"
spec alpha2 2020-01-01
data code: text

spec intake
data birth_date: date
data other_date: date
uses iso: alpha2
  -> effective birth_date
  -> effective other_date
"#,
    );
    assert_eq!(err,"source-1.lemma:10:6: A `uses` block may have at most one `-> effective`. Remove the extra `-> effective` line.");
}

#[test]
fn reject_effective_as_data_name() {
    let err = document::load_err(
        r#"
spec intake
data effective: date
"#,
    );
    assert_eq!(err,"source-1.lemma:3:6: 'effective' is a reserved keyword and cannot be used as a name Choose a different name that is not a reserved keyword");
}

#[test]
fn dynamic_effective_consumer_not_split_by_dependency_versions() {
    // Unpinned uses of alpha2 would plan separate slices at 2020 and 2023 and
    // reject option drift. With -> effective, the consumer stays one plan that
    // still works on both sides of the dependency boundary for the same pin.
    let source = r#"
spec alpha2 2020-01-01
data code: text
  -> option "NL"
  -> option "CS"
rule name:
  veto "unknown"
  unless code is "NL" then "Netherlands"
  unless code is "CS" then "Serbia and Montenegro"

spec alpha2 2023-01-01
data code: text
  -> option "NL"
  -> option "RS"
rule name:
  veto "unknown"
  unless code is "NL" then "Netherlands"
  unless code is "RS" then "Serbia"

spec intake
data birth_date: date
data birth_country: text
uses iso: alpha2
  -> effective birth_date
  -> with code: birth_country
rule birth_country_name: iso.name
"#;
    let engine = load(source);
    let inputs = || data! {"birth_date":InputValue::Date("2021-06-01".into()),"birth_country":"CS"};
    let before_boundary = engine
        .evaluate("intake", "2021-06-01", "2021-06-01", inputs())
        .unwrap();
    let after_boundary = engine
        .evaluate("intake", "2024-06-01", "2024-06-01", inputs())
        .unwrap();
    assert_eq!(
        before_boundary["birth_country_name"].format().unwrap(),
        "Serbia and Montenegro"
    );
    assert_eq!(
        after_boundary["birth_country_name"].format().unwrap(),
        "Serbia and Montenegro"
    );
}

#[test]
fn option_only_drift_allowed_for_dynamic_effective() {
    let source = r#"
spec alpha2 2020-01-01
data code: text
  -> option "NL"
  -> help "country"
rule name: "old"

spec alpha2 2023-01-01
data code: text
  -> option "NL"
  -> option "RS"
  -> help "country"
rule name: "new"

spec intake
data birth_date: date
uses iso: alpha2
  -> effective birth_date
rule label: iso.name
"#;
    document::load_ok(source);
}

#[test]
fn cycle_through_effective_pin_is_error() {
    let err = document::load_err(
        r#"
spec alpha2 2020-01-01
data code: text
data as_of: date

spec intake
data fallback: date
uses iso: alpha2
  -> effective chosen
  -> with code: "NL"
  -> with as_of: fallback
rule chosen: iso.as_of
"#,
    );
    assert_eq!(err,"Circular dependency (rules: chosen) at source-1.lemma:90..175 at source-1.lemma:90..175 at source-1.lemma:189..198 at source-1.lemma:189..198");
}

#[test]
fn binding_slot_missing_on_one_version_is_error() {
    let err = document::load_err(
        r#"
spec alpha2 2020-01-01
data code: text
data label: text

spec alpha2 2023-01-01
data code: text

spec intake
data birth_date: date
uses iso: alpha2
  -> effective birth_date
  -> with label: "x"
"#,
    );
    assert_eq!(
        err,
        "source-1.lemma:180..195: unknown input label on alpha2 effective 2023-01-01T00:00:00Z"
    );
}

#[test]
fn adding_dependency_version_rebuilds_dynamic_effective_consumer() {
    let mut engine = Engine::new();
    engine
        .load((
            "alpha2.lemma",
            r#"
spec alpha2 2020-01-01
data code: text
  -> option "NL"
rule name: "Netherlands"
"#,
        ))
        .unwrap();
    engine
        .load((
            "intake.lemma",
            r#"
spec intake
data birth_date: date
data birth_country: text
uses iso: alpha2
  -> effective birth_date
  -> with code: birth_country
rule birth_country_name: iso.name
"#,
        ))
        .unwrap();
    engine
        .replace(
            "alpha2.lemma",
            r#"
spec alpha2 2020-01-01
data code: text
  -> option "NL"
  -> option "CS"
rule name:
  veto "unknown"
  unless code is "NL" then "Netherlands"
  unless code is "CS" then "Serbia and Montenegro"

spec alpha2 2023-01-01
data code: text
  -> option "NL"
  -> option "RS"
rule name:
  veto "unknown"
  unless code is "NL" then "Netherlands"
  unless code is "RS" then "Serbia"
"#,
        )
        .unwrap();
    let late = engine
        .evaluate(
            "intake",
            "2024-06-01",
            "2024-06-01",
            data! {"birth_date":InputValue::Date("2023-06-01".into()),"birth_country":"RS"},
        )
        .unwrap();
    assert_eq!(late["birth_country_name"].format().unwrap(), "Serbia");
}

#[test]
fn help_drift_preserves_input_type_for_dynamic_effective() {
    let engine = load(
        r#"
spec alpha2 2020-01-01
data code: text
  -> help "a"
rule name: "old"

spec alpha2 2023-01-01
data code: text
  -> help "b"
rule name: "new"

spec intake
data birth_date: date
uses iso: alpha2
  -> effective birth_date
rule label: iso.code
"#,
    );
    for pin in ["2021-01-01", "2024-01-01"] {
        let response = engine
            .evaluate(
                "intake",
                "2024-06-01",
                "2024-06-01",
                data! {"birth_date":InputValue::Date(pin.into()),"iso.code":"NL"},
            )
            .unwrap();
        assert_eq!(response["label"].format(), Some("NL"));
    }
}

#[test]
fn dynamic_effective_type_path_unions_option_values() {
    let source = r#"
spec alpha2 2020-01-01
data code: text
  -> option "NL"
  -> option "CS"
rule name:
  veto "unknown"
  unless code is "NL" then "Netherlands"
  unless code is "CS" then "Serbia and Montenegro"

spec alpha2 2023-01-01
data code: text
  -> option "NL"
  -> option "RS"
rule name:
  veto "unknown"
  unless code is "NL" then "Netherlands"
  unless code is "RS" then "Serbia"

spec intake
data birth_date: date
uses iso: alpha2
  -> effective birth_date
  -> with code: birth_country
data birth_country: iso.code
rule birth_country_name: iso.name
"#;
    let engine = load(source);
    // Without birth_country, missing_data_options must list the union so either
    // era's codes are promptable before the pin selects a body.
    let missing = engine
        .evaluate(
            "intake",
            "2024-06-01",
            "2024-06-01",
            data! {"birth_date":InputValue::Date("2021-06-01".into())},
        )
        .unwrap();
    assert_violation(
        &missing["birth_country_name"],
        "birth_country",
        Requirement::Present,
    );
    let options: std::collections::BTreeSet<_> = ["2021", "2023"]
        .into_iter()
        .flat_map(|selection| code_options(&engine, "alpha2", selection))
        .collect();
    assert_eq!(options.into_iter().collect::<Vec<_>>(), ["CS", "NL", "RS"]);
    let early = engine
        .evaluate(
            "intake",
            "2024-06-01",
            "2024-06-01",
            data! {"birth_date":InputValue::Date("2021-06-01".into()),"birth_country":"CS"},
        )
        .unwrap();
    assert_eq!(
        early["birth_country_name"].format().unwrap(),
        "Serbia and Montenegro"
    );

    let late = engine
        .evaluate(
            "intake",
            "2024-06-01",
            "2024-06-01",
            data! {"birth_date":InputValue::Date("2023-06-01".into()),"birth_country":"RS"},
        )
        .unwrap();
    assert_eq!(late["birth_country_name"].format().unwrap(), "Serbia");

    let wrong_for_selected = engine
        .evaluate(
            "intake",
            "2024-06-01",
            "2024-06-01",
            data! {"birth_date":InputValue::Date("2023-06-01".into()),"birth_country":"CS"},
        )
        .unwrap();
    assert_violation(
        &wrong_for_selected["birth_country_name"],
        "birth_country",
        Requirement::Options,
    );
}

#[test]
fn dynamic_effective_type_path_resolves_each_versions_options_rule() {
    let engine = load(
        r#"
spec alpha2 2020-01-01
data codes: text list
rule offered:
  codes
data code: text
  -> options offered

spec alpha2 2023-01-01
data codes: text list
rule other_offered:
  codes
data code: text
  -> options other_offered

spec intake
data birth_date: date
uses iso: alpha2
  -> effective birth_date
data birth_country: iso.code
"#,
    );
    let plan = engine.plan("intake").unwrap();
    for pin in ["2021-01-01", "2024-01-01"] {
        let response=plan.evaluate("2024-06-01", "2024-06-01", data!{"birth_date":InputValue::Date(pin.into()),"birth_country":"NL","iso.codes":["NL"]}).unwrap();
        assert_eq!(response["birth_country"].format(), Some("NL"));
        let wrong=plan.evaluate("2024-06-01", "2024-06-01", data!{"birth_date":InputValue::Date(pin.into()),"birth_country":"RS","iso.codes":["NL"]}).unwrap();
        assert_violation(
            &wrong["birth_country"],
            "birth_country",
            Requirement::Options,
        );
    }
}
const TARIEF_FIELDS_DIFFER: &str = r#"
spec tarief 2020-01-01

data btw: ratio

rule bedrag:
  100 * btw


spec tarief 2023-01-01

data btw_laag: ratio

rule bedrag:
  100 * btw_laag


spec bon

data peildatum: date

uses t: tarief
  -> effective peildatum

rule bedrag:
  t.bedrag
"#;

/// Bodies with different data: Show lists the data of every body the pin can select.

#[test]
fn show_lists_data_of_every_selectable_body() {
    let engine = load(TARIEF_FIELDS_DIFFER);
    let plan = engine.plan("bon").unwrap();
    let mut inputs = lemma_engine::Data::new();
    for input in ["peildatum", "t.btw", "t.btw_laag"] {
        inputs.insert(
            input,
            if input.ends_with("peildatum") {
                InputValue::Date("2021-01-01".into())
            } else {
                InputValue::Percent(10.into())
            },
        );
    }
    let answer = plan
        .evaluate("2024-06-01", "2024-06-01", inputs)
        .expect("all selectable inputs are admitted");
    assert_eq!(answer["bedrag"], 10);
}

// A dotted key under a `-> effective` slot is data of every body that has the field;
// the body the pin selects reads it, and its missing data is named by that body.
#[test]
fn dotted_data_reaches_the_selected_body() {
    let engine = load(TARIEF_FIELDS_DIFFER);
    let early = engine.evaluate("bon","2024-06-01","2024-06-01", data!{"peildatum":InputValue::Date("2021-01-01".into()),"t.btw":InputValue::Percent(21.into()),"t.btw_laag":InputValue::Percent(9.into())}).unwrap();
    assert_eq!(early["bedrag"].format().unwrap(), "21");
    let late = engine.evaluate("bon","2024-06-01","2024-06-01", data!{"peildatum":InputValue::Date("2024-01-01".into()),"t.btw":InputValue::Percent(21.into()),"t.btw_laag":InputValue::Percent(9.into())}).unwrap();
    assert_eq!(late["bedrag"].format().unwrap(), "9");
    let missing = engine
        .evaluate(
            "bon",
            "2024-06-01",
            "2024-06-01",
            data! {"peildatum":InputValue::Date("2024-01-01".into())},
        )
        .unwrap();
    assert_violation(&missing["bedrag"], "t.btw_laag", Requirement::Present);
}

const NESTED_PIN: &str = r#"
spec tarief 2020-01-01

data btw: ratio

rule bedrag:
  100 * btw


spec tarief 2023-01-01

data btw: ratio

rule bedrag:
  200 * btw


spec regel

data peildatum: date

uses t: tarief
  -> effective peildatum

rule bedrag:
  t.bedrag


spec bon

uses vroeg: regel
  -> with peildatum: 2021-01-01

uses laat: regel
  -> with peildatum: 2024-01-01

uses open: regel

rule vroeg_bedrag:
  vroeg.bedrag

rule laat_bedrag:
  laat.bedrag

rule open_bedrag:
  open.bedrag
"#;

/// A `-> effective` slot of a used spec selects its body per instance, from that
/// instance's own pin.

#[test]
fn nested_pin_selects_per_instance() {
    let engine = load(NESTED_PIN);
    let response = engine.evaluate("bon","2024-06-01","2024-06-01", data!{"vroeg.t.btw":InputValue::Percent(10.into()),"laat.t.btw":InputValue::Percent(10.into()),"open.t.btw":InputValue::Percent(10.into()),"open.peildatum":InputValue::Date("2024-01-01".into())}).unwrap();
    assert_eq!(response["vroeg_bedrag"].format().unwrap(), "10");
    assert_eq!(response["laat_bedrag"].format().unwrap(), "20");
    assert_eq!(response["open_bedrag"].format().unwrap(), "20");
}

// A nested pin left unset is missing data of that instance.
#[test]
fn nested_unset_pin_is_missing_data() {
    let engine = load(NESTED_PIN);
    let response = engine.evaluate("bon","2024-06-01","2024-06-01", data!{"vroeg.t.btw":InputValue::Percent(10.into()),"laat.t.btw":InputValue::Percent(10.into())}).unwrap();
    assert_violation(
        &response["open_bedrag"],
        "open.peildatum",
        Requirement::Present,
    );
}

// One level down, Show lists the pin of the used spec and the data of every body.
#[test]
fn show_lists_nested_pin_and_every_body() {
    let engine = load(
        TARIEF_FIELDS_DIFFER.replace(
            "spec bon\n\ndata peildatum: date\n\nuses t: tarief\n  -> effective peildatum\n\nrule bedrag:\n  t.bedrag\n",
            "spec regel\n\ndata peildatum: date\n\nuses t: tarief\n  -> effective peildatum\n\nrule bedrag:\n  t.bedrag\n\n\nspec bon\n\nuses r: regel\n\nrule bedrag:\n  r.bedrag\n",
        ),
    );
    let plan = engine.plan("bon").unwrap();
    let mut inputs = lemma_engine::Data::new();
    for input in ["r.peildatum", "r.t.btw", "r.t.btw_laag"] {
        inputs.insert(
            input,
            if input.ends_with("peildatum") {
                InputValue::Date("2021-01-01".into())
            } else {
                InputValue::Percent(10.into())
            },
        );
    }
    let answer = plan
        .evaluate("2024-06-01", "2024-06-01", inputs)
        .expect("all selectable inputs are admitted");
    assert_eq!(answer["bedrag"], 10);
}

// Run-data rows of a list field under a `-> effective` slot reach the selected body.
#[test]
fn list_data_reaches_the_selected_body() {
    let engine = load(
        r#"
spec regel

data bedrag: number


spec tarief 2020-01-01

uses regel

data regels: regel list

rule totaal:
  regels -> sum regels.bedrag


spec tarief 2023-01-01

uses regel

data regels: regel list

rule totaal:
  regels -> sum regels.bedrag

rule aantal:
  regels -> count


spec bon

data peildatum: date

uses t: tarief
  -> effective peildatum

rule totaal:
  t.totaal
"#,
    );
    for peildatum in ["2021-01-01", "2024-01-01"] {
        let response=engine.evaluate("bon","2024-06-01","2024-06-01", data!{"peildatum":InputValue::Date(peildatum.into()),"t.regels":[{"bedrag":3},{"bedrag":4}]}).unwrap();
        assert_eq!(
            response["totaal"].format().unwrap(),
            "7",
            "peildatum {peildatum}"
        );
    }
}

const NESTED_OPTIONS: &str = r#"
spec tarief 2020-01-01

data code: text
  -> option "laag"
  -> option "hoog"

rule bedrag:
  1
  unless code is "hoog" then 2


spec tarief 2023-01-01

data code: text
  -> option "laag"
  -> option "hoog"
  -> option "nul"

rule bedrag:
  10
  unless code is "hoog" then 20


spec regel

data peildatum: date

uses t: tarief
  -> effective peildatum

rule bedrag:
  t.bedrag
"#;

/// A missing field under a nested `-> effective` slot offers the options of the body
/// that slot's own pin selected.

#[test]
fn missing_field_under_a_nested_effective_slot_offers_its_options() {
    let engine = load(format!(
        "{NESTED_OPTIONS}\n\nspec bon 2026-01-01\n\nuses open: regel\n  -> with peildatum: 2024-01-01\n\nrule bedrag:\n  open.bedrag\n"
    ));
    let response = engine
        .evaluate("bon", "2026-06-01", "2026-06-01", data! {})
        .unwrap();
    assert_violation(&response["bedrag"], "open.t.code", Requirement::Present);
    assert_eq!(
        code_options(&engine, "tarief", "2024"),
        ["laag", "hoog", "nul"]
    );
}

// A missing field of a global with several bodies offers the options of the body a
// `-> effective` slot read.
#[test]
fn missing_field_of_a_global_with_several_bodies_offers_the_read_body_options() {
    let source = NESTED_OPTIONS.replace("spec tarief ", "global spec tarief ");
    let engine = load(format!(
        "{source}\n\nspec bon 2026-01-01\n\nuses open: regel\n  -> with peildatum: 2021-01-01\n\nrule bedrag:\n  open.bedrag\n"
    ));
    let response = engine
        .evaluate("bon", "2026-06-01", "2026-06-01", data! {})
        .unwrap();
    assert_violation(
        &response["bedrag"],
        "tarief@63713433600000000.code",
        Requirement::Present,
    );
    assert_eq!(code_options(&engine, "tarief", "2021"), ["laag", "hoog"]);
}

// Explaining a rule that reads a slot pinned to a rule whose data is missing reports the
// missing data: the pin's failure is the slot's value.
#[test]
fn explain_with_a_rule_pin_missing_its_data_reports_the_data() {
    let source = r#"
spec rate 2020-01-01
data base: number
rule amount: base * 2

spec rate 2023-01-01
data base: number
rule amount: base * 3

spec holder
data when: date
rule chosen: when
uses by_rule: rate
  -> effective chosen
  -> with base: 7
rule from_rule: by_rule.amount
"#;
    let engine = load(source);
    let answer = engine
        .evaluate("holder", "2024-06-01", "2024-06-01", data! {})
        .unwrap();
    assert_violation(&answer["from_rule"], "when", Requirement::Present);
    let sources = answer["from_rule"].explain().root().unwrap().violations();
    assert_eq!(sources.len(), 1);
    assert_eq!(sources[0].path, "when");
    assert_eq!(sources[0].requirement, Requirement::Present);
}

const PIN_WITH_OPTIONS_RULE: &str = r#"
spec rate 2020-01-01
data base: number
rule amount: base * 2

spec rate 2023-01-01
data base: number
rule amount: base * 3

spec holder
data dates: date list
  -> with 2020-01-01
  -> with 2023-01-01
rule allowed: dates
data when: date
  -> options allowed
uses r: rate
  -> effective when
  -> with base: 5
rule checked: r.amount

spec outer
uses h: holder
  -> with when: 2022-06-01
rule through: h.checked
"#;

/// A pin date outside its options rule's list selects no body: the read vetoes with the
/// options failure, as a direct read of the date does.

#[test]
fn effective_pin_outside_its_options_rule_vetoes() {
    let engine = load(PIN_WITH_OPTIONS_RULE);
    let outside = engine
        .evaluate(
            "holder",
            "2024-06-01",
            "2024-06-01",
            data! {"when":InputValue::Date("2022-06-01".into())},
        )
        .unwrap();
    assert_violation(&outside["checked"], "when", Requirement::Options);
    let listed = engine
        .evaluate(
            "holder",
            "2024-06-01",
            "2024-06-01",
            data! {"when":InputValue::Date("2023-01-01".into())},
        )
        .unwrap();
    assert_eq!(listed["checked"].format().unwrap(), "15");
}

// The same check holds for a nested instance, whose pin is bound by its consumer.
#[test]
fn nested_effective_pin_outside_its_options_rule_vetoes() {
    let engine = load(PIN_WITH_OPTIONS_RULE);
    let response = engine
        .evaluate("outer", "2024-06-01", "2024-06-01", data! {})
        .unwrap();
    assert_violation(&response["through"], "h.when", Requirement::Options);
}

fn versioned_fx(first: &str, second: &str, consumer: &str) -> String {
    format!(
        "spec fx\ndata money: measure\n{first}\n\nspec fx 2026-01-01\ndata money: measure\n{second}\n\nspec invoice\n{consumer}\n"
    )
}

const EUR_USD: &str = "  -> unit eur: 1\n  -> unit usd: 0.96";
const EUR_DOUBLED: &str = "  -> unit eur: 2\n  -> unit usd: 0.96";

// A unit may change between versions, as a rate does, when the versions share a
// constant unit. The selected version sizes the literal.
#[test]
fn a_unit_named_only_in_a_literal_takes_the_size_of_the_selected_version() {
    let engine = load(versioned_fx(
        EUR_USD,
        EUR_DOUBLED,
        "data booking_date: date\nuses fx\n  -> effective booking_date\nrule fee_in_usd: 5 eur as usd",
    ));
    for (date, numerator, denominator) in [("2025-03-01", 125, 24), ("2026-03-01", 125, 12)] {
        let answer = engine
            .evaluate(
                "invoice",
                "2026-07-01",
                "2026-07-01",
                data! {"booking_date":InputValue::Date(date.into())},
            )
            .unwrap();
        document::assert_amount(&answer["fee_in_usd"], "usd", numerator, denominator);
    }
}

#[test]
fn a_unit_named_only_in_a_literal_missing_on_one_version_is_error() {
    let err = document::load_planning_err(&versioned_fx(
        EUR_USD,
        "  -> unit usd: 0.96",
        "data booking_date: date\nuses fx\n  -> effective booking_date\nrule fee: 5 eur",
    ));
    assert_eq!(
        err,
        "source-1.lemma:209..214: fx effective 2026-01-01T00:00:00Z lacks eur required by invoice for selections from 2026-01-01T00:00:00Z"
    );
}

#[test]
fn a_unit_named_only_in_a_literal_takes_the_size_of_the_version_in_force() {
    let engine = load(versioned_fx(
        EUR_USD,
        EUR_DOUBLED,
        "uses fx\nrule fee_in_usd: 5 eur as usd",
    ));
    for (effective, numerator, denominator) in [("2025-03-01", 125, 24), ("2026-03-01", 125, 12)] {
        let answer = engine
            .evaluate("invoice", effective, "2026-07-01", data! {})
            .unwrap();
        document::assert_amount(&answer["fee_in_usd"], "usd", numerator, denominator);
    }
}

#[test]
fn a_unit_named_only_in_a_literal_that_every_version_declares_alike_loads() {
    let first = format!("{EUR_USD}\nrule rate: 1");
    let second = format!("{EUR_USD}\nrule rate: 2");
    let engine = load(versioned_fx(
        &first,
        &second,
        "data booking_date: date\nuses fx\n  -> effective booking_date\nrule fee_in_usd: 5 eur as usd",
    ));
    let answer = engine
        .evaluate(
            "invoice",
            "2026-07-01",
            "2026-07-01",
            data! {"booking_date":InputValue::Date("2025-03-01".into())},
        )
        .unwrap();
    document::assert_amount(&answer["fee_in_usd"], "usd", 125, 24);
}

#[test]
fn a_unit_no_version_declares_is_not_read_from_the_versions() {
    let engine = load(versioned_fx(
        "  -> unit eur: 1",
        "  -> unit eur: 2",
        "data booking_date: date\ndata mass: measure\n  -> unit kg: 1\nuses fx\n  -> effective booking_date\nrule weight: 5 kg",
    ));
    let answer = engine
        .evaluate(
            "invoice",
            "2026-07-01",
            "2026-07-01",
            data! {"booking_date":InputValue::Date("2025-03-01".into())},
        )
        .unwrap();
    assert_eq!(answer["weight"].format(), Some("5 kg"));
}
