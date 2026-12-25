#![cfg(feature = "compiler")]

//! Units a `uses` brings into scope: those of the types the used spec itself declares.
//! A unit the used spec only has through its own `uses` needs its full path.

#[path = "support/document.rs"]
pub mod document;

const COINS: &str = r#"
spec coins
data money: measure
  -> unit eur: 100
  -> unit cent: 1
"#;

fn result(rest: &str, spec: &str, rule: &str) -> String {
    document::formatted(format!("{COINS}\n{rest}"), spec, rule)
}

fn unknown_unit(rest: &str, message: &str) {
    document::expect_plan_error(format!("{COINS}\n{rest}"), message);
}

#[test]
fn a_bare_unit_does_not_travel_through_a_second_uses() {
    unknown_unit(
        r#"
spec middle
uses coins
data n: number

spec outer
uses middle
rule bare: 3 eur as cent as number
"#,
        "Unknown unit 'eur'",
    );
}

#[test]
fn a_qualified_unit_is_named_through_a_second_uses() {
    assert_eq!(
        result(
            r#"
spec middle
uses coins
data n: number

spec outer
uses middle
rule qualified: 3 middle.coins.money.eur as middle.coins.money.cent as number
"#,
            "outer",
            "qualified"
        ),
        "300"
    );
}

#[test]
fn a_unit_of_the_used_specs_own_type_is_in_scope() {
    assert_eq!(
        result(
            "spec outer\nuses coins\nrule bare: 3 eur as cent as number\n",
            "outer",
            "bare"
        ),
        "300"
    );
}

#[test]
fn a_type_the_used_spec_declares_from_an_import_brings_its_units() {
    assert_eq!(
        result(
            r#"
spec middle
uses coins
data amount: coins.money

spec outer
uses middle
rule bare: 3 eur as cent as number
"#,
            "outer",
            "bare"
        ),
        "300"
    );
}

#[test]
fn a_unit_used_directly_and_behind_an_import_is_not_ambiguous() {
    assert_eq!(
        result(
            r#"
spec middle
uses coins
data n: number

spec outer
uses middle
uses coins
rule bare: 3 eur as cent as number
"#,
            "outer",
            "bare"
        ),
        "300"
    );
}

#[test]
fn a_range_or_list_of_an_imported_type_brings_its_units() {
    for declared in [
        "coins.money range",
        "coins.money list",
        "coins.money range list",
    ] {
        let code = format!(
            "spec middle\nuses coins\ndata amounts: {declared}\n\nspec outer\nuses middle\nrule bare: 3 eur as cent as number\n"
        );
        assert_eq!(result(&code, "outer", "bare"), "300", "{declared}");
    }
}

#[test]
fn a_ratio_of_the_same_unit_name_does_not_bring_the_imported_ratio_along() {
    // `point` is 1/1000 in `scoring` and 1/100 in `middle`: only the latter reaches `outer`.
    assert_eq!(
        result(
            r#"
spec scoring
data r: ratio
  -> unit point: 1000

spec middle
uses scoring
data own: ratio
  -> unit point: 100

spec outer
uses middle
rule bare: 50 point as number
"#,
            "outer",
            "bare"
        ),
        "0.5"
    );
}
