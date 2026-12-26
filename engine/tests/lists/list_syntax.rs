//! List syntax: commas, options, field-pair lookahead, postfix (expr).field,
//! `list` after a spec pin, reserved keywords.

use crate::document;

use crate::lists::*;

const KEYWORDS: &[&str] = &[
    "list", "key", "find", "first", "last", "sum", "avg", "product", "count", "min", "max", "any",
    "all", "where", "sort", "top", "asc", "desc", "is", "past", "future", "permille", "mod", "or",
    "that",
];

#[test]
fn value_rows_are_comma_separated() {
    let engine = load_ok(
        r#"
spec fares_card
data money: measure
  -> unit eur: 1.00

data fares: money list
  -> add 89 eur, 120 eur, 64 eur

rule total:
  fares -> sum
"#,
    );
    assert_eq!(
        value(&evaluate(&engine, "fares_card", Data::new()), "total"),
        "273 eur"
    );
}

#[test]
fn options_are_comma_separated() {
    let engine = crate::document::load_ok(
        r#"
spec drink_menu
data drink: text
  -> options "espresso", "latte"

rule chosen:
  drink
"#,
    );
    assert!(
        matches!(engine.evaluate("drink_menu","2026-10-05","2026-10-05",lemma_engine::data!{"drink": "espresso"}).expect("evaluate")["chosen"].value(), Some(lemma_engine::Value::Text(s)) if s == "espresso")
    );
}

#[test]
fn key_fields_are_comma_separated() {
    let code = r#"
spec freight_rate
data weight: measure
  -> unit kilogram: 1.00
data volume: measure
  -> unit liter: 1.00
data money: measure
  -> unit eur: 1.00
data band: weight range
data volume_band: volume range
data price: money

spec freight
uses freight_rate
data rates: freight_rate list
  -> key band, volume_band
  -> add band: 0 kilogram...5 kilogram, volume_band: 0 liter...2 liter, price: 6.95 eur

data parcel_weight: freight_rate.weight
data parcel_volume: freight_rate.volume

rule shipping_cost:
  (rates -> find parcel_weight, parcel_volume).price
"#;
    let mut engine = Engine::new();
    engine.load(code).expect("comma-separated key");
    let result = engine
        .evaluate(
            "freight",
            "2026",
            "2026",
            data([
                (
                    "parcel_weight",
                    InputValue::Amount(4.into(), "kilogram".into()),
                ),
                (
                    "parcel_volume",
                    InputValue::Amount(1.into(), "liter".into()),
                ),
            ]),
        )
        .expect("evaluate freight");
    assert_eq!(result["shipping_cost"].format(), Some("6.95 eur"));
}

#[test]
fn trailing_comma_is_parse_error() {
    let err = document::load_err(
        r#"
spec fares_card
data money: measure
  -> unit eur: 1.00
data fares: money list
  -> add 89 eur,
"#,
    );
    assert_eq!(&err, "source-1.lemma:7:1: Trailing or empty comma in list Remove the extra comma, or add the missing value");
}

#[test]
fn empty_item_is_parse_error() {
    let err = document::load_err(
        r#"
spec fares_card
data money: measure
  -> unit eur: 1.00
data fares: money list
  -> add 89 eur,, 120 eur
"#,
    );
    assert_eq!(&err, "source-1.lemma:6:17: Trailing or empty comma in list Remove the extra comma, or add the missing value");
}

#[test]
fn missing_comma_between_options_is_parse_error() {
    let err = document::load_err(
        r#"
spec drink_menu
data drink: text
  -> options "espresso" "latte"
"#,
    );
    assert_eq!(&err, "source-1.lemma:4:25: Expected a comma between items Separate items with commas, for example `-> options \"a\", \"b\"`");
}

#[test]
fn list_continues_on_next_line_after_comma() {
    let engine = load_ok(
        r#"
spec fares_card
data money: measure
  -> unit eur: 1.00

data fares: money list
  -> add 89 eur,
       120 eur,
       64 eur

rule total:
  fares -> sum
"#,
    );
    assert_eq!(
        value(&evaluate(&engine, "fares_card", Data::new()), "total"),
        "273 eur"
    );
}

#[test]
fn comma_digit_separator_is_parse_error() {
    let err = document::load_err(
        r#"
spec payroll
data salary: number
  -> default 1,000
"#,
    );
    assert_eq!(&err, "source-1.lemma:4:15: `,` is a list separator, not a digit separator. Write `1_000` instead of `1,000` Use `1_000`");
}

#[test]
fn underscore_digit_separator_still_works() {
    let engine = document::load_ok(
        r#"
spec payroll
data salary: number
  -> default 1_000

rule paid:
  salary
"#,
    );
    assert_eq!(
        engine
            .evaluate(
                "payroll",
                "2026-10-05",
                "2026-10-05",
                lemma_engine::data! {}
            )
            .expect("evaluate")["paid"],
        1000
    );
}

#[test]
fn add_comma_minus_is_two_rows() {
    let engine = document::load_ok(
        r#"
spec deltas
data steps: number list
  -> add 10, -2

rule total:
  steps -> sum
"#,
    );
    assert_eq!(
        engine
            .evaluate("deltas", "2026-10-05", "2026-10-05", lemma_engine::data! {})
            .expect("evaluate")["total"],
        8
    );
}

#[test]
fn add_space_minus_is_parse_error() {
    let err = document::load_parse_err(
        r#"
spec deltas
data steps: number list
  -> add 10 -2
"#,
    );
    assert_eq!(&err, "source-1.lemma:4:13: Expected a comma between items Separate items with commas, for example `-> options \"a\", \"b\"`");
}

fn fares_rule(body: &str) -> String {
    format!(
        r#"
spec fares_card
data money: measure
  -> unit eur: 1.00
data fares: money list
  -> add 89 eur, 120 eur, 64 eur
data take: number
  -> default 2
rule x:
  {body}
"#
    )
}

#[test]
fn command_call_and_bare_forms_on_value_list() {
    for (body, expected) in [
        ("fares -> top 2 -> count", "2"),
        ("fares -> top(2) -> count", "2"),
        ("fares -> top (2) -> count", "2"),
        ("fares -> top take -> count", "2"),
        ("fares -> find 2", "120 eur"),
        ("fares -> find(2)", "120 eur"),
        ("fares -> find(1 + 1)", "120 eur"),
        ("fares -> where >= 100 eur -> count", "1"),
        ("fares -> where(>= 100 eur) -> count", "1"),
        ("fares -> where (>= 100 eur) -> count", "1"),
        ("fares -> where in 60 eur...90 eur -> count", "2"),
        ("(fares -> sum) * 2", "546 eur"),
        ("(fares -> sum) - 5 eur", "268 eur"),
        ("fares -> sum > 200 eur", "true"),
        ("fares -> sort desc -> top 2 -> first", "120 eur"),
        ("(fares -> top 1 -> first) + 1 eur", "90 eur"),
    ] {
        let engine = load_ok(fares_rule(body));
        assert_eq!(
            value(&evaluate(&engine, "fares_card", Data::new()), "x"),
            expected,
            "{body}"
        );
    }
}

#[test]
fn operator_after_bare_argument_is_parse_error() {
    for (body, command, col, op) in [
        ("fares -> top take + 1", "top", 21, "+"),
        ("fares -> find 1 + 1", "find", 19, "+"),
        ("staff -> sum bonus * 2", "sum", 22, "*"),
        ("periods -> product 100% + rate", "product", 27, "+"),
        ("staff -> avg salary / 2", "avg", 23, "/"),
        ("staff -> min salary + 1", "min", 23, "+"),
        ("staff -> max salary > 1", "max", 23, ">"),
        ("staff -> sort salary * 2 desc", "sort", 24, "*"),
    ] {
        let err = document::load_parse_err(&fares_rule(body));
        assert_eq!(err,format!("source-1.lemma:10:{col}: `{command}` without parentheses takes one operand, found '{op}' after it; write `{command}(...)` around the whole argument, or `(... -> {command} ...)` to use the result"));
    }
}

#[test]
fn bare_condition_is_one_comparison() {
    for (body, command, col, op) in [
        ("staff -> where x > 3 + 4", "where", 24, "+"),
        ("staff -> where x + 1 > 3", "where", 20, "+"),
        ("staff -> where a > 1 and b < 2", "where", 24, "and"),
        ("staff -> any x > 3 + 4", "any", 22, "+"),
        ("staff -> all x + 1 > 3", "all", 18, "+"),
    ] {
        let err = document::load_parse_err(&fares_rule(body));
        assert_eq!(err,format!("source-1.lemma:10:{col}: `{command}` condition without parentheses is one comparison between single operands, found '{op}'; write `{command}(...)` around the whole condition, for example `{command}(> 5 or is 3)`"));
    }
}

#[test]
fn argument_less_command_with_argument_is_parse_error() {
    for (body, command, col) in [
        ("fares -> count fares", "count", 18),
        ("fares -> count(1)", "count", 17),
        ("fares -> first 1", "first", 18),
        ("fares -> last(1)", "last", 16),
    ] {
        let err = document::load_parse_err(&fares_rule(body));
        assert_eq!(
            err,
            format!("source-1.lemma:10:{col}: `{command}` takes no argument")
        );
    }
}

#[test]
fn comma_after_call_parenthesis_is_parse_error() {
    let err = document::load_parse_err(&fares_rule("rates -> find (1), 2"));
    assert_eq!(&err, "source-1.lemma:10:20: `,` after `find(...)`: put all arguments inside the parentheses, `find(a, b)`");
}

#[test]
fn appended_row_is_one_operand() {
    let err = document::load_parse_err(&fares_rule("fares -> add 64 eur + 1 eur"));
    assert_eq!(&err, "source-1.lemma:10:23: `add` without parentheses takes one operand, found '+' after it; write `add(...)` around the whole argument, or `(... -> add ...)` to use the result");
}

#[test]
fn field_pair_lookahead_is_not_a_unit() {
    let engine = document::load_ok(
        r#"
spec line
data qty: number
data sku: text

spec order
uses line
data lines: line list
  -> add qty: 3, sku: "latte"

rule first_qty:
  (lines -> first).qty
"#,
    );
    assert_eq!(
        engine
            .evaluate("order", "2026-10-05", "2026-10-05", lemma_engine::data! {})
            .expect("evaluate")["first_qty"],
        3
    );
}

#[test]
fn dotted_field_pair_lookahead_is_not_a_unit() {
    let engine = load_ok(
        r#"
spec product_info
data price: measure
  -> unit eur: 1.00

spec line
uses item: product_info
data qty: number

spec order
uses line
data lines: line list
  -> add qty: 3, item.price: 2 eur

rule first_price:
  (lines -> first).item.price
"#,
    );
    assert_eq!(
        value(&evaluate(&engine, "order", Data::new()), "first_price"),
        "2 eur"
    );
}

#[test]
fn missing_comma_between_row_field_pairs_is_parse_error() {
    let err = document::load_err(
        r#"
spec line
data qty: number
data sku: text

spec order
uses line
data lines: line list
  -> add qty: 3 sku: "latte"
"#,
    );
    assert_eq!(&err, "source-1.lemma:9:17: Expected a comma between field pairs Separate field pairs with commas");
}

#[test]
fn missing_comma_before_dotted_row_field_pair_is_parse_error() {
    let err = document::load_err(
        r#"
spec product_info
data price: measure
  -> unit eur: 1.00

spec line
uses item: product_info
data qty: number

spec order
uses line
data lines: line list
  -> add qty: 3 item.price: 2 eur
"#,
    );
    assert_eq!(&err, "source-1.lemma:13:17: Expected a comma between field pairs Separate field pairs with commas");
}

#[test]
fn postfix_dot_after_parenthesis() {
    let engine = load_ok(
        r#"
spec employee
data name: text
data salary: measure
  -> unit eur: 1.00

spec payroll
uses employee
data staff: employee list
  -> add name: "Ada", salary: 9000 eur
  -> add name: "Grace", salary: 9500 eur

rule second_highest:
  (staff -> sort salary desc -> find 2).salary
"#,
    );
    assert_eq!(
        value(&evaluate(&engine, "payroll", Data::new()), "second_highest"),
        "9000 eur"
    );
}

#[test]
fn list_follows_pinned_spec_reference() {
    let engine = load_files(&[
        (
            "bracket.lemma",
            r#"
spec tax_bracket 2024-01-01
data rate: ratio
  -> default 36%
"#,
        ),
        (
            "tax.lemma",
            r#"
spec income_tax
uses tax_bracket 2024
data brackets: tax_bracket list
  -> add rate: 36%

rule first_rate:
  (brackets -> first).rate
"#,
        ),
    ]);
    assert_eq!(
        value(&evaluate(&engine, "income_tax", Data::new()), "first_rate"),
        "36%"
    );
}

#[test]
fn list_element_is_the_uses_alias() {
    let engine = load_files(&[
        (
            "bracket.lemma",
            r#"
spec tax_bracket 2024-01-01
data rate: ratio
  -> default 36%
"#,
        ),
        (
            "tax.lemma",
            r#"
spec income_tax
uses tb: tax_bracket 2024
data brackets: tb list
  -> add rate: 36%

rule first_rate:
  (brackets -> first).rate
"#,
        ),
    ]);
    assert_eq!(
        value(&evaluate(&engine, "income_tax", Data::new()), "first_rate"),
        "36%"
    );
}

#[test]
fn list_follows_repository_qualified_pin() {
    let engine = load_with_dependency(
        "@carrier/tariffs",
        r#"
spec rate 2025-06-01
data price: measure
  -> unit eur: 1.00"#,
        &[(
            "shipping.lemma",
            r#"
spec parcel
uses @carrier/tariffs rate 2025-06-01
data rates: rate list
  -> add price: 4.95 eur

rule first_price:
  (rates -> first).price
"#,
        )],
    );
    assert_eq!(
        value(&evaluate(&engine, "parcel", Data::new()), "first_price"),
        "4.95 eur"
    );
}

#[test]
fn reserved_keywords_rejected_as_data_rule_spec_and_alias() {
    for keyword in KEYWORDS {
        let as_data = document::load_err(format!(
            r#"
spec sample
data {keyword}: number
"#
        ));
        assert_eq!(as_data,format!("source-1.lemma:3:6: '{keyword}' is a reserved keyword and cannot be used as a name Choose a different name that is not a reserved keyword"));

        let as_rule = document::load_err(format!(
            r#"
spec sample
rule {keyword}: 1
"#
        ));
        assert_eq!(as_rule,format!("source-1.lemma:3:6: '{keyword}' is a reserved keyword and cannot be used as a rule name Choose a different name that is not a reserved keyword"));

        let as_spec = document::load_err(format!("spec {keyword}\n"));
        assert_eq!(
            as_spec,
            format!("source-1.lemma:1:6: Expected a spec name, found '{keyword}'")
        );

        let as_alias = document::load_err(format!(
            r#"
spec employee
data name: text

spec payroll
uses {keyword}: employee
"#
        ));
        assert_eq!(as_alias,format!("source-1.lemma:6:6: '{keyword}' is a reserved keyword and cannot be used as a name Choose a different name that is not a reserved keyword"));
    }
}

#[test]
fn reserved_keywords_are_case_insensitive() {
    let as_data = document::load_err(
        r#"
spec sample
data Sum: number
"#,
    );
    assert_eq!(&as_data, "source-1.lemma:3:6: 'sum' is a reserved keyword and cannot be used as a name Choose a different name that is not a reserved keyword");
    let as_rule = document::load_err(
        r#"
spec sample
rule TOP: 1
"#,
    );
    assert_eq!(as_rule,"source-1.lemma:3:6: 'top' is a reserved keyword and cannot be used as a rule name Choose a different name that is not a reserved keyword");
}

#[test]
fn reserved_word_cannot_be_a_unit_name() {
    let err = document::load_err(
        r#"
spec sample
data duration: measure
  -> unit min: 1.00
"#,
    );
    assert_eq!(&err, "source-1.lemma:4:11: 'min' is a reserved keyword and cannot be used as a unit name Choose a different name that is not a reserved keyword");
}

#[test]
fn with_only_binds_imports() {
    for declaration in [
        "data price: number -> with 12",
        "data fares: number list -> with 12",
        "data fleet: van list -> with price: 12",
        "rule fleet: van list -> with price: 12",
        "rule fleet: spec list -> with van",
    ] {
        let source = format!("spec van\ndata price: number\nspec shop\nuses van\n{declaration}");
        let error = document::load_parse_err(&source);
        assert!(
            error.ends_with("`-> with` is only valid on `uses`"),
            "{error}"
        );
    }
}

#[test]
fn add_and_default_are_commands_only_after_an_arrow() {
    let engine = load_ok(
        "spec shop\ndata default: number -> default 5\nrule add: default + 1\nrule total: number list -> ADD add, default -> sum",
    );
    assert_eq!(
        value(&evaluate(&engine, "shop", Data::new()), "total"),
        "11"
    );
}

#[test]
fn scalar_inputs_cannot_append_rows() {
    let error = document::load_err("spec shop\ndata price: number -> add 12\nrule total: price");
    assert!(error.ends_with("`-> add` requires a list"), "{error}");
}
