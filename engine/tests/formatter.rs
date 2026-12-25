#![cfg(feature = "compiler")]

#[path = "support/document.rs"]
pub mod document;

use lemma_engine::{
    formatting::{format_parse_result, format_source},
    parsing::{parse, source::SourceType},
    ResourceLimits,
};

fn format_and_extract_rule_expr(source: &str) -> String {
    let formatted = format_source(source, SourceType::Volatile).unwrap();
    let lines: Vec<&str> = formatted.lines().collect();
    for (i, line) in lines.iter().enumerate() {
        let trimmed = line.trim();
        if let Some(rest) = trimmed.strip_prefix("rule x: ") {
            return rest.to_string();
        }
        if trimmed == "rule x:" {
            let next = lines.get(i + 1).map(|s| s.trim()).unwrap_or("");
            if !next.is_empty() {
                return next.to_string();
            }
        }
    }
    panic!(
        "Could not find 'rule x: ...' in formatted output: {}",
        formatted
    );
}

// =============================================================================
// Expression precedence tests
// =============================================================================

/// Comparisons do not chain, so a comparison operand of a comparison keeps its
/// parentheses, and the formatted rule parses and formats to itself again.
fn assert_comparison_operand_kept(rule: &str) {
    let src = format!("spec test data a: boolean data b: boolean data n: number rule x: {rule}");
    let formatted = format_source(&src, SourceType::Volatile).unwrap();
    assert_eq!(format_and_extract_rule_expr(&src), rule);
    let again =
        format_source(&formatted, SourceType::Volatile).expect("formatted source parses again");
    assert_eq!(again, formatted);
}

#[test]
fn comparison_operand_of_is_veto_keeps_parens() {
    assert_comparison_operand_kept("(a is b) is veto");
}

#[test]
fn comparison_operand_of_is_not_veto_keeps_parens() {
    assert_comparison_operand_kept("(a is b) is not veto");
}

#[test]
fn comparison_left_of_comparison_keeps_parens() {
    assert_comparison_operand_kept("(n > 1) is a");
}

#[test]
fn comparison_right_of_comparison_keeps_parens() {
    assert_comparison_operand_kept("a is (b is true)");
}

#[test]
fn comparison_inside_and_under_is_veto_keeps_parens() {
    assert_comparison_operand_kept("a and (b is not a) is veto");
}

/// `as` converts a term of a product after its powers: a conversion under `^` keeps
/// its parentheses, and the formatted rule parses again.
#[test]
fn conversion_under_power_keeps_parens() {
    assert_comparison_operand_kept("(n as number) ^ 2");
}

#[test]
fn conversion_of_a_power_is_bare() {
    assert_comparison_operand_kept("n ^ 2 as number");
}

#[test]
fn conversion_as_power_exponent_keeps_parens() {
    assert_comparison_operand_kept("2 ^ (n as number)");
}

#[test]
fn conversion_of_a_product_keeps_parens() {
    assert_comparison_operand_kept("(n * n) as number");
}

/// A text literal has no escapes: a backslash in it formats as written, again and
/// again.
#[test]
fn text_with_backslashes_formats_as_written() {
    let src = r#"spec test data path: "a\b\\c" rule x: path"#;
    let formatted = format_source(src, SourceType::Volatile).unwrap();
    assert!(formatted.contains(r#"data path: "a\b\\c""#), "{formatted}");
    let again = format_source(&formatted, SourceType::Volatile).unwrap();
    assert_eq!(again, formatted);
}

/// `not` binds tighter than `and`, so a `not` between two conjuncts is bare.
#[test]
fn not_operand_in_the_middle_of_a_chain_is_bare() {
    let src = "spec test data a: boolean data b: boolean rule x: a and not(b) and a";
    assert_eq!(format_and_extract_rule_expr(src), "a and not b and a");
    assert_comparison_operand_kept("a and not b and a");
}

#[test]
fn not_operand_last_in_a_chain_is_bare() {
    assert_comparison_operand_kept("a and not b");
}

#[test]
fn not_operand_in_the_middle_of_a_wrapped_chain_is_bare() {
    let src = "spec test data first_condition_is_met: boolean data second_condition_is_met: boolean data third_condition_is_met: boolean rule x: first_condition_is_met and not(second_condition_is_met) and third_condition_is_met";
    let formatted = format_source(src, SourceType::Volatile).unwrap();
    assert!(
        formatted.contains("not second_condition_is_met"),
        "{formatted}"
    );
    assert!(
        !formatted.contains("not(second_condition_is_met)"),
        "{formatted}"
    );
    let again =
        format_source(&formatted, SourceType::Volatile).expect("formatted source parses again");
    assert_eq!(again, formatted);
}

#[test]
fn precedence_add_inside_multiply_preserves_parens() {
    let src = "spec test data a: 1 data b: 2 data c: 3 rule x: (a + b) * c";
    assert_eq!(format_and_extract_rule_expr(src), "(a + b) * c");
}

#[test]
fn precedence_multiply_inside_add_omits_parens() {
    let src = "spec test data a: 1 data b: 2 data c: 3 rule x: a + b * c";
    assert_eq!(format_and_extract_rule_expr(src), "a + b * c");
}

#[test]
fn precedence_add_right_of_multiply_preserves_parens() {
    let src = "spec test data a: 1 data b: 2 data c: 3 rule x: a * (b + c)";
    assert_eq!(format_and_extract_rule_expr(src), "a * (b + c)");
}

#[test]
fn precedence_same_level_add_no_extra_parens() {
    let src = "spec test data a: 1 data b: 2 data c: 3 rule x: (a + b) + c";
    assert_eq!(format_and_extract_rule_expr(src), "a + b + c");
}

#[test]
fn precedence_same_level_multiply_no_extra_parens() {
    let src = "spec test data a: 1 data b: 2 data c: 3 rule x: (a * b) * c";
    assert_eq!(format_and_extract_rule_expr(src), "a * b * c");
}

#[test]
fn not_before_and_is_bare() {
    let src = "spec test data a: true data b: true rule x: not (a) and b";
    assert_eq!(format_and_extract_rule_expr(src), "not a and b");
    assert_comparison_operand_kept("not a and b");
}

#[test]
fn not_before_or_is_bare() {
    let src = "spec test data a: true data b: true rule x: not (a) or b";
    assert_eq!(format_and_extract_rule_expr(src), "not a or b");
    assert_comparison_operand_kept("not a or b");
}

#[test]
fn not_around_or_keeps_parens() {
    let src = "spec test data a: true data b: true rule x: not (a or b)";
    assert_eq!(format_and_extract_rule_expr(src), "not(a or b)");
}

#[test]
fn and_not_or_is_bare() {
    let src = "spec test data a: boolean data b: boolean data c: boolean rule x: a and not(b) or c";
    assert_eq!(format_and_extract_rule_expr(src), "a and not b or c");
    let formatted = format_source(src, SourceType::Volatile).unwrap();
    let again = format_source(&formatted, SourceType::Volatile).unwrap();
    assert_eq!(again, formatted);
}

#[test]
fn not_call_form_around_and() {
    let src = "spec test data a: true data b: true rule x: not (a and b)";
    assert_eq!(format_and_extract_rule_expr(src), "not(a and b)");
}

#[test]
fn not_bare_before_and_round_trips() {
    assert_comparison_operand_kept("not a and b");
}

#[test]
fn prefix_operator_canonical_form() {
    let spec = "spec t data x: 1.5 data y: 2 data ok: true data band: number range";
    for (input, expected) in [
        ("abs x", "abs x"),
        ("abs (x)", "abs x"),
        ("abs(x) + 1", "abs x + 1"),
        ("(abs x) + 1", "abs x + 1"),
        ("abs (x + 1)", "abs (x + 1)"),
        ("1 + abs x", "1 + abs x"),
        ("(abs x) * (abs y)", "abs x * abs y"),
        ("ok and not ok", "ok and not ok"),
        ("ok and not (y > 1)", "ok and not(y > 1)"),
        ("abs sqrt x", "abs sqrt x"),
        ("sqrt(abs(-x))", "sqrt abs -x"),
        ("sqrt(x + y)", "sqrt (x + y)"),
        ("abs(0 - x)", "abs (0 - x)"),
        ("sqrt(x) ^ 2", "sqrt x ^ 2"),
        (
            "upper(5...10) - lower(5...10)",
            "upper 5...10 - lower 5...10",
        ),
        ("lower (5...10 + 1)", "lower 5...(10 + 1)"),
        ("x -> round", "x -> round"),
        ("(x -> floor) > 1 and ok", "x -> floor > 1 and ok"),
        ("y > (x -> floor) and ok", "y > x -> floor and ok"),
        ("lower band", "lower band"),
        ("lower(band) + 1", "lower band + 1"),
        ("not ok", "not ok"),
        ("not (y > 1)", "not(y > 1)"),
        ("abs (-1)", "abs -1"),
    ] {
        let src = format!("{spec} rule x: {input}");
        assert_eq!(
            format_and_extract_rule_expr(&src),
            expected,
            "input: {input}"
        );
        let formatted = format_source(&src, SourceType::Volatile)
            .unwrap_or_else(|e| panic!("format failed for '{input}': {e}"));
        let again = format_source(&formatted, SourceType::Volatile)
            .unwrap_or_else(|e| panic!("reformat failed for '{formatted}': {e}"));
        assert_eq!(again, formatted, "not idempotent: {input}");
    }
}

#[test]
fn precedence_subtract_inside_multiply_preserves_parens() {
    let src = "spec test data a: 1 data b: 2 data c: 3 rule x: (a - b) * c";
    assert_eq!(format_and_extract_rule_expr(src), "(a - b) * c");
}

#[test]
fn precedence_multiply_inside_subtract_omits_parens() {
    let src = "spec test data a: 1 data b: 2 data c: 3 rule x: a - b * c";
    assert_eq!(format_and_extract_rule_expr(src), "a - b * c");
}

#[test]
fn precedence_nested_arithmetic_mixed() {
    let src = "spec test data a: 1 data b: 2 data c: 3 data d: 4 rule x: (a + b) * (c - d)";
    assert_eq!(format_and_extract_rule_expr(src), "(a + b) * (c - d)");
}

#[test]
fn precedence_comparison_lower_than_arithmetic() {
    let src = "spec test data a: 1 data b: 2 data c: 3 rule x: a + b > c";
    assert_eq!(format_and_extract_rule_expr(src), "a + b > c");
}

#[test]
fn precedence_deeply_nested() {
    let src = "spec test data a: 1 data b: 2 data c: 3 data d: 4 rule x: a + b * c + d";
    assert_eq!(format_and_extract_rule_expr(src), "a + b * c + d");
}

// =============================================================================
// Numeric unary minus
// =============================================================================

#[test]
fn unary_minus_number_literal_stays_signed() {
    let src = "spec test rule x: -2";
    assert_eq!(format_and_extract_rule_expr(src), "-2");
}

#[test]
fn unary_minus_unless_then_stays_signed() {
    let src = r#"spec test
data id: text
rule x: 0
unless id is "America/Noronha" then -2
"#;
    let formatted = format_source(src, SourceType::Volatile).unwrap();
    assert!(
        formatted.contains("then -2"),
        "expected signed literal in unless result, got:\n{formatted}"
    );
    assert!(
        !formatted.contains("0 - 2"),
        "must not desugar unary minus to subtract-from-zero, got:\n{formatted}"
    );
    let twice = format_source(&formatted, SourceType::Volatile).unwrap();
    assert_eq!(formatted, twice);
}

#[test]
fn explicit_subtract_from_zero_preserved() {
    let src = "spec test rule x: 0 - 2";
    assert_eq!(format_and_extract_rule_expr(src), "0 - 2");
}

#[test]
fn unary_minus_measure_stays_signed() {
    let src = "spec test rule x: -5 kilometer";
    assert_eq!(format_and_extract_rule_expr(src), "-5 kilometer");
}

#[test]
fn unary_minus_over_sum_keeps_grouping() {
    let src = "spec test data a: 1 data b: 2 rule x: -(a + b)";
    assert_eq!(format_and_extract_rule_expr(src), "-(a + b)");
}

#[test]
fn same_prec_right_add_under_subtract_keeps_parens() {
    let src = "spec test data a: 1 data b: 2 data c: 3 rule x: a - (b + c)";
    assert_eq!(format_and_extract_rule_expr(src), "a - (b + c)");
}

#[test]
fn same_prec_right_subtract_under_subtract_keeps_parens() {
    let src = "spec test data a: 1 data b: 2 data c: 3 rule x: a - (b - c)";
    assert_eq!(format_and_extract_rule_expr(src), "a - (b - c)");
}

#[test]
fn wrapped_sum_keeps_parentheses_around_command() {
    let source = "\
spec part
data components: part list
data quantity: number
data own_cost: number
rule unit_cost:
  own_cost + (components -> sum(components.quantity * components.unit_cost))
";
    let formatted = format_source(source, SourceType::Volatile).unwrap();
    assert!(
        formatted.contains(
            "  own_cost + (components\n    -> sum(components.quantity * components.unit_cost))"
        ),
        "{formatted}"
    );
    let again = format_source(&formatted, SourceType::Volatile).unwrap();
    assert_eq!(again, formatted);
}

#[test]
fn same_prec_right_parens_format_idempotent() {
    for expr in ["a - (b + c)", "a - (b - c)", "0 - (a + b)"] {
        let src = format!("spec test data a: 1 data b: 2 data c: 3 rule x: {expr}");
        let once = format_source(&src, SourceType::Volatile).unwrap();
        let twice = format_source(&once, SourceType::Volatile).unwrap();
        assert_eq!(once, twice, "idempotent for {expr}");
        assert!(
            once.contains(expr),
            "formatted source must keep parens for {expr}, got:\n{once}"
        );
    }
}

// =============================================================================
// Idempotency (synthetic expressions)
// =============================================================================

#[test]
fn idempotency_precedence_expressions() {
    let expressions = [
        "(a + b) * c",
        "a + b * c",
        "a * (b + c)",
        "(a + b) + c",
        "not(a) and b",
        "not (a and b)",
        "(a + b) * (c - d)",
    ];
    for expr in expressions {
        let src = format!(
            "spec test data a: 1 data b: 2 data c: 3 data d: 4 rule x: {}",
            expr
        );
        let output1 = format_source(&src, SourceType::Volatile)
            .unwrap_or_else(|e| panic!("first format failed for '{}': {:?}", expr, e));
        let output2 = format_source(&output1, SourceType::Volatile).unwrap_or_else(|e| {
            panic!(
                "second format failed for '{}': {:?} First output: {}",
                expr, e, output1
            )
        });
        assert_eq!(
            output1, output2,
            "formatter is not idempotent for expression '{}'. First: {} Second: {}",
            expr, output1, output2
        );
    }
}

// =============================================================================
// `uses` / qualified-parent round-trip tests
// =============================================================================

fn import_with_data_lines(formatted: &str, spec_name: &str) -> Vec<String> {
    let marker = format!("spec {spec_name}\n");
    formatted
        .split("rule ")
        .next()
        .unwrap_or(formatted)
        .split(&marker)
        .nth(1)
        .unwrap_or("")
        .lines()
        .filter(|l| !l.is_empty())
        .map(str::to_string)
        .collect()
}

const GROUPED_USES_WITH_LINES: &[&str] = &[
    "uses x",
    "  -> with name: \"Ben\"",
    "uses y",
    "  -> with age: 15",
];

#[test]
fn format_groups_with_under_each_uses() {
    let source = r#"spec test

uses x
  -> with name: "Ben"
uses y
  -> with age: 15

rule r: 1
"#;
    let formatted = format_source(source, SourceType::Volatile).unwrap();
    let lines = import_with_data_lines(&formatted, "test");
    assert_eq!(
        lines, GROUPED_USES_WITH_LINES,
        "expected with under matching uses, got:\n{formatted}"
    );
    let reformatted = format_source(&formatted, SourceType::Volatile).unwrap();
    assert_eq!(
        formatted, reformatted,
        "grouped uses/with layout is not idempotent"
    );
}

#[test]
fn format_preserves_uses_block_declaration_order() {
    let source = r#"spec test

uses y
  -> with age: 15
uses x
  -> with name: "Ben"

rule r: 1
"#;
    let expected = [
        "uses y",
        "  -> with age: 15",
        "uses x",
        "  -> with name: \"Ben\"",
    ];
    let formatted = format_source(source, SourceType::Volatile).unwrap();
    let lines = import_with_data_lines(&formatted, "test");
    assert_eq!(
        lines, expected,
        "uses block order must be preserved, got:\n{formatted}"
    );
}

#[test]
fn format_round_trips_uses_instance_list_aliases_in_order() {
    let source = r#"spec node
data children: node list

spec tree
uses left: node
uses right: node
uses root: node
  -> with children: left, right, weight: 2
"#;
    let formatted = format_source(source, SourceType::Volatile).unwrap();
    assert!(
        formatted.contains("-> with children: left, right"),
        "ordered aliases must stay on one binding:\n{formatted}"
    );
    let reformatted = format_source(&formatted, SourceType::Volatile).unwrap();
    assert_eq!(formatted, reformatted);
}

#[test]
fn round_trip_multiple_bare_uses_one_per_line() {
    let source = "spec consumer\nuses a\nuses b\nuses c";
    let formatted = format_source(source, SourceType::Volatile).unwrap();
    assert!(
        formatted.contains("uses a\n")
            && formatted.contains("uses b\n")
            && formatted.contains("uses c\n"),
        "expected one uses line per import, got: {}",
        formatted
    );
    assert!(
        !formatted.contains("uses a, b") && !formatted.contains(", b,"),
        "must not comma-join imports, got: {}",
        formatted
    );
    let reformatted = format_source(&formatted, SourceType::Volatile).unwrap();
    assert_eq!(
        formatted, reformatted,
        "multiple bare uses one per line is not idempotent"
    );
}

#[test]
fn round_trip_qualified_type_import_with_effective_on_uses() {
    let source = "spec consumer uses finance 2026-01-15 data money: finance.money data p: money";
    let formatted = format_source(source, SourceType::Volatile).unwrap();
    assert!(
        formatted.contains("finance.money") && formatted.contains("uses"),
        "expected uses + qualified parent type in formatted output: {}",
        formatted
    );
    let reformatted = format_source(&formatted, SourceType::Volatile).unwrap();
    assert_eq!(
        formatted, reformatted,
        "qualified type import with effective on uses is not idempotent"
    );
}

#[test]
fn round_trip_qualified_type_import_registry_with_effective_on_uses() {
    let source =
        "spec consumer uses @iso/countries alpha2 2026-01-15 data country: alpha2.code data c: country";
    let formatted = format_source(source, SourceType::Volatile).unwrap();
    assert!(
        formatted.contains("alpha2.code") && formatted.contains("@iso/countries"),
        "expected registry uses + qualified type in formatted output: {}",
        formatted
    );
    let reformatted = format_source(&formatted, SourceType::Volatile).unwrap();
    assert_eq!(
        formatted, reformatted,
        "registry qualified type import with effective is not idempotent"
    );
}

#[test]
fn round_trip_slashed_opaque_spec_name_uses_full_alias() {
    let source = r#"
spec finance/units
data money: measure -> unit eur: 1

spec consumer
uses finance/units
data fee: finance/units.money
"#;
    let formatted = format_source(source, SourceType::Volatile).unwrap();
    assert!(
        formatted.contains("uses finance/units") && !formatted.contains("uses units:"),
        "implicit alias is the full opaque name, got:\n{formatted}"
    );
    assert!(
        formatted.contains("finance/units.money"),
        "qualified type must keep opaque alias, got:\n{formatted}"
    );
    let reformatted = format_source(&formatted, SourceType::Volatile).unwrap();
    assert_eq!(
        formatted, reformatted,
        "slashed opaque uses + qualified type is not idempotent"
    );
}

// =============================================================================
// `repo` declaration formatting
// =============================================================================

#[test]
fn format_repo_block_preserves_repository_header_in_output() {
    let src = "repo pack\n\nspec a\ndata x: 1";
    let parsed = parse(src, SourceType::Volatile, &ResourceLimits::representation()).unwrap();
    let out = format_parse_result(&parsed);
    assert!(
        out.contains("repo pack"),
        "formatted output must retain repo header:\n{out}"
    );
}

#[test]
fn format_two_repo_blocks_emit_two_headers() {
    let src = "repo p1\n\nspec a\ndata x: 1\n\nrepo p2\n\nspec b\ndata y: 2";
    let parsed = parse(src, SourceType::Volatile, &ResourceLimits::representation()).unwrap();
    let out = format_parse_result(&parsed);
    assert!(out.contains("repo p1") && out.contains("repo p2"), "{out}");
}

#[test]
fn format_repo_sections_idempotent_under_format_parse_result_roundtrip() {
    let src = "repo q\n\nspec z\ndata n: 7";
    let parsed = parse(src, SourceType::Volatile, &ResourceLimits::representation()).unwrap();
    let once = format_parse_result(&parsed);
    let again = parse(
        &once,
        SourceType::Volatile,
        &ResourceLimits::representation(),
    )
    .unwrap();
    let twice = format_parse_result(&again);
    assert_eq!(
        once, twice,
        "format_parse_result must be stable when reapplied"
    );
}

#[test]
fn format_compound_unit_metre_per_second_idempotent() {
    let source = r#"spec test
data velocity: measure
  -> unit mps: meter/second
"#;
    let st = SourceType::Volatile;
    let once = format_source(source, st.clone()).expect("format");
    assert!(
        once.contains("meter/second"),
        "formatted unit must use slash notation, got:\n{once}"
    );
    assert!(
        !once.contains("second^-1"),
        "must not format denominator as negative exponent, got:\n{once}"
    );
    let twice = format_source(&once, st).expect("reformat");
    assert_eq!(once, twice, "compound unit format must be idempotent");
}

#[test]
fn list_key_comes_before_with() {
    let source = r#"
spec menu_item
data drink: text
data price: number

spec coffee_order
uses menu_item
data menu: menu_item list
  -> key drink
  -> with drink: "espresso", price: 1
"#;
    let formatted = format_source(source, SourceType::Volatile).expect("format");
    let key = formatted.find("-> key drink").expect("key");
    let with = formatted.find("-> with").expect("with");
    assert!(key < with, "key before with, got:\n{formatted}");
}

#[test]
fn list_with_before_key_is_format_error() {
    let source = r#"
spec menu_item
data drink: text
data price: number

spec coffee_order
uses menu_item
data menu: menu_item list
  -> with drink: "espresso", price: 1
  -> key drink
"#;
    let err = format_source(source, SourceType::Volatile).expect_err("with before key");
    let message = err.to_string();
    assert!(
        message.contains("key") && message.contains("with"),
        "expected key-before-with error, got: {message}"
    );
}

/// Inline `-> with` lines that carry every named field; used to assert equal column starts.
fn inline_with_rows<'a>(formatted: &'a str, fields: &[&str]) -> Vec<&'a str> {
    formatted
        .lines()
        .filter(|line| {
            let trimmed = line.trim_start();
            trimmed.starts_with("-> with ")
                && fields
                    .iter()
                    .all(|field| trimmed.contains(&format!("{field}:")))
        })
        .collect()
}

fn assert_with_columns_align(formatted: &str, fields: &[&str]) {
    let rows = inline_with_rows(formatted, fields);
    assert!(
        rows.len() >= 2,
        "need at least two inline -> with rows, got:\n{formatted}"
    );
    for field in fields {
        let needle = format!("{field}:");
        let cols: Vec<usize> = rows
            .iter()
            .map(|line| {
                line.find(&needle)
                    .unwrap_or_else(|| panic!("missing {field}: on row `{line}`\n{formatted}"))
            })
            .collect();
        let first = cols[0];
        assert!(
            cols.iter().all(|&column| column == first),
            "column `{field}` not aligned across rows: {cols:?}\n{formatted}"
        );
    }
}

#[test]
fn inline_rows_align_fields() {
    let source = r#"
spec menu_item
data drink: text
data price: number

spec coffee_order
uses menu_item
data menu: menu_item list
  -> with drink: "a", price: 2.50
  -> with drink: "espresso", price: 3
"#;
    let formatted = format_source(source, SourceType::Volatile).expect("format");
    assert_with_columns_align(&formatted, &["drink", "price"]);
    let espresso = formatted.find("espresso").expect("espresso");
    let short = formatted.find("\"a\"").expect("short drink");
    assert!(short < espresso, "{formatted}");
}

#[test]
fn long_aligned_row_stays_one_line_per_with() {
    let source = r#"
spec menu_item
data drink: text
data description: text
data origin: text
data price: number

spec coffee_order
uses menu_item
data menu: menu_item list
  -> with drink: "single-origin espresso from the highlands", description: "a very long tasting note that will not fit", origin: "ethiopia", price: 4.50
  -> with drink: "house blend", description: "short", origin: "brazil", price: 3
"#;
    let formatted = format_source(source, SourceType::Volatile).expect("format");
    let rows = inline_with_rows(&formatted, &["drink", "description", "origin", "price"]);
    assert_eq!(rows.len(), 2, "aligned rows stay inline, got:\n{formatted}");
    assert_with_columns_align(&formatted, &["drink", "description", "origin", "price"]);
    assert!(
        rows.iter().all(|line| line.len() > 56),
        "fixture rows must exceed MAX_COLS so the width gate is exercised:\n{formatted}"
    );
}

#[test]
fn misaligned_long_row_falls_back_to_one_field_per_line() {
    let source = r#"
spec menu_item
data drink: text
data description: text
data price: number

spec coffee_order
uses menu_item
data menu: menu_item list
  -> with drink: "single-origin espresso from the highlands", description: "a very long tasting note that will not fit", price: 4.50
  -> with price: 12.50, description: "another very long tasting note that forces wrap", drink: "house blend from the valley"
"#;
    let formatted = format_source(source, SourceType::Volatile).expect("format");
    assert!(
        formatted.lines().any(|line| {
            let trimmed = line.trim_start();
            trimmed.starts_with("drink:") || trimmed.starts_with("price:")
        }),
        "misaligned oversize rows verticalize fields, got:\n{formatted}"
    );
    assert!(
        formatted.lines().any(|line| line.trim_end().ends_with(',')),
        "vertical field pairs end in comma, got:\n{formatted}"
    );
}

#[test]
fn wide_aligned_data_list_pads_uneven_values() {
    let source = r#"
spec menu_item
data drink: text
data origin: text
data price: number

spec coffee_order
uses menu_item
data menu: menu_item list
  -> with drink: "a", origin: "ethiopia highlands estate", price: 4.50
  -> with drink: "single-origin espresso", origin: "br", price: 3
"#;
    let formatted = format_source(source, SourceType::Volatile).expect("format");
    assert_eq!(
        inline_with_rows(&formatted, &["drink", "origin", "price"]).len(),
        2,
        "{formatted}"
    );
    assert_with_columns_align(&formatted, &["drink", "origin", "price"]);
}

#[test]
fn sealed_catalog_rule_formats_as_padded_table() {
    let source = r#"
spec jeugdrij
data ingang: date
data schaal: text
data jaren: number range
data bedrag: number

spec catalog
rule jeugd:
  jeugdrij list
  -> key ingang, schaal, jaren
  -> with ingang: 2025-07-01, schaal: "C", jaren: 15...16, bedrag: 6.58
  -> with ingang: 2025-07-01, schaal: "C", jaren: 16...17, bedrag: 8.04
"#;
    let formatted = format_source(source, SourceType::Volatile).expect("format");
    assert!(
        formatted.contains("rule jeugd:\n  jeugdrij list\n  -> key ingang, schaal, jaren\n"),
        "catalog spine is multi-line, got:\n{formatted}"
    );
    assert_eq!(
        inline_with_rows(&formatted, &["ingang", "schaal", "jaren", "bedrag"]).len(),
        2,
        "{formatted}"
    );
    assert_with_columns_align(&formatted, &["ingang", "schaal", "jaren", "bedrag"]);
    assert!(
        !formatted
            .lines()
            .any(|line| line.contains("-> key") && line.contains("-> with")),
        "key and with must not share a line, got:\n{formatted}"
    );
}

#[test]
fn sealed_catalog_many_aligned_rows_formats_multiline_in_bounded_time() {
    let mut source = String::from(
        r#"
spec row
data a: number
data b: number
data c: number

spec catalog
rule table:
  row list -> key a -> with a: 1, b: 2, c: 3"#,
    );
    for i in 2..=64 {
        source.push_str(&format!(" -> with a: {i}, b: {}, c: {}", i + 1, i + 2));
    }
    source.push('\n');

    let started = std::time::Instant::now();
    let formatted = format_source(&source, SourceType::Volatile).expect("format");
    let elapsed = started.elapsed();
    assert!(
        elapsed.as_secs() < 2,
        "catalog format must stay bounded, took {elapsed:?}"
    );
    let with_lines = formatted
        .lines()
        .filter(|line| line.trim_start().starts_with("-> with "))
        .count();
    assert_eq!(
        with_lines, 64,
        "expected one -> with line per row, got:\n{formatted}"
    );
    assert!(
        !formatted.lines().any(|line| {
            let n = line.matches("-> with").count();
            n > 1
        }),
        "aligned catalog must not keep many -> with on one line, got:\n{formatted}"
    );
    assert_with_columns_align(&formatted, &["a", "b", "c"]);
}

#[test]
fn comma_list_wraps_with_deeper_indent() {
    let source = r#"
spec fares_card
data fares: number list
  -> with 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20
"#;
    let formatted = format_source(source, SourceType::Volatile).expect("format");
    assert!(formatted.contains(","), "{formatted}");
    assert!(
        formatted
            .lines()
            .any(|line| line.starts_with("       ") || line.starts_with("    ")),
        "continuation indent, got:\n{formatted}"
    );
}

#[test]
fn uses_multi_ref_binding_wraps_with_deeper_indent() {
    let source = r#"
spec node
data children: node list

spec tree
uses left: node
uses right: node
uses weight: node
uses color: node
uses size: node
uses depth: node
uses width: node
uses height: node
uses mix: node
  -> with children: left, right, weight, color, size, depth, width, height
"#;
    let formatted = format_source(source, SourceType::Volatile).expect("format");
    let with_lines: Vec<&str> = formatted
        .lines()
        .filter(|line| line.trim_start().starts_with("-> with children:"))
        .collect();
    assert!(
        with_lines.len() == 1,
        "first line keeps -> with children:, got:\n{formatted}"
    );
    assert!(
        with_lines[0].trim_end().ends_with(','),
        "overflow line ends with comma, got:\n{formatted}"
    );
    assert!(
        formatted
            .lines()
            .any(|line| line.starts_with("      ") && !line.trim_start().starts_with("->")),
        "continuation indent, got:\n{formatted}"
    );
    let twice = format_source(&formatted, SourceType::Volatile).expect("reformat");
    assert_eq!(formatted, twice, "uses multi-ref wrap is not idempotent");
}

#[test]
fn uses_short_multi_ref_binding_stays_one_line() {
    let source = r#"
spec node
data children: node list

spec tree
uses left: node
uses right: node
uses mix: node
  -> with children: left, right
"#;
    let formatted = format_source(source, SourceType::Volatile).expect("format");
    assert!(
        formatted.contains("-> with children: left, right\n"),
        "short multi-ref stays inline, got:\n{formatted}"
    );
    assert!(
        !formatted
            .lines()
            .any(|line| line.starts_with("      ") && line.contains("right")),
        "no continuation for short list, got:\n{formatted}"
    );
}

#[test]
fn list_valued_unless_uses_split_then() {
    let source = r#"
spec rate
data band: text
spec parcel
uses rate
data standard_rates: rate list
  -> key band
  -> with band: "light"
uses rate
data express_rates: rate list
  -> key band
  -> with band: "light"
data express: boolean
rule rates:
  standard_rates
  unless express then express_rates
"#;
    let formatted = format_source(source, SourceType::Volatile).expect("format");
    assert!(
        formatted.contains("then") && formatted.contains("unless express"),
        "{formatted}"
    );
}

#[test]
fn command_argument_canonical_form() {
    let spec = "spec t data money: measure -> unit eur: 1.00 data fares: money list -> with 1 eur data take: number";
    for (input, expected) in [
        ("fares -> top (take)", "fares -> top take"),
        ("fares -> top(2)", "fares -> top 2"),
        ("fares -> top(take + 1)", "fares -> top(take + 1)"),
        ("fares -> find (1 + 1)", "fares -> find(1 + 1)"),
        ("fares -> where (>= 1 eur)", "fares -> where >= 1 eur"),
        ("(fares -> sum) * 2", "(fares -> sum) * 2"),
        ("(fares -> sum) - 1 eur", "(fares -> sum) - 1 eur"),
        ("lines -> sum (qty * price)", "lines -> sum(qty * price)"),
        ("(lines -> sum(qty)) * 2", "(lines -> sum qty) * 2"),
        ("2 * (lines -> sum(qty))", "2 * (lines -> sum qty)"),
        ("2 * lines -> sum qty", "2 * lines -> sum qty"),
        ("(2 * lines) -> sum qty", "2 * lines -> sum qty"),
        (
            "lines -> sum(qty) > 1 and ok",
            "lines -> sum(qty) > 1 and ok",
        ),
        ("(fares -> sum) as eur", "(fares -> sum) as eur"),
        ("fares -> sum -> round", "fares -> sum -> round"),
        ("not (staff -> any paid)", "not(staff -> any paid)"),
        ("a + b -> round 0.01", "a + b -> round 0.01"),
        ("a + b -> round", "a + b -> round"),
        ("(a / b) -> round(0.05 eur)", "a / b -> round 0.05 eur"),
        (
            "a -> round(0.05 eur) > 1 eur",
            "a -> round(0.05 eur) > 1 eur",
        ),
        ("a -> round > 1", "a -> round > 1"),
        ("(a -> floor 1 eur) + b", "(a -> floor 1 eur) + b"),
        ("(a -> round 1) -> ceil 5", "a -> round 1 -> ceil 5"),
        ("(a -> round) -> ceil", "a -> round -> ceil"),
        ("abs a -> round 1", "abs a -> round 1"),
        ("abs a -> round", "abs a -> round"),
        ("staff -> where (salary > 1)", "staff -> where salary > 1"),
        (
            "staff -> where (a > 1 and b < 2)",
            "staff -> where(a > 1 and b < 2)",
        ),
        (
            "staff -> sort (salary * 2) desc",
            "staff -> sort(salary * 2) desc",
        ),
        ("fares -> sort", "fares -> sort asc"),
        ("staff -> sort salary", "staff -> sort salary asc"),
    ] {
        let src = format!("{spec} rule x: {input}");
        assert_eq!(format_and_extract_rule_expr(&src), expected, "{input}");
        let once = format_source(&src, SourceType::Volatile).unwrap();
        let twice = format_source(&once, SourceType::Volatile).unwrap();
        assert_eq!(once, twice, "{input}");
    }
}

#[test]
fn short_expression_chain_stays_on_one_line() {
    let source = r#"
spec employee
data salary: number
spec payroll
uses employee
data staff: employee list
  -> with salary: 1
rule top_salary:
  staff -> sort salary desc -> first
"#;
    let formatted = format_source(source, SourceType::Volatile).expect("format");
    assert!(
        formatted
            .lines()
            .any(|line| line.contains("staff -> sort salary desc -> first")),
        "{formatted}"
    );
}

#[test]
fn round_trip_global_declarations_and_imports() {
    let source = r#"global spec scales
data pack_weight: number

spec article

uses scales

uses kilo: scales 2026-01-01
  -> with pack_weight: 1 kilogram

uses rate: @iso/rates eur
"#;
    let formatted = format_source(source, SourceType::Volatile).unwrap();
    for line in [
        "global spec scales",
        "uses scales",
        "uses kilo: scales 2026-01-01",
        "  -> with pack_weight: 1 kilogram",
        "uses rate: @iso/rates eur",
    ] {
        assert!(
            formatted
                .lines()
                .any(|formatted_line| formatted_line == line),
            "missing `{line}` in:\n{formatted}"
        );
    }
    let reformatted = format_source(&formatted, SourceType::Volatile).unwrap();
    assert_eq!(
        formatted, reformatted,
        "global spec layout is not idempotent"
    );
}

#[test]
fn format_large_rule_catalog_preserves_every_rule_in_order() {
    use std::fmt::Write;
    let mut source = String::from("spec rates\n");
    for i in 0..120_001 {
        writeln!(source, "rule rate_{i}: {i}").unwrap();
    }
    let formatted = format_source(&source, SourceType::Volatile).unwrap();
    let mut lines = formatted.lines();
    assert_eq!(lines.next(), Some("spec rates"));
    for i in 0..120_001 {
        assert_eq!(lines.next(), Some(""));
        assert_eq!(lines.next(), Some(format!("rule rate_{i}:").as_str()));
        let literal = if i < 1_000 {
            format!("  {i}")
        } else {
            format!("  {}_{:03}", i / 1_000, i % 1_000)
        };
        assert_eq!(lines.next(), Some(literal.as_str()));
    }
    assert_eq!(lines.next(), None);
}

/// `eur/pallet/week` divides by both `pallet` and `week`. The formatted source must
/// still say so: 2 week at 1 eur per pallet per week is 2 eur per pallet.
#[test]
fn format_keeps_every_denominator_of_a_compound_unit() {
    let source = r#"spec storage

uses units: lemma std

data money: measure
  -> unit eur: 1

data weight: units.mass
  -> unit pallet: 100 kilogram

data price: measure
  -> unit eur_per_pallet: eur/pallet

data weekly_price: measure
  -> unit eur_per_pallet_per_week: eur/pallet/units.week

rule storage_cost:
  (2 units.week * 1 eur_per_pallet_per_week) as eur_per_pallet
"#;
    let formatted = format_source(source, SourceType::Volatile).expect("format");
    let answer = document::evaluate(&formatted, "storage");
    assert_eq!(answer["storage_cost"].format(), Some("2 eur_per_pallet"));
}

/// A unit may start with a negative exponent. A leading `/` is not an expression, so
/// the formatted source must keep the exponent and still load.
#[test]
fn format_keeps_a_leading_negative_unit_exponent_loadable() {
    let source = r#"spec schedule

uses units: lemma std

data frequency: measure
  -> unit per_week: units.week^-1
"#;
    let formatted = format_source(source, SourceType::Volatile).expect("format");
    document::load_ok(&formatted);
    assert_eq!(
        format_source(&formatted, SourceType::Volatile).expect("reformat"),
        formatted
    );
}
