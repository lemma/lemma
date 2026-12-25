#![cfg(feature = "compiler")]

//! Flat formulas retain the precedence and association of the parsed tree.

#[path = "support/document.rs"]
pub mod document;

use lemma_engine::Outcome;

fn assert_out_body(code: &str, expected_body: &str) -> Outcome {
    let outcome = document::evaluate(code, "t")
        .get("out")
        .expect("out in answer");
    assert_eq!(
        outcome.explain().body(),
        expected_body,
        "explanation body must match parenthesized flat formula"
    );
    outcome
}

fn numbers_abc() -> &'static str {
    r#"
spec t
data a: 2
data b: 3
data c: 5
"#
}

// ── A. Motivating cost_price case ───────────────────────────────────────────
#[test]
fn product_times_sum_of_rate_keeps_parens_in_body() {
    let response = document::evaluate(
        r#"
spec t
data q: 120
data p: 4
data l: 21.58
data tput: 12
rule out: q * (p + l / tput)
"#,
        "t",
    );
    assert_eq!(response["out"].format(), Some("695.8"));
    let explanation = response["out"].explain();
    assert_eq!(explanation.body(), "q * (p + l / tput)");
}

// ── B. Mixed precedence ─────────────────────────────────────────────────────

#[test]
fn multiply_wraps_sum_right_operand() {
    assert_out_body(
        &format!(
            r#"{}
rule out: a * (b + c)
"#,
            numbers_abc()
        ),
        "a * (b + c)",
    );
}

#[test]
fn multiply_wraps_sum_left_operand() {
    assert_out_body(
        &format!(
            r#"{}
rule out: (a + b) * c
"#,
            numbers_abc()
        ),
        "(a + b) * c",
    );
}

#[test]
fn divide_wraps_sum_denominator() {
    assert_out_body(
        &format!(
            r#"{}
rule out: a / (b + c)
"#,
            numbers_abc()
        ),
        "a / (b + c)",
    );
}

#[test]
fn add_does_not_wrap_product() {
    assert_out_body(
        &format!(
            r#"{}
rule out: a + b * c
"#,
            numbers_abc()
        ),
        "a + b * c",
    );
}

#[test]
fn subtract_does_not_wrap_product() {
    assert_out_body(
        &format!(
            r#"{}
rule out: a - b * c
"#,
            numbers_abc()
        ),
        "a - b * c",
    );
}

// ── C. Same-precedence left-associativity ───────────────────────────────────

#[test]
fn subtract_wraps_right_subtract() {
    assert_out_body(
        &format!(
            r#"{}
rule out: a - (b - c)
"#,
            numbers_abc()
        ),
        "a - (b - c)",
    );
}

#[test]
fn divide_wraps_right_divide() {
    assert_out_body(
        &format!(
            r#"{}
rule out: a / (b / c)
"#,
            numbers_abc()
        ),
        "a / (b / c)",
    );
}

#[test]
fn modulo_wraps_right_modulo() {
    assert_out_body(
        &format!(
            r#"{}
rule out: a mod (b mod c)
"#,
            numbers_abc()
        ),
        "a mod (b mod c)",
    );
}

#[test]
fn left_assoc_chain_needs_no_inner_parens() {
    assert_out_body(
        &format!(
            r#"{}
rule out: (a - b) - c
"#,
            numbers_abc()
        ),
        "a - b - c",
    );
}

// ── D. Power (right-associative) ────────────────────────────────────────────

#[test]
fn power_wraps_left_power_when_explicitly_left_grouped() {
    assert_out_body(
        &format!(
            r#"{}
rule out: (a ^ b) ^ c
"#,
            numbers_abc()
        ),
        "(a ^ b) ^ c",
    );
}

#[test]
fn power_right_assoc_chain_needs_no_inner_parens() {
    assert_out_body(
        &format!(
            r#"{}
rule out: a ^ (b ^ c)
"#,
            numbers_abc()
        ),
        "a ^ b ^ c",
    );
}

#[test]
fn multiply_then_power_needs_no_parens_on_power() {
    assert_out_body(
        &format!(
            r#"{}
rule out: a * b ^ c
"#,
            numbers_abc()
        ),
        "a * b ^ c",
    );
}

#[test]
fn power_wraps_product_left_operand() {
    assert_out_body(
        &format!(
            r#"{}
rule out: (a * b) ^ c
"#,
            numbers_abc()
        ),
        "(a * b) ^ c",
    );
}

// ── E. Unary / conversion / logic ───────────────────────────────────────────

#[test]
fn negate_wraps_sum() {
    // Preserve the authored unary minus and group the sum.
    assert_out_body(
        &format!(
            r#"{}
rule out: -(a + b)
"#,
            numbers_abc()
        ),
        "-(a + b)",
    );
}

#[test]
fn reciprocal_or_one_over_wraps_sum() {
    // Reciprocal of a sum: display uses 1/... and must parenthesize the sum.
    assert_out_body(
        &format!(
            r#"{}
rule out: 1 / (a + b)
"#,
            numbers_abc()
        ),
        "1 / (a + b)",
    );
}

#[test]
fn not_wraps_and() {
    let response = document::evaluate(
        r#"
spec t
data a: true
data b: false
rule out: not (a and b)
"#,
        "t",
    );
    let explanation = response["out"].explain();
    assert_eq!(explanation.body(), "not(a and b)");
}

#[test]
fn and_does_not_wrap_comparison() {
    let response = document::evaluate(
        r#"
spec t
data a: 2
data b: 3
rule out: a > 0 and b > 0
"#,
        "t",
    );
    let explanation = response["out"].explain();
    assert_eq!(explanation.body(), "a > 0 and b > 0");
}

#[test]
fn unit_conversion_binds_tight() {
    let response = document::evaluate(
        r#"
spec t
data n: 100
rule out: n / 2 as number
"#,
        "t",
    );
    let explanation = response["out"].explain();
    // `as` binds tighter than `/`, so this is n / (2 as number) with no extra parens.
    assert_eq!(explanation.body(), "n / 2 as number");
}

// ── F. Deeper nesting ───────────────────────────────────────────────────────

#[test]
fn nested_cost_style() {
    assert_out_body(
        r#"
spec t
data q: 2
data p: 3
data l: 4
data tput: 5
data u: 6
rule out: q * (p + l / (tput + u))
"#,
        "q * (p + l / (tput + u))",
    );
}

#[test]
fn sum_of_products_no_extra_parens() {
    assert_out_body(
        &format!(
            r#"{}
rule out: a * b + c * a
"#,
            numbers_abc()
        ),
        "a * b + c * a",
    );
}

#[test]
fn product_of_sums_both_wrapped() {
    assert_out_body(
        &format!(
            r#"{}
rule out: (a + b) * (c + a)
"#,
            numbers_abc()
        ),
        "(a + b) * (c + a)",
    );
}

// ── G. Explain surface parity ───────────────────────────────────────────────

#[test]
fn format_explanation_shows_parenthesized_body_line() {
    let outcome = assert_out_body(
        &format!(
            r#"{}
rule out: a * (b + c)
"#,
            numbers_abc()
        ),
        "a * (b + c)",
    );
    let formatted = outcome.explain().to_string();
    assert_eq!(formatted.lines().nth(1), Some("└─ a * (b + c)"));
}

#[test]
fn mathop_style_regression_sqrt_product() {
    assert_out_body(
        r#"
spec t
rule out: (sqrt 4) * (sqrt 9)
"#,
        "sqrt 4 * sqrt 9",
    );
}

#[test]
fn mathematical_prefixes_keep_the_authored_grouping() {
    for (source, expected) in [
        ("sqrt(a + b) * c", "sqrt (a + b) * c"),
        ("abs(-a) + b", "abs -a + b"),
        ("upper(5...10) + a", "upper 5...10 + a"),
        ("abs(0 - a)", "abs (0 - a)"),
    ] {
        assert_out_body(&format!("{}rule out: {source}\n", numbers_abc()), expected);
    }
}

// ── H. No spurious parentheses ──────────────────────────────────────────────

#[test]
fn unnecessary_parens_not_invented_for_flat_sum() {
    let outcome = assert_out_body(
        &format!(
            r#"{}
rule out: a + b + c
"#,
            numbers_abc()
        ),
        "a + b + c",
    );
    let graph = outcome.explain();
    let sum = graph.root().expect("sum");
    let [prefix, last] = sum.reads.as_slice() else {
        panic!("sum must read both operands");
    };
    assert_eq!(graph[*prefix].expression(), "a + b");
    assert_eq!(graph[*last].expression(), "c");
}

#[test]
fn unnecessary_parens_not_invented_for_flat_product() {
    assert_out_body(
        &format!(
            r#"{}
rule out: a * b * c
"#,
            numbers_abc()
        ),
        "a * b * c",
    );
}
