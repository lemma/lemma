#![cfg(feature = "compiler")]

#[path = "support/document.rs"]
pub mod document;
use lemma_engine::InputValue;
const TARGETS_SPEC: &str = r#"
spec targets
"""
Corporate financial targets, minimum margins, and standard bonuses.
"""
data standard_margin_pct: ratio
  -> minimum 0%
  -> suggest 15%

data default_credit_insurance_pct: ratio
  -> suggest 1.5%

rule margin: standard_margin_pct
rule insurance: default_credit_insurance_pct
"#;
const FINANCE_SPEC: &str = r#"
spec finance
data margin_pct: ratio -> suggest 15%
data insurance_pct: ratio -> suggest 1.5%

rule total_rate: margin_pct + insurance_pct
rule margin_higher: margin_pct > insurance_pct
rule multiplied: margin_pct * insurance_pct
rule tier: "low"
    unless margin_pct > 10% then "mid"
    unless margin_pct > 20% then "high"
"#;
#[test]
fn targets_spec_two_ratio_fields_load_and_run_defaults() {
    let a = document::load_ok(TARGETS_SPEC)
        .evaluate(
            "targets",
            "2026",
            "2026",
            lemma_engine::data! {"standard_margin_pct":"15%","default_credit_insurance_pct":"1.5%"},
        )
        .unwrap();
    document::assert_percent(&a["margin"], "15");
    assert_eq!(a["margin"].format(), Some("15%"));
    document::assert_percent(&a["insurance"], "1.5");
    assert_eq!(a["insurance"].format(), Some("1.5%"));
}

#[test]
fn targets_spec_show_both_ratio_types_have_builtin_units() {
    let plan = document::load_ok(TARGETS_SPEC).plan("targets").unwrap();
    assert_eq!(
        plan.bounds("2026", "standard_margin_pct").unwrap()[0].to_string(),
        "minimum: 0%"
    );
    for input in ["15%", "150%%"] {
        let a=plan.evaluate("2026", "2026", lemma_engine::data!{"standard_margin_pct":input,"default_credit_insurance_pct":input}).unwrap();
        document::assert_percent(&a["margin"], "15");
        document::assert_percent(&a["insurance"], "15");
    }
}

#[test]
fn three_ratio_fields_builtin_units_load() {
    let a = document::load_ok(
        r#"
spec rates
data margin_pct: ratio -> suggest 10%
data fee_pct: ratio -> suggest 2%
data tax_pct: ratio -> suggest 1%
rule added: margin_pct + fee_pct + tax_pct
"#,
    )
    .evaluate(
        "rates",
        "2026",
        "2026",
        lemma_engine::data! {"margin_pct":"10%","fee_pct":"2%","tax_pct":"1%"},
    )
    .unwrap();
    document::assert_percent(&a["added"], "13");
    assert_eq!(a["added"].format(), Some("13%"));
}

#[test]
fn cross_type_add_preserves_canonical_sum() {
    let a = document::load_ok(FINANCE_SPEC)
        .evaluate(
            "finance",
            "2026",
            "2026",
            lemma_engine::data! {"margin_pct":"15%","insurance_pct":"1.5%"},
        )
        .unwrap();
    document::assert_percent(&a["total_rate"], "16.5");
    assert_eq!(a["total_rate"].format(), Some("16.5%"));
}

#[test]
fn cross_type_add_result_carries_left_operand_type() {
    let a = document::load_ok(FINANCE_SPEC)
        .evaluate(
            "finance",
            "2026",
            "2026",
            lemma_engine::data! {"margin_pct":"15%","insurance_pct":"1.5%"},
        )
        .unwrap();
    document::assert_percent(&a["total_rate"], "16.5");
}

#[test]
fn cross_type_compare_with_defaults() {
    let inputs = lemma_engine::data! {
        "margin_pct": InputValue::Percent(15.into()),
        "insurance_pct": InputValue::Percent(rust_decimal::Decimal::new(15, 1).into())
    };
    let response = document::load_ok(FINANCE_SPEC)
        .evaluate("finance", "2026", "2026", inputs)
        .expect("evaluate");
    assert!(matches!(
        response["margin_higher"].value(),
        Some(lemma_engine::Value::Boolean(true))
    ));
}

#[test]
fn cross_type_multiply_canonical() {
    let a = document::load_ok(FINANCE_SPEC)
        .evaluate(
            "finance",
            "2026",
            "2026",
            lemma_engine::data! {"margin_pct":"15%","insurance_pct":"1.5%"},
        )
        .unwrap();
    document::assert_percent(&a["multiplied"], "0.225");
    assert_eq!(a["multiplied"].format(), Some("0.225%"));
}

#[test]
fn cross_type_unless_branches() {
    let a = document::load_ok(FINANCE_SPEC)
        .evaluate(
            "finance",
            "2026",
            "2026",
            lemma_engine::data! {"margin_pct":"15%","insurance_pct":"1.5%"},
        )
        .unwrap();
    assert_eq!(a["tier"].format(), Some("mid"));
}

#[test]
fn cross_type_runtime_override_changes_comparison() {
    let code = r#"
spec finance
data margin_pct: ratio -> suggest 15%
data insurance_pct: ratio -> suggest 1.5%
rule margin_higher: margin_pct > insurance_pct
"#;
    let inputs = lemma_engine::data! {
        "margin_pct": InputValue::Percent(1.into()),
        "insurance_pct": InputValue::Percent(2.into())
    };
    let response = document::load_ok(code)
        .evaluate("finance", "2026", "2026", inputs)
        .expect("evaluate");
    assert!(matches!(
        response["margin_higher"].value(),
        Some(lemma_engine::Value::Boolean(false))
    ));
}

#[test]
fn own_type_as_percent_ok() {
    let a = document::load_ok(
        r#"
spec s
data margin: ratio -> suggest 20%
data spread: ratio
  -> unit basis_points: 10000
rule margin_as_pct: margin as percent
"#,
    )
    .evaluate("s", "2026", "2026", lemma_engine::data! {"margin":"20%"})
    .unwrap();
    document::assert_percent(&a["margin_as_pct"], "20");
    assert_eq!(a["margin_as_pct"].format(), Some("20%"));
}

#[test]
fn foreign_unit_as_basis_points_ok_when_unique_in_scope() {
    let a = document::load_ok(
        r#"
spec s
data margin: ratio -> suggest 20%
data spread: ratio
  -> unit basis_points: 10000
rule margin_as_bps: margin as basis_points
"#,
    )
    .evaluate("s", "2026", "2026", lemma_engine::data! {"margin":"20%"})
    .unwrap();
    document::assert_percent(&a["margin_as_bps"], "20");
    assert_eq!(a["margin_as_bps"].format(), Some("2000 basis_points"));
}

#[test]
fn second_custom_ratio_unit_declarer_loads_and_qualified_use_picks_owner() {
    let a = document::load_ok(
        r#"
spec s
data spread_a: ratio
  -> unit basis_points: 10000
data spread_b: ratio
  -> unit basis_points: 100
rule from_a: 5 spread_a.basis_points
rule from_b: 5 spread_b.basis_points
"#,
    )
    .evaluate("s", "2026", "2026", lemma_engine::data! {})
    .unwrap();
    document::assert_percent(&a["from_a"], "0.05");
    assert_eq!(a["from_a"].format(), Some("5 spread_a.basis_points"));
    document::assert_percent(&a["from_b"], "5");
    assert_eq!(a["from_b"].format(), Some("5 spread_b.basis_points"));
}

#[test]
fn bare_ratio_unit_with_two_declarers_must_be_qualified() {
    assert_eq!(
        document::load_err(
            r#"
spec s
data spread_a: ratio
  -> unit basis_points: 10000
data spread_b: ratio
  -> unit basis_points: 10000
rule out: 5 basis_points
"#
        ),
        "source-1.lemma:120..134: ambiguous unit basis_points, use spread_a.basis_points or spread_b.basis_points"
    );
}

#[test]
fn redefining_builtin_percent_with_different_factor_errors() {
    assert_eq!(
        document::load_err(
            r#"
spec s
data margin: ratio
data custom: ratio
  -> unit percent: 50
rule out: margin
"#
        ),
        "source-1.lemma:48..67: The unit 'percent' is inherited. Choose a different unit name."
    );
}

#[test]
fn ratio_unit_declared_on_three_types_qualifies_each() {
    let a = document::load_ok(
        r#"
spec s
data a: ratio
  -> unit thirds: 3
data b: ratio
  -> unit thirds: 3
data c: ratio
  -> unit thirds: 6
rule from_a: 3 a.thirds
rule from_c: 3 c.thirds
"#,
    )
    .evaluate("s", "2026", "2026", lemma_engine::data! {})
    .unwrap();
    document::assert_percent(&a["from_a"], "100");
    assert_eq!(a["from_a"].format(), Some("3 a.thirds"));
    document::assert_percent(&a["from_c"], "50");
    assert_eq!(a["from_c"].format(), Some("3 c.thirds"));
}

#[test]
fn bare_ratio_unit_on_three_types_lists_every_qualified_form() {
    assert_eq!(
        document::load_err(
            r#"
spec s
data c: ratio
  -> unit thirds: 6
data a: ratio
  -> unit thirds: 3
data b: ratio
  -> unit thirds: 3
rule out: 3 thirds
"#
        ),
        "source-1.lemma:120..128: ambiguous unit thirds, use a.thirds or b.thirds or c.thirds"
    );
}

#[test]
fn division_as_percent_is_ratio_not_number() {
    let a = document::load_ok(
        r#"
spec calc
data part: 75
data whole: 300
rule savings_ratio: (part / whole) as percent
"#,
    )
    .evaluate("calc", "2026", "2026", lemma_engine::data! {})
    .unwrap();
    document::assert_percent(&a["savings_ratio"], "25");
    assert_eq!(a["savings_ratio"].format(), Some("25%"));
}

#[test]
fn literal_percent_in_rule_is_ratio() {
    let a = document::load_ok(
        r#"
spec s
rule r: 15%
"#,
    )
    .evaluate("s", "2026", "2026", lemma_engine::data! {})
    .unwrap();
    document::assert_percent(&a["r"], "15");
    assert_eq!(a["r"].format(), Some("15%"));
}

#[test]
fn anonymous_ratio_arithmetic_in_multi_ratio_spec() {
    let a = document::load_ok(
        r#"
spec finance
data margin_pct: ratio -> suggest 15%
data insurance_pct: ratio -> suggest 1.5%
data part: 10
data whole: 40

rule pct: (part / whole) as percent
rule plus_five: pct + 5%
rule compared: plus_five > 25%
"#,
    )
    .evaluate("finance", "2026", "2026", lemma_engine::data! {})
    .unwrap();
    document::assert_percent(&a["pct"], "25");
    assert_eq!(a["pct"].format(), Some("25%"));
    document::assert_percent(&a["plus_five"], "30");
    assert_eq!(a["plus_five"].format(), Some("30%"));
    assert!(matches!(
        a["compared"].value(),
        Some(lemma_engine::Value::Boolean(true))
    ));
}

#[test]
fn number_as_percent_with_two_named_ratio_fields_present() {
    let a = document::load_ok(
        r#"
spec finance
data margin_pct: ratio -> suggest 15%
data insurance_pct: ratio -> suggest 1.5%
rule anon: 0.25 as percent
"#,
    )
    .evaluate("finance", "2026", "2026", lemma_engine::data! {})
    .unwrap();
    document::assert_percent(&a["anon"], "25");
    assert_eq!(a["anon"].format(), Some("25%"));
}

#[test]
fn ratio_display_none_vs_percent_unit() {
    let a = document::load_ok("spec rates\nrule tagged: 50%\nrule magnitude: tagged as number")
        .evaluate("rates", "2026", "2026", lemma_engine::data! {})
        .unwrap();
    document::assert_percent(&a["tagged"], "50");
    assert_eq!(a["tagged"].format(), Some("50%"));
    assert_eq!(a["magnitude"].format(), Some("0.5"));
}

#[test]
fn ratio_range_default_with_percent_endpoints_canonical() {
    let plan = document::load_ok(
        r#"
spec policy
data allowed_band: ratio range -> suggest 10%...50%
rule band: allowed_band
"#,
    )
    .plan("policy")
    .unwrap();
    assert_eq!(
        lemma_engine::parsing::AsLemmaSource(&plan.show("2026").unwrap().declaration.data[0].value)
            .to_string(),
        "ratio range -> suggest 10%...50%"
    );
}

#[test]
fn ratio_range_default_with_basis_points_endpoints_canonical() {
    let plan = document::load_ok(
        r#"
spec policy
data bps: ratio
  -> unit basis_points: 10000
data allowed_band: bps range
  -> suggest 200 basis_points...3500 basis_points
rule band: allowed_band
"#,
    )
    .plan("policy")
    .unwrap();
    assert_eq!(
        lemma_engine::parsing::AsLemmaSource(&plan.show("2026").unwrap().declaration.data[1].value)
            .to_string(),
        "bps range -> suggest 200 basis_points...3_500 basis_points"
    );
}

#[test]
fn ratio_range_default_runtime_uses_canonical_endpoints() {
    let code = r#"
spec policy
data allowed_band: ratio range -> suggest 10%...50%
data candidate: ratio -> suggest 25%
rule in_default_band: candidate in allowed_band
rule out_of_band: 5% in allowed_band
"#;
    let inputs = lemma_engine::data! {
        "allowed_band": InputValue::Percent(10.into())..InputValue::Percent(50.into()),
        "candidate": InputValue::Percent(25.into())
    };
    let response = document::load_ok(code)
        .evaluate("policy", "2026", "2026", inputs)
        .expect("evaluate");
    assert!(matches!(
        response["in_default_band"].value(),
        Some(lemma_engine::Value::Boolean(true))
    ));
    assert!(matches!(
        response["out_of_band"].value(),
        Some(lemma_engine::Value::Boolean(false))
    ));
}

#[test]
fn margin_in_ratio_range_literal() {
    let code = r#"
spec policy
data margin_pct: ratio -> suggest 15%
data insurance_pct: ratio -> suggest 1.5%
rule in_band: margin_pct in 10%...50%
rule below: margin_pct in 0%...10%
"#;
    let inputs = lemma_engine::data! {
        "margin_pct": InputValue::Percent(15.into())
    };
    let response = document::load_ok(code)
        .evaluate("policy", "2026", "2026", inputs)
        .expect("evaluate");
    assert!(matches!(
        response["in_band"].value(),
        Some(lemma_engine::Value::Boolean(true))
    ));
    assert!(matches!(
        response["below"].value(),
        Some(lemma_engine::Value::Boolean(false))
    ));
}

#[test]
fn runtime_input_each_ratio_field_independent() {
    let a = document::load_ok(TARGETS_SPEC)
        .evaluate(
            "targets",
            "2026",
            "2026",
            lemma_engine::data! {"standard_margin_pct":"20%","default_credit_insurance_pct":"2%"},
        )
        .unwrap();
    document::assert_percent(&a["margin"], "20");
    assert_eq!(a["margin"].format(), Some("20%"));
    document::assert_percent(&a["insurance"], "2");
    assert_eq!(a["insurance"].format(), Some("2%"));
}

#[test]
fn show_declared_suggestions_canonical_for_targets() {
    let plan = document::load_ok(TARGETS_SPEC).plan("targets").unwrap();
    assert_eq!(
        lemma_engine::parsing::AsLemmaSource(&plan.show("2026").unwrap().declaration.data[0].value)
            .to_string(),
        "ratio -> minimum 0% -> suggest 15%"
    );
    assert_eq!(
        lemma_engine::parsing::AsLemmaSource(&plan.show("2026").unwrap().declaration.data[1].value)
            .to_string(),
        "ratio -> suggest 1.5%"
    );
}

#[test]
fn number_minus_other_ratio_field_canonical() {
    let code = r#"
spec pricing
data discount: ratio -> suggest 10%
data surcharge: ratio -> suggest 5%
data base: 100

rule after_discount: base * (100% - discount)
rule after_surcharge: base * (100% + surcharge)
"#;
    let inputs = lemma_engine::data! {
        "discount": InputValue::Percent(10.into()),
        "surcharge": InputValue::Percent(5.into())
    };
    let response = document::load_ok(code)
        .evaluate("pricing", "2026", "2026", inputs)
        .expect("evaluate");
    assert_eq!(response["after_discount"], 90);
    assert_eq!(response["after_surcharge"], 105);
}

// -----------------------------------------------------------------------------
// Ratio arithmetic reads in every ratio unit in scope
// -----------------------------------------------------------------------------

/// The result `text` of `rule`, which reads in exactly the units of `expected`.
fn assert_ratio(code: &str, spec: &str, rule: &str, text: &str, expected: &[(&str, &str)]) {
    let plan = document::load_ok(code).plan(spec).expect("plan");
    assert_eq!(
        plan.primitive("2026", rule),
        Some(lemma_engine::parsing::PrimitiveKind::Ratio)
    );
    let answer = plan
        .evaluate("2026", "2026", lemma_engine::data! {})
        .expect("evaluate");
    for (unit, value) in expected {
        assert_eq!(
            answer[rule].ratio_in(unit),
            Some(value.parse().expect("decimal")),
            "{unit}"
        );
    }
    let mut units = plan.units("2026", rule).expect("ratio units");
    units.sort_unstable();
    assert_eq!(
        units,
        expected.iter().map(|(unit, _)| *unit).collect::<Vec<_>>()
    );
    assert_eq!(answer[rule].format(), Some(text));
}

const SPREAD_SPEC: &str = r#"
spec lending
data spread: ratio
  -> unit basis_point: 10000
data reduced: true

rule half: 50 basis_point / 2
rule chosen:
  10 percent
  unless reduced then 50 basis_point / 2
"#;

#[test]
fn ratio_arithmetic_on_a_custom_unit_reads_in_every_ratio_unit_in_scope() {
    assert_ratio(
        SPREAD_SPEC,
        "lending",
        "half",
        "25 basis_point",
        &[
            ("basis_point", "25"),
            ("percent", "0.25"),
            ("permille", "2.5"),
        ],
    );
}

#[test]
fn unless_branch_in_a_custom_ratio_unit_reads_in_every_ratio_unit_in_scope() {
    assert_ratio(
        SPREAD_SPEC,
        "lending",
        "chosen",
        "25 basis_point",
        &[
            ("basis_point", "25"),
            ("percent", "0.25"),
            ("permille", "2.5"),
        ],
    );
}

#[test]
fn ratio_arithmetic_through_uses_reads_in_the_used_ratio_units() {
    let code = r#"
spec rates
data spread: ratio
  -> unit basis_point: 10000

spec loan
uses rates
data margin: 120 basis_point
rule monthly: margin / 12
"#;
    assert_ratio(
        code,
        "loan",
        "monthly",
        "10 basis_point",
        &[("basis_point", "10"), ("percent", "0.1"), ("permille", "1")],
    );
}

#[test]
fn ratio_unit_name_with_two_factors_in_scope_reads_qualified_and_keeps_the_written_unit() {
    let code = r#"
spec wide
data spread: ratio
  -> unit point: 10000

spec narrow
data share: ratio
  -> unit point: 1000

spec quote
uses wide
uses narrow
data offset: 30 wide.point
rule half: offset / 2
"#;
    assert_ratio(
        code,
        "quote",
        "half",
        "15 wide.point",
        &[
            ("narrow.share.point", "1.5"),
            ("percent", "0.15"),
            ("permille", "1.5"),
            ("wide.spread.point", "15"),
        ],
    );
}
