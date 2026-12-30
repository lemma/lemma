#![cfg(feature = "compiler")]

//! Temporal selections must have a common type within a consumer declaration.

#[path = "support/temporal.rs"]
mod temporal;
use temporal::{assert_rule_value, date, eval};

use lemma_engine::Engine;
fn assert_incompatible(engine: &Engine, root: &str, message: &str) {
    let errors = engine
        .validate()
        .expect_err("incompatible reachable versions");
    assert!(
        errors.iter().any(|e| e.to_string().contains(message)),
        "{errors:?}"
    );
    for date in ["2025-01-01", "2025-07-01"] {
        let error = engine
            .plan(root)
            .and_then(|plan| plan.show(date).map(drop))
            .expect_err("incompatible selection");
        assert!(error.to_string().contains(message), "{error}");
    }
}

fn eval_with(
    engine: &Engine,
    name: &str,
    effective: &str,
    data: &[(&str, i64)],
) -> lemma_engine::Answer {
    let mut inputs = lemma_engine::Data::new();
    for &(key, value) in data {
        inputs.insert(key, value);
    }
    engine.evaluate(name, effective, effective, inputs).unwrap()
}

#[test]
fn single_unversioned_dependency() {
    let mut engine = lemma_engine::Engine::new();

    engine
        .load(("config.lemma", "spec config\ndata base_rate: 100"))
        .unwrap();

    engine
        .load((
            "pricing.lemma",
            r#"
spec pricing 2025-01-01
uses cfg: config
rule rate: cfg.base_rate * 2
"#,
        ))
        .unwrap();

    for d in [date(2025, 1, 15), date(2025, 7, 1), date(2025, 12, 15)] {
        assert_rule_value(&eval(&engine, "pricing", &d), "rate", "200");
    }
}

// ============================================================================
// 2. SINGLE DEPENDENCY — ONE VERSION BOUNDARY
// ============================================================================

#[test]
fn one_boundary_produces_two_slices() {
    let mut engine = lemma_engine::Engine::new();

    engine
        .load((
            "config.lemma",
            r#"
spec config
data base_rate: 100

spec config 2025-04-01
data base_rate: 200
"#,
        ))
        .unwrap();

    engine
        .load((
            "pricing.lemma",
            r#"
spec pricing 2025-01-01
uses cfg: config
rule rate: cfg.base_rate
"#,
        ))
        .unwrap();

    assert_rule_value(&eval(&engine, "pricing", &date(2025, 2, 1)), "rate", "100");
    assert_rule_value(&eval(&engine, "pricing", &date(2025, 3, 31)), "rate", "100");
    assert_rule_value(&eval(&engine, "pricing", &date(2025, 4, 1)), "rate", "200");
    assert_rule_value(&eval(&engine, "pricing", &date(2025, 6, 15)), "rate", "200");
}

#[test]
fn boundary_exactly_at_spec_effective_from_no_split() {
    let mut engine = lemma_engine::Engine::new();

    engine
        .load((
            "config.lemma",
            r#"
spec config
data rate: 50

spec config 2025-01-01
data rate: 75
"#,
        ))
        .unwrap();

    engine
        .load((
            "pricing.lemma",
            r#"
spec pricing 2025-01-01
uses cfg: config
rule rate: cfg.rate
"#,
        ))
        .unwrap();

    assert_rule_value(&eval(&engine, "pricing", &date(2025, 1, 1)), "rate", "75");
    assert_rule_value(&eval(&engine, "pricing", &date(2025, 5, 1)), "rate", "75");
}

// ============================================================================
// 3. SINGLE DEPENDENCY — MULTIPLE VERSION BOUNDARIES
// ============================================================================

#[test]
fn three_versions_produce_three_slices() {
    let mut engine = Engine::new();

    engine
        .load((
            "rates.lemma",
            r#"
spec rates
data rate: 10

spec rates 2025-03-01
data rate: 20

spec rates 2025-07-01
data rate: 30
"#,
        ))
        .unwrap();

    engine
        .load((
            "pricing.lemma",
            r#"
spec pricing 2025-01-01
uses r: rates
data quantity: number
rule total: quantity * r.rate
"#,
        ))
        .unwrap();

    let cases = [
        (date(2025, 2, 1), "100"), // v1: 10*10
        (date(2025, 5, 1), "200"), // v2: 10*20
        (date(2025, 9, 1), "300"), // v3: 10*30
    ];
    for (d, expected) in &cases {
        assert_rule_value(
            &eval_with(&engine, "pricing", d, &[("quantity", 10)]),
            "total",
            expected,
        );
    }
}

#[test]
fn four_versions_only_two_boundaries_inside_range() {
    let mut engine = lemma_engine::Engine::new();

    // v1: [-∞, Mar), v2: [Mar, Jun), v3: [Jun, Sep), v4: [Sep, +∞)
    engine
        .load((
            "rates.lemma",
            r#"
spec rates
data rate: 10

spec rates 2025-03-01
data rate: 20

spec rates 2025-06-01
data rate: 30

spec rates 2025-09-01
data rate: 40
"#,
        ))
        .unwrap();

    // pricing active [Apr, +∞) → Jun and Sep boundaries are inside
    engine
        .load((
            "pricing.lemma",
            r#"
spec pricing 2025-04-01
uses r: rates
rule rate: r.rate
"#,
        ))
        .unwrap();

    assert_rule_value(&eval(&engine, "pricing", &date(2025, 4, 15)), "rate", "20");
    assert_rule_value(&eval(&engine, "pricing", &date(2025, 5, 31)), "rate", "20");
    assert_rule_value(&eval(&engine, "pricing", &date(2025, 6, 1)), "rate", "30");
    assert_rule_value(&eval(&engine, "pricing", &date(2025, 7, 15)), "rate", "30");
}

// ============================================================================
// 4. MULTIPLE DEPENDENCIES — INDEPENDENT BOUNDARIES
// ============================================================================

#[test]
fn two_deps_boundaries_at_different_times() {
    let mut engine = Engine::new();

    // tax_rates: boundary at April
    engine
        .load((
            "tax_rates.lemma",
            r#"
spec tax_rates
data vat: 19

spec tax_rates 2025-04-01
data vat: 21
"#,
        ))
        .unwrap();

    // shipping_rates: boundary at July
    engine
        .load((
            "shipping_rates.lemma",
            r#"
spec shipping_rates
data fee: 5

spec shipping_rates 2025-07-01
data fee: 8
"#,
        ))
        .unwrap();

    // invoice: depends on both → boundaries at {April, July} → three slices
    engine
        .load((
            "invoice.lemma",
            r#"
spec invoice 2025-01-01
uses tax: tax_rates
uses shipping: shipping_rates
data price: number
rule vat_amount: price * tax.vat / 100
rule shipping_fee: shipping.fee
rule total: price + vat_amount + shipping_fee
"#,
        ))
        .unwrap();

    // Slice 1: [Jan, Apr) — vat=19, fee=5
    let r = eval_with(&engine, "invoice", &date(2025, 2, 1), &[("price", 100)]);
    assert_rule_value(&r, "vat_amount", "19");
    assert_rule_value(&r, "shipping_fee", "5");
    assert_rule_value(&r, "total", "124");

    // Slice 2: [Apr, Jul) — vat=21, fee=5
    let r = eval_with(&engine, "invoice", &date(2025, 5, 1), &[("price", 100)]);
    assert_rule_value(&r, "vat_amount", "21");
    assert_rule_value(&r, "shipping_fee", "5");
    assert_rule_value(&r, "total", "126");

    // Slice 3: [Jul, +∞) — vat=21, fee=8
    let r = eval_with(&engine, "invoice", &date(2025, 9, 1), &[("price", 100)]);
    assert_rule_value(&r, "vat_amount", "21");
    assert_rule_value(&r, "shipping_fee", "8");
    assert_rule_value(&r, "total", "129");
}

#[test]
fn two_deps_boundaries_at_same_time() {
    let mut engine = lemma_engine::Engine::new();

    // Both deps change on April 1
    engine
        .load((
            "tax_rates.lemma",
            r#"
spec tax_rates
data vat: 19

spec tax_rates 2025-04-01
data vat: 21
"#,
        ))
        .unwrap();

    engine
        .load((
            "shipping_rates.lemma",
            r#"
spec shipping_rates
data fee: 5

spec shipping_rates 2025-04-01
data fee: 8
"#,
        ))
        .unwrap();

    engine
        .load((
            "invoice.lemma",
            r#"
spec invoice 2025-01-01
uses tax: tax_rates
uses shipping: shipping_rates
rule combined: tax.vat + shipping.fee
"#,
        ))
        .unwrap();

    // Coincident boundary → two slices, not three
    assert_rule_value(
        &eval(&engine, "invoice", &date(2025, 2, 1)),
        "combined",
        "24",
    );
    assert_rule_value(
        &eval(&engine, "invoice", &date(2025, 6, 1)),
        "combined",
        "29",
    );
}

#[test]
fn one_dep_versioned_one_dep_unversioned() {
    let mut engine = lemma_engine::Engine::new();

    engine
        .load((
            "constants.lemma",
            r#"
spec constants
data pi: 3
"#,
        ))
        .unwrap();

    engine
        .load((
            "rates.lemma",
            r#"
spec rates
data multiplier: 2

spec rates 2025-06-01
data multiplier: 4
"#,
        ))
        .unwrap();

    engine
        .load((
            "calc.lemma",
            r#"
spec calc 2025-01-01
uses c: constants
uses r: rates
rule result: c.pi * r.multiplier
"#,
        ))
        .unwrap();

    assert_rule_value(&eval(&engine, "calc", &date(2025, 3, 1)), "result", "6");
    assert_rule_value(&eval(&engine, "calc", &date(2025, 9, 1)), "result", "12");
}

// ============================================================================
// 5. TRANSITIVE DEPENDENCIES
// ============================================================================

#[test]
fn transitive_two_levels_deep() {
    let mut engine = lemma_engine::Engine::new();

    // SpecC: two specs
    engine
        .load((
            "base_rates.lemma",
            r#"
spec base_rates
data multiplier: 2

spec base_rates 2025-06-01
data multiplier: 3
"#,
        ))
        .unwrap();

    // SpecB: unversioned, depends on SpecC
    engine
        .load((
            "intermediate.lemma",
            r#"
spec intermediate
uses base: base_rates
data value: 10
rule adjusted: value * base.multiplier
"#,
        ))
        .unwrap();

    // SpecA: depends on SpecB → transitively on SpecC
    engine
        .load((
            "top.lemma",
            r#"
spec root_spec 2025-01-01
uses mid: intermediate
rule result: mid.adjusted
"#,
        ))
        .unwrap();

    assert_rule_value(
        &eval(&engine, "root_spec", &date(2025, 3, 1)),
        "result",
        "20",
    );
    assert_rule_value(
        &eval(&engine, "root_spec", &date(2025, 9, 1)),
        "result",
        "30",
    );
}

#[test]
fn transitive_both_levels_versioned() {
    let mut engine = lemma_engine::Engine::new();

    // SpecC: boundary at June
    engine
        .load((
            "deep.lemma",
            r#"
spec deep
data factor: 2

spec deep 2025-06-01
data factor: 5
"#,
        ))
        .unwrap();

    // SpecB: boundary at April, depends on SpecC
    engine
        .load((
            "middle.lemma",
            r#"
spec middle
uses d: deep
data base: 10
rule value: base * d.factor

spec middle 2025-04-01
uses d: deep
data base: 100
rule value: base * d.factor
"#,
        ))
        .unwrap();

    // SpecA: active from Jan → boundaries at {April, June} → three slices
    engine
        .load((
            "top.lemma",
            r#"
spec root_spec 2025-01-01
uses m: middle
rule result: m.value
"#,
        ))
        .unwrap();

    // [Jan, Apr): middle v1 (base=10) * deep v1 (factor=2) = 20
    assert_rule_value(
        &eval(&engine, "root_spec", &date(2025, 2, 1)),
        "result",
        "20",
    );
    // [Apr, Jun): middle v2 (base=100) * deep v1 (factor=2) = 200
    assert_rule_value(
        &eval(&engine, "root_spec", &date(2025, 5, 1)),
        "result",
        "200",
    );
    // [Jun, +∞): middle v2 (base=100) * deep v2 (factor=5) = 500
    assert_rule_value(
        &eval(&engine, "root_spec", &date(2025, 9, 1)),
        "result",
        "500",
    );
}

#[test]
fn diamond_dependency_single_boundary() {
    let mut engine = lemma_engine::Engine::new();

    // Shared dep at the bottom
    engine
        .load((
            "shared.lemma",
            r#"
spec shared
data value: 10

spec shared 2025-06-01
data value: 20
"#,
        ))
        .unwrap();

    // Two intermediate specs both depend on shared
    engine
        .load((
            "left.lemma",
            r#"
spec left_branch
uses s: shared
rule doubled: s.value * 2
"#,
        ))
        .unwrap();

    engine
        .load((
            "right.lemma",
            r#"
spec right_branch
uses s: shared
rule tripled: s.value * 3
"#,
        ))
        .unwrap();

    // Top depends on both branches (diamond through shared)
    engine
        .load((
            "top.lemma",
            r#"
spec root_spec 2025-01-01
uses l: left_branch
uses r: right_branch
rule total: l.doubled + r.tripled
"#,
        ))
        .unwrap();

    // Before June: 10*2 + 10*3 = 50
    assert_rule_value(
        &eval(&engine, "root_spec", &date(2025, 3, 1)),
        "total",
        "50",
    );
    // After June: 20*2 + 20*3 = 100
    assert_rule_value(
        &eval(&engine, "root_spec", &date(2025, 9, 1)),
        "total",
        "100",
    );
}

#[test]
fn diamond_dependency_boundaries_at_different_levels() {
    let mut engine = lemma_engine::Engine::new();

    // Shared base: boundary at August
    engine
        .load((
            "shared.lemma",
            r#"
spec shared
data base: 10

spec shared 2025-08-01
data base: 50
"#,
        ))
        .unwrap();

    // Left branch: boundary at April
    engine
        .load((
            "left.lemma",
            r#"
spec left
uses s: shared
data add: 1
rule result: s.base + add

spec left 2025-04-01
uses s: shared
data add: 2
rule result: s.base + add
"#,
        ))
        .unwrap();

    // Right branch: unversioned
    engine
        .load((
            "right.lemma",
            r#"
spec right
uses s: shared
rule result: s.base * 2
"#,
        ))
        .unwrap();

    // Top: active from Jan → boundaries at {April, August} → three slices
    engine
        .load((
            "top.lemma",
            r#"
spec root_spec 2025-01-01
uses l: left
uses r: right
rule total: l.result + r.result
"#,
        ))
        .unwrap();

    // [Jan, Apr): left v1 (10+1=11) + right (10*2=20) = 31
    assert_rule_value(
        &eval(&engine, "root_spec", &date(2025, 2, 1)),
        "total",
        "31",
    );
    // [Apr, Aug): left v2 (10+2=12) + right (10*2=20) = 32
    assert_rule_value(
        &eval(&engine, "root_spec", &date(2025, 5, 1)),
        "total",
        "32",
    );
    // [Aug, +∞): left v2 (50+2=52) + right (50*2=100) = 152
    assert_rule_value(
        &eval(&engine, "root_spec", &date(2025, 9, 1)),
        "total",
        "152",
    );
}

// ============================================================================
// 6. UNRANGED DOC (−∞ to +∞) WITH VERSIONED DEPENDENCY
// ============================================================================

#[test]
fn unranged_spec_sliced_by_versioned_dep() {
    let mut engine = Engine::new();

    engine
        .load((
            "rates.lemma",
            r#"
spec rates
data tax: 19

spec rates 2026-01-01
data tax: 21
"#,
        ))
        .unwrap();

    engine
        .load((
            "calculator.lemma",
            r#"
spec calculator
uses r: rates
data income: number
rule tax_amount: income * r.tax / 100
"#,
        ))
        .unwrap();

    assert_rule_value(
        &eval_with(
            &engine,
            "calculator",
            &date(2025, 6, 1),
            &[("income", 1000)],
        ),
        "tax_amount",
        "190",
    );
    assert_rule_value(
        &eval_with(
            &engine,
            "calculator",
            &date(2026, 6, 1),
            &[("income", 1000)],
        ),
        "tax_amount",
        "210",
    );
}

// ============================================================================
// 7. DEPENDENCY COVERAGE GAPS — PLANNING ERRORS
// ============================================================================

#[test]
fn three_versions_seamlessly_chained() {
    let mut engine = Engine::new();

    engine
        .load((
            "policy.lemma",
            r#"
spec policy 2025-01-01
data limit: 1000

spec policy 2025-04-01
data limit: 2000

spec policy 2025-08-01
data limit: 3000
"#,
        ))
        .unwrap();

    engine
        .load((
            "contract.lemma",
            r#"
spec contract 2025-01-01
uses p: policy
data amount: number
rule under_limit: amount < p.limit
"#,
        ))
        .unwrap();

    // 1500 < 1000 = false, 1500 < 2000 = true, 1500 < 3000 = true
    assert_rule_value(
        &eval_with(&engine, "contract", &date(2025, 2, 1), &[("amount", 1500)]),
        "under_limit",
        "false",
    );
    assert_rule_value(
        &eval_with(&engine, "contract", &date(2025, 5, 1), &[("amount", 1500)]),
        "under_limit",
        "true",
    );
    assert_rule_value(
        &eval_with(&engine, "contract", &date(2025, 9, 1), &[("amount", 1500)]),
        "under_limit",
        "true",
    );
}

// ============================================================================
// 9. SAME DOC EVALUATED AT DIFFERENT TIMES — CORRECT SLICE SELECTED
// ============================================================================

#[test]
fn evaluate_at_boundary_instant_uses_new_version() {
    let mut engine = lemma_engine::Engine::new();

    engine
        .load((
            "dep.lemma",
            r#"
spec dep
data val: 1

spec dep 2025-06-01
data val: 2
"#,
        ))
        .unwrap();

    engine
        .load((
            "main.lemma",
            r#"
spec main
uses d: dep
rule result: d.val
"#,
        ))
        .unwrap();

    // Exactly at the boundary: effective_from is inclusive
    assert_rule_value(&eval(&engine, "main", &date(2025, 5, 31)), "result", "1");
    assert_rule_value(&eval(&engine, "main", &date(2025, 6, 1)), "result", "2");
}

// ============================================================================
// 10. DEPENDENT SPEC (SpecC) REFERENCES VERSIONED SPEC (SpecB)
// ============================================================================

#[test]
fn third_level_spec_depends_on_versioned_spec() {
    let mut engine = Engine::new();

    // SpecB: versioned
    engine
        .load((
            "rates.lemma",
            r#"
spec rates
data base: 100

spec rates 2025-05-01
data base: 200
"#,
        ))
        .unwrap();

    // SpecA: unversioned, depends on SpecB
    engine
        .load((
            "policy.lemma",
            r#"
spec policy
uses r: rates
rule threshold: r.base * 2
"#,
        ))
        .unwrap();

    // SpecC: depends on SpecA (which transitively depends on SpecB)
    engine
        .load((
            "contract.lemma",
            r#"
spec contract 2025-01-01
uses p: policy
data amount: number
rule is_over_threshold: amount > p.threshold
"#,
        ))
        .unwrap();

    // Before May: threshold = 100*2 = 200. amount=250 > 200 → true
    assert_rule_value(
        &eval_with(&engine, "contract", &date(2025, 3, 1), &[("amount", 250)]),
        "is_over_threshold",
        "true",
    );
    // After May: threshold = 200*2 = 400. amount=250 > 400 → false
    assert_rule_value(
        &eval_with(&engine, "contract", &date(2025, 9, 1), &[("amount", 250)]),
        "is_over_threshold",
        "false",
    );
}

// ============================================================================
// 11. COMPLEX SCENARIO — REALISTIC MULTI-DOC WITH MULTIPLE BOUNDARIES
// ============================================================================

#[test]
fn realistic_tax_and_labor_law_scenario() {
    let mut engine = Engine::new();

    // Tax rates: change April 1
    engine
        .load((
            "tax.lemma",
            r#"
spec tax_law
data income_tax_rate: 30

spec tax_law 2025-04-01
data income_tax_rate: 32
"#,
        ))
        .unwrap();

    // Labor law: change July 1
    engine
        .load((
            "labor.lemma",
            r#"
spec labor_law
data min_wage_hourly: 12
data max_weekly_hours: 40

spec labor_law 2025-07-01
data min_wage_hourly: 15
data max_weekly_hours: 38
"#,
        ))
        .unwrap();

    // Employment contract: depends on both, active from Jan
    engine
        .load((
            "employment.lemma",
            r#"
spec employment 2025-01-01
uses tax: tax_law
uses labor: labor_law
data hourly_rate: number
data weekly_hours: number

rule annual_gross: hourly_rate * weekly_hours * 52
rule annual_tax: annual_gross * tax.income_tax_rate / 100
rule annual_net: annual_gross - annual_tax
rule min_annual_gross: labor.min_wage_hourly * labor.max_weekly_hours * 52
rule meets_minimum: annual_gross >= min_annual_gross
"#,
        ))
        .unwrap();

    let data: &[(&str, i64)] = &[("hourly_rate", 20), ("weekly_hours", 40)];

    // Slice [Jan, Apr): tax=30%, labor v1 (min=12, max_h=40)
    let r = eval_with(&engine, "employment", &date(2025, 2, 1), data);
    assert_rule_value(&r, "annual_gross", "41600");
    assert_rule_value(&r, "annual_tax", "12480");
    assert_rule_value(&r, "annual_net", "29120");
    assert_rule_value(&r, "min_annual_gross", "24960");
    assert_rule_value(&r, "meets_minimum", "true");

    // Slice [Apr, Jul): tax=32%, labor v1 (min=12, max_h=40)
    let r = eval_with(&engine, "employment", &date(2025, 5, 1), data);
    assert_rule_value(&r, "annual_tax", "13312");
    assert_rule_value(&r, "annual_net", "28288");
    assert_rule_value(&r, "min_annual_gross", "24960");

    // Slice [Jul, +∞): tax=32%, labor v2 (min=15, max_h=38)
    let r = eval_with(&engine, "employment", &date(2025, 9, 1), data);
    assert_rule_value(&r, "annual_tax", "13312");
    assert_rule_value(&r, "min_annual_gross", "29640");
    assert_rule_value(&r, "meets_minimum", "true");
}

// ============================================================================
// 12. SELF-VERSIONED DOC REFERENCING VERSIONED DEP
// ============================================================================

#[test]
fn both_spec_and_dep_are_versioned() {
    let mut engine = lemma_engine::Engine::new();

    // dep: boundary at June
    engine
        .load((
            "dep.lemma",
            r#"
spec dep
data val: 10

spec dep 2025-06-01
data val: 20
"#,
        ))
        .unwrap();

    // main v1: [Jan, Apr), main v2: [Apr, +∞)
    // main v1's range [Jan, Apr) has no dep boundary → single slice for v1
    // main v2's range [Apr, +∞) has dep boundary at June → two slices for v2
    engine
        .load((
            "main.lemma",
            r#"
spec main 2025-01-01
uses d: dep
data multiplier: 2
rule result: d.val * multiplier

spec main 2025-04-01
uses d: dep
data multiplier: 3
rule result: d.val * multiplier
"#,
        ))
        .unwrap();

    // main v1 [Jan, Apr): dep v1 (10) * 2 = 20
    assert_rule_value(&eval(&engine, "main", &date(2025, 2, 1)), "result", "20");
    // main v2 [Apr, Jun): dep v1 (10) * 3 = 30
    assert_rule_value(&eval(&engine, "main", &date(2025, 5, 1)), "result", "30");
    // main v2 [Jun, +∞): dep v2 (20) * 3 = 60
    assert_rule_value(&eval(&engine, "main", &date(2025, 9, 1)), "result", "60");
}

// ============================================================================
// 13. INTERFACE CONSISTENCY — TEMPORAL VALIDATION
// ============================================================================
// Different specs in a dependency set CAN have different interfaces.
// Every slice must resolve to a spec that satisfies what the
// dependent spec actually references (per-slice interface validation).

#[test]
fn dep_version_removes_referenced_data_rejected() {
    let mut engine = Engine::new();
    engine
        .load((
            "config.lemma",
            r#"
spec config
data base_rate: 100

spec config 2025-04-01
data cost: 200
"#,
        ))
        .unwrap();
    engine
        .load((
            "pricing.lemma",
            r#"
spec pricing 2025-01-01
uses cfg: config
rule rate: cfg.base_rate
"#,
        ))
        .unwrap();
    let errors = engine
        .validate()
        .expect_err("incompatible dependency across selection boundaries");
    assert_eq!(errors.iter().map(ToString::to_string).collect::<Vec<_>>(),["pricing.lemma:53..66: Spec 'config effective 2025-04-01T00:00:00Z' has no property 'base_rate' required by 'pricing effective 2025-01-01T00:00:00Z'."]);
}

#[test]
fn dep_version_adds_rule_that_other_spec_doesnt_use_accepted() {
    let mut engine = lemma_engine::Engine::new();

    engine
        .load((
            "policy.lemma",
            r#"
spec policy
data base: 100
rule discount: 10

spec policy 2025-06-01
data base: 200
rule discount: 20
rule bonus: 5
"#,
        ))
        .unwrap();

    // contract only references policy.discount — bonus is irrelevant
    engine
        .load((
            "contract.lemma",
            r#"
spec contract 2025-01-01
uses p: policy
rule applied_discount: p.discount
"#,
        ))
        .unwrap();

    assert_rule_value(
        &eval(&engine, "contract", &date(2025, 3, 1)),
        "applied_discount",
        "10",
    );
    assert_rule_value(
        &eval(&engine, "contract", &date(2025, 9, 1)),
        "applied_discount",
        "20",
    );
}

// ============================================================================
// SLICE INTERFACE — CATEGORY 1: COMPATIBLE INTERFACES (planning succeeds)
// ============================================================================

#[test]
fn slice_compat_dep_adds_unreferenced_data() {
    let mut engine = lemma_engine::Engine::new();

    engine
        .load((
            "settings.lemma",
            r#"
spec settings
data limit: 10

spec settings 2025-05-01
data limit: 20
data description: "updated settings"
data extra_number: 999
"#,
        ))
        .unwrap();

    engine
        .load((
            "app.lemma",
            r#"
spec app 2025-01-01
uses s: settings
rule ceiling: s.limit
"#,
        ))
        .unwrap();

    assert_rule_value(&eval(&engine, "app", &date(2025, 3, 1)), "ceiling", "10");
    assert_rule_value(&eval(&engine, "app", &date(2025, 8, 1)), "ceiling", "20");
}

#[test]
fn slice_compat_dep_adds_unreferenced_rules() {
    let mut engine = lemma_engine::Engine::new();

    engine
        .load((
            "calc.lemma",
            r#"
spec calc
rule base_fee: 100

spec calc 2025-04-01
rule base_fee: 150
rule surcharge: 25
"#,
        ))
        .unwrap();

    engine
        .load((
            "invoice.lemma",
            r#"
spec invoice 2025-01-01
uses c: calc
rule fee: c.base_fee
"#,
        ))
        .unwrap();

    assert_rule_value(&eval(&engine, "invoice", &date(2025, 2, 1)), "fee", "100");
    assert_rule_value(&eval(&engine, "invoice", &date(2025, 6, 1)), "fee", "150");
}

#[test]
fn removing_resolved_dep_version_replans_consumer() {
    let mut engine = Engine::new();
    engine
        .load((
            "dep.lemma",
            r#"
spec dep 2024-01-01
rule r: "fixed"

spec dep 2025-01-01
rule r: 1
"#,
        ))
        .unwrap();
    engine
        .load((
            "consumer.lemma",
            r#"
spec consumer 2025-03-01
uses d: dep
rule c: d.r + 1
"#,
        ))
        .unwrap();
    assert_rule_value(&eval(&engine, "consumer", "2025-06-01"), "c", "2");
    let previous = r#"
spec dep 2024-01-01
rule r: "fixed"

"#;
    let err = engine
        .replace("dep.lemma", previous)
        .expect_err("consumer requires a number");
    assert_eq!(
        err.to_string(),
        "consumer.lemma:46..53: Cannot apply '+' to text and number."
    );
    assert_rule_value(&eval(&engine, "consumer", "2025-06-01"), "c", "2");
}

#[test]
fn removing_dep_version_replans_the_remaining_version() {
    let mut engine = Engine::new();
    engine
        .load((
            "dep.lemma",
            r#"
spec dep 2024-01-01
rule r: 1

spec dep 2025-01-01
rule r: 2
"#,
        ))
        .unwrap();
    engine
        .load((
            "consumer.lemma",
            r#"
spec consumer 2025-03-01
uses d: dep
rule c: d.r + 1
"#,
        ))
        .unwrap();
    assert_rule_value(&eval(&engine, "consumer", "2025-06-01"), "c", "3");
    let previous = r#"
spec dep 2024-01-01
rule r: 1

"#;
    engine
        .replace("dep.lemma", previous)
        .expect("same interface");
    assert_rule_value(&eval(&engine, "consumer", "2025-06-01"), "c", "2");
}

#[test]
fn adding_dep_version_in_consumer_range_replans_consumer() {
    let mut engine = Engine::new();
    engine
        .load((
            "dep.lemma",
            r#"
spec dep 2024-01-01
rule r: 1
"#,
        ))
        .unwrap();
    engine
        .load((
            "consumer.lemma",
            r#"
spec consumer 2025-03-01
uses d: dep
rule c: d.r + 1
"#,
        ))
        .unwrap();
    assert_rule_value(&eval(&engine, "consumer", "2025-06-01"), "c", "2");
    engine
        .load((
            "dep_2025.lemma",
            r#"
spec dep 2025-02-01
rule r: "fixed"
"#,
        ))
        .unwrap();
    let errors = engine.validate().expect_err("consumer requires a number");
    assert_eq!(
        errors.iter().map(ToString::to_string).collect::<Vec<_>>(),
        ["consumer.lemma:46..53: Cannot apply '+' to text and number."]
    );
    engine.remove("dep_2025.lemma").unwrap();
    assert_rule_value(&eval(&engine, "consumer", "2025-06-01"), "c", "2");
}

// Dep changes data interface across time (number → text). Dependent adds temporal specs
// so each era only binds to the matching dep slice. Target: load + eval succeed; if not,
// validation is too strict (e.g. one consumer spec checked against every dep slice).
#[test]
fn dependent_versions_track_dep_interface_change() {
    let mut engine = Engine::new();

    engine
        .load((
            "t.lemma",
            r#"
spec dep
data x: 10

spec dep 2025-06-01
data x: "hello"

spec consumer 2025-01-01
uses d: dep
rule val: d.x

spec consumer 2025-06-01
uses d: dep
rule val: d.x
"#,
        ))
        .unwrap();

    assert_rule_value(&eval(&engine, "consumer", &date(2025, 3, 1)), "val", "10");
    assert_rule_value(
        &eval(&engine, "consumer", &date(2025, 9, 1)),
        "val",
        "hello",
    );
}

#[test]
fn app_temporal_versions_distinct_rules_per_dep_interface_era() {
    let mut engine = Engine::new();

    engine
        .load((
            "app_dep.lemma",
            r#"
spec dep
data x: 10

spec dep 2025-06-01
data x: "hello"

spec app 2025-01-01
uses d: dep
rule total: d.x + 2

spec app 2025-06-01
uses d: dep
rule greeting: d.x
"#,
        ))
        .unwrap();

    assert_rule_value(&eval(&engine, "app", &date(2025, 3, 1)), "total", "12");
    assert_rule_value(
        &eval(&engine, "app", &date(2025, 9, 1)),
        "greeting",
        "hello",
    );
}

#[test]
fn slice_compat_dep_rule_value_changes_but_type_same() {
    let mut engine = lemma_engine::Engine::new();

    engine
        .load((
            "policy.lemma",
            r#"
spec policy
rule discount: 10

spec policy 2025-05-01
rule discount: 25
"#,
        ))
        .unwrap();

    engine
        .load((
            "shop.lemma",
            r#"
spec shop 2025-01-01
uses p: policy
rule d: p.discount
"#,
        ))
        .unwrap();

    assert_rule_value(&eval(&engine, "shop", &date(2025, 2, 1)), "d", "10");
    assert_rule_value(&eval(&engine, "shop", &date(2025, 8, 1)), "d", "25");
}

#[test]
fn slice_compat_dep_data_type_annotation_identical() {
    let mut engine = lemma_engine::Engine::new();

    engine
        .load((
            "cfg.lemma",
            r#"
spec cfg
data threshold: number

spec cfg 2025-04-01
data threshold: number
"#,
        ))
        .unwrap();

    engine
        .load((
            "consumer.lemma",
            r#"
spec consumer 2025-01-01
uses c: cfg
  -> with threshold: 50
rule t: c.threshold
"#,
        ))
        .unwrap();

    assert_rule_value(&eval(&engine, "consumer", &date(2025, 2, 1)), "t", "50");
    assert_rule_value(&eval(&engine, "consumer", &date(2025, 6, 1)), "t", "50");
}

// ============================================================================
// Validate each selection, including intermediate versions.
// ============================================================================

#[test]
fn slice_incompat_type_change_skipping_middle_slice() {
    // The intermediate version does not expose x.
    let mut engine = Engine::new();
    engine
        .load((
            "skipping.lemma",
            r#"
spec skipping_dep
data x: 10

spec skipping_dep 2025-06-01
data y: 5

spec skipping_dep 2025-09-01
data x: "ten"
data y: 5
"#,
        ))
        .unwrap();
    engine
        .load((
            "consumer.lemma",
            r#"
spec consumer 2025-01-01
uses d: skipping_dep
rule sx: d.x
"#,
        ))
        .unwrap();
    let errors = engine
        .validate()
        .expect_err("incompatible dependency across selection boundaries");
    assert_eq!(errors.iter().map(ToString::to_string).collect::<Vec<_>>(),["consumer.lemma:56..59: Spec 'skipping_dep effective 2025-06-01T00:00:00Z' has no property 'x' required by 'consumer effective 2025-01-01T00:00:00Z'."]);
}

#[test]
fn selection_multiple_deps_one_changes_type() {
    let mut engine = Engine::new();
    engine
        .load((
            "stable.lemma",
            r#"
spec stable_dep
data x: 10

spec stable_dep 2025-06-01
data x: 20
"#,
        ))
        .unwrap();
    engine
        .load((
            "unstable.lemma",
            r#"
spec unstable_dep
data y: 5

spec unstable_dep 2025-06-01
data y: "five"
"#,
        ))
        .unwrap();
    engine
        .load((
            "consumer.lemma",
            r#"
spec consumer 2025-01-01
uses a: stable_dep
uses b: unstable_dep
rule sx: a.x
rule sy: b.y
"#,
        ))
        .unwrap();
    assert_incompatible(&engine, "consumer", "a common data type for the result");
}

// ============================================================================
// SLICE INTERFACE — CATEGORY 3: EDGE CASES & BOUNDARY CONDITIONS
// ============================================================================

#[test]
fn slice_edge_data_referenced_only_in_unless_branch() {
    let mut engine = Engine::new();
    engine
        .load((
            "dep.lemma",
            r#"
spec dep
data main_val: 10
data alt_val: 20

spec dep 2025-06-01
data main_val: 10
data alt_val: "twenty"
"#,
        ))
        .unwrap();
    engine
        .load((
            "caller.lemma",
            r#"
spec caller 2025-01-01
uses d: dep
data use_alt: boolean
rule result: d.main_val
 unless use_alt then d.alt_val
"#,
        ))
        .unwrap();
    assert_incompatible(&engine, "caller", "a common data type for the result");
}

#[test]
fn slice_edge_data_in_both_condition_and_expression() {
    let mut engine = lemma_engine::Engine::new();

    engine
        .load((
            "amounts.lemma",
            r#"
spec amounts
data amount: 100

spec amounts 2025-05-01
data amount: 200
"#,
        ))
        .unwrap();

    // amount appears in both the unless condition and the then expression
    engine
        .load((
            "calc.lemma",
            r#"
spec calc 2025-01-01
uses d: amounts
rule result: 0
 unless d.amount > 50 then d.amount * 2
"#,
        ))
        .unwrap();

    assert_rule_value(&eval(&engine, "calc", &date(2025, 3, 1)), "result", "200");
    assert_rule_value(&eval(&engine, "calc", &date(2025, 8, 1)), "result", "400");
}

#[test]
fn slice_edge_dep_removes_referenced_rule_caught_by_per_slice() {
    let mut engine = Engine::new();
    engine
        .load((
            "svc.lemma",
            r#"
spec svc
rule compute: 42

spec svc 2025-06-01
rule other_compute: 99
"#,
        ))
        .unwrap();
    engine
        .load((
            "caller.lemma",
            r#"
spec caller 2025-01-01
uses s: svc
rule val: s.compute
"#,
        ))
        .unwrap();
    let errors = engine
        .validate()
        .expect_err("incompatible dependency across selection boundaries");
    assert_eq!(errors.iter().map(ToString::to_string).collect::<Vec<_>>(),["caller.lemma:46..55: Spec 'svc effective 2025-06-01T00:00:00Z' has no property 'compute' required by 'caller effective 2025-01-01T00:00:00Z'."]);
}

#[test]
fn slice_drift_retyped_data_names_member_and_rows() {
    let mut engine = Engine::new();
    engine
        .load((
            "amounts.lemma",
            r#"
spec amounts
data amount: 100

spec amounts 2025-06-01
data amount: "later"
"#,
        ))
        .unwrap();
    engine
        .load((
            "shop.lemma",
            r#"
spec shop 2025-01-01
uses a: amounts
rule total: a.amount
"#,
        ))
        .unwrap();
    assert_incompatible(&engine, "shop", "a common data type for the result");
}

#[test]
fn slice_drift_retyped_rule_names_member_and_rows() {
    let mut engine = Engine::new();
    engine
        .load((
            "calc.lemma",
            r#"
spec calc
rule fee: 1

spec calc 2025-06-01
rule fee: "waived"
"#,
        ))
        .unwrap();
    engine
        .load((
            "invoice.lemma",
            r#"
spec invoice 2025-01-01
uses c: calc
rule total: c.fee
"#,
        ))
        .unwrap();
    assert_incompatible(&engine, "invoice", "a common data type for the result");
}

#[test]
fn nested_member_rule_read_across_unpinned_dependency_versions_is_checked() {
    let mut engine = Engine::new();
    engine
        .load((
            "sub.lemma",
            r#"
spec sub
rule fee: 1

spec sub 2025-06-01
rule fee: "later"
"#,
        ))
        .unwrap();
    engine
        .load((
            "mid.lemma",
            r#"
spec mid
uses s: sub 2025-01-01

spec mid 2025-06-01
uses s: sub 2025-06-01
"#,
        ))
        .unwrap();
    engine
        .load((
            "invoice.lemma",
            r#"
spec invoice 2025-01-01
uses m: mid
rule total: m.s.fee
"#,
        ))
        .unwrap();
    assert_incompatible(&engine, "invoice", "a common data type for the result");
}

#[test]
fn spec_valued_rule_reads_the_whole_unpinned_interface() {
    let mut engine = Engine::new();
    engine
        .load((
            "calc.lemma",
            r#"
spec calc
rule fee: 1
rule extra: 2

spec calc 2025-06-01
rule fee: 1
rule extra: "later"
"#,
        ))
        .unwrap();
    engine
        .load((
            "invoice.lemma",
            r#"
spec invoice 2025-01-01
uses c: calc
rule chosen: c
"#,
        ))
        .unwrap();
    engine.validate().unwrap();
    for (at, expected) in [("2025-01-01", "2"), ("2025-06-01", "later")] {
        let answer = eval(&engine, "invoice", at);
        assert_eq!(answer.get("chosen.fee").unwrap(), 1);
        assert_eq!(answer.get("chosen.extra").unwrap().format(), Some(expected));
    }
}

fn load_amounts_then_shop(amounts: &str, shop: &str) -> Result<Engine, Vec<lemma_engine::Error>> {
    let mut engine = Engine::new();
    engine.load(("amounts.lemma", amounts)).unwrap();
    engine.load(("shop.lemma", shop)).unwrap();
    engine.validate()?;
    Ok(engine)
}

#[test]
fn slice_drift_ignores_help_change_on_type_consumer_does_not_read() {
    load_amounts_then_shop(
        r#"
spec amounts
data money: number -> help "Amount"
data amount: 100

spec amounts 2025-06-01
data money: number -> help "Amount in euros"
data amount: 100
"#,
        r#"
spec shop 2025-01-01
uses a: amounts
rule total: a.amount
"#,
    )
    .expect("shop never reads money");
}

#[test]
fn slice_drift_ignores_maximum_change_on_type_consumer_does_not_read() {
    load_amounts_then_shop(
        r#"
spec amounts
data cap: number -> maximum 10
data amount: 100

spec amounts 2025-06-01
data cap: number -> maximum 20
data amount: 100
"#,
        r#"
spec shop 2025-01-01
uses a: amounts
rule total: a.amount
"#,
    )
    .expect("shop never reads cap");
}

#[test]
fn slice_drift_help_change_on_imported_type_is_rejected() {
    let errors = load_amounts_then_shop(
        r#"
spec amounts
data money: number -> help "Amount"

spec amounts 2025-06-01
data money: number -> help "Amount in euros"
"#,
        r#"
spec shop 2025-01-01
uses a: amounts
data price: a.money
rule total: price
"#,
    )
    .err()
    .expect("changed money constraints");
    assert!(
        errors
            .iter()
            .any(|e| e.to_string().contains("common constraints on money")),
        "{errors:?}"
    );
}

#[test]
fn slice_drift_maximum_change_on_bound_data_is_rejected() {
    let errors = load_amounts_then_shop(
        r#"
spec amounts
data cap: number -> maximum 10

spec amounts 2025-06-01
data cap: number -> maximum 20
"#,
        r#"
spec shop 2025-01-01
uses a: amounts
  -> with cap: 5
rule total: a.cap
"#,
    )
    .err()
    .expect("changed cap constraints");
    assert!(
        errors
            .iter()
            .any(|e| e.to_string().contains("common constraints on cap")),
        "{errors:?}"
    );
}

// ============================================================================
// ADVERSARIAL — half-open range boundaries (ranges_overlap semantics)
// ============================================================================

// Consumer `[2025-01-01, 2025-06-01)` must not treat dep body starting exactly at
// consumer end as covering the consumer.
#[test]
fn adversarial_consumer_range_end_exclusive_dep_starting_at_end_not_covering() {
    let mut engine = Engine::new();
    engine
        .load((
            "adv.lemma",
            r#"
spec consumer 2025-01-01
uses d: dep
rule x: d.v

spec dep 2025-06-01
data v: 1
"#,
        ))
        .unwrap();
    let errors = engine
        .validate()
        .expect_err("incompatible dependency across selection boundaries");
    assert_eq!(errors.iter().map(ToString::to_string).collect::<Vec<_>>(),["adv.lemma:26..37: 'consumer' starts at 2025-01-01, but no version of 'dep' is active until 2025-06-01. Give 'consumer' an effective_from on or after 2025-06-01, or add a 'dep' without effective_from."]);
}

// Consumer starts before any dep body exists (half-open coverage).
#[test]
fn adversarial_consumer_starts_before_dep_first_effective_errors() {
    let mut engine = Engine::new();
    engine
        .load((
            "adv2.lemma",
            r#"
spec consumer 2025-03-01
uses d: dep
rule x: d.v

spec dep 2025-08-01
data v: 1
"#,
        ))
        .unwrap();
    let errors = engine
        .validate()
        .expect_err("incompatible dependency across selection boundaries");
    assert_eq!(errors.iter().map(ToString::to_string).collect::<Vec<_>>(),["adv2.lemma:26..37: 'consumer' starts at 2025-03-01, but no version of 'dep' is active until 2025-08-01. Give 'consumer' an effective_from on or after 2025-08-01, or add a 'dep' without effective_from."]);
}

// ============================================================================
// ADVERSARIAL — slice interface matrix (distinct failure shapes)
// ============================================================================

#[test]
fn selection_data_field_type_changes_number_to_text() {
    let mut engine = Engine::new();
    engine
        .load((
            "dep.lemma",
            r#"
spec dep 2025-01-01
data rate: number

spec dep 2025-07-01
data rate: text
"#,
        ))
        .unwrap();
    engine
        .load((
            "app.lemma",
            r#"
spec app 2025-01-01
uses d: dep
rule r: d.rate
"#,
        ))
        .unwrap();
    assert_incompatible(&engine, "app", "a common data type for the result");
}

#[test]
fn selection_rule_result_type_changes() {
    let mut engine = Engine::new();
    engine
        .load((
            "dep.lemma",
            r#"
spec dep 2025-01-01
rule discount: 5

spec dep 2025-07-01
rule discount: true
"#,
        ))
        .unwrap();
    engine
        .load((
            "app.lemma",
            r#"
spec app 2025-01-01
uses d: dep
rule out: d.discount
"#,
        ))
        .unwrap();
    assert_incompatible(&engine, "app", "a common data type for the result");
}

#[test]
fn selection_named_type_adds_unit_across_slices() {
    let mut engine = Engine::new();
    engine
        .load((
            "dep.lemma",
            r#"
spec dep 2025-01-01
data money: measure
 -> unit eur: 1.0

spec dep 2025-07-01
data money: measure
 -> unit eur: 1.0
 -> unit usd: 1.1
"#,
        ))
        .unwrap();
    engine
        .load((
            "app.lemma",
            r#"
spec app 2025-01-01
uses dep
data m: dep.money
rule x: 1
"#,
        ))
        .unwrap();
    assert_incompatible(&engine, "app", "common constraints on money");
}

#[test]
fn selection_three_versions_middle_has_distinct_type() {
    let mut engine = Engine::new();
    engine
        .load((
            "dep.lemma",
            r#"
spec dep 2025-01-01
data rate: number

spec dep 2025-04-01
data rate: text

spec dep 2025-10-01
data rate: number
"#,
        ))
        .unwrap();
    engine
        .load((
            "app.lemma",
            r#"
spec app 2025-01-01
uses d: dep
rule r: d.rate
"#,
        ))
        .unwrap();
    assert_incompatible(&engine, "app", "a common data type for the result");
}

#[test]
fn prepared_invoice_selects_the_grandchild_without_moving_a_pinned_sibling() {
    let mut engine = Engine::new();
    engine
        .load(
            r#"
spec tariff
rule rate: 10%
spec tariff 2026-03-01
rule rate: 20%
spec schedule
uses tariff
rule rate: tariff.rate
spec invoice 2025
uses current: schedule
uses original: schedule 2025-01-01
data amount: number
rule tax: amount * current.rate
rule previous: amount * original.rate
"#,
        )
        .unwrap();
    let plan = engine.plan("invoice").unwrap();
    for (at, tax) in [("2026-02-28", 10), ("2026-03-01", 20), ("2025-01-01", 10)] {
        let answer = plan
            .evaluate(at, at, lemma_engine::data! {"amount":100})
            .unwrap();
        assert_eq!(answer["tax"], tax);
        assert_eq!(answer["previous"], 10);
    }
}

#[test]
fn inherited_inputs_only_reach_the_active_application() {
    let mut engine = Engine::new();
    engine
        .load(
            r#"
spec factors
data units: number
rule net: units
spec factors 2026
data discount: number -> default 1
data units: number
rule net: units - discount
spec invoice
uses f: factors
rule quantity: f.net
"#,
        )
        .unwrap();
    let plan = engine.plan("invoice").unwrap();
    let discounted = || lemma_engine::data! {"f.units":10,"f.discount":2};
    assert!(plan.evaluate("2025", "2025", discounted()).is_err());
    assert_eq!(
        plan.evaluate("2026", "2026", discounted()).unwrap()["quantity"],
        8
    );
    assert_eq!(
        plan.evaluate("2025", "2025", lemma_engine::data! {"f.units":10})
            .unwrap()["quantity"],
        10
    );
}

#[test]
fn invoice_rows_follow_the_request_even_when_input_labels_move() {
    let mut engine = Engine::new();
    engine
        .load(
            r#"
spec tariff 2025
data income: number
data deduction: number
rule tax: (income - deduction) * 20%
spec tariff 2026
data deduction: number
data income: number
rule tax: (income - deduction) * 30%
spec invoice 2025
data staff: band list
uses band: tariff
rule total: staff -> sum tax
"#,
        )
        .unwrap();
    let plan = engine.plan("invoice").unwrap();
    for (at, want) in [("2025", 20), ("2026", 30), ("2025", 20)] {
        let data = lemma_engine::data! {"staff":[{"income":60,"deduction":10},{"income":70,"deduction":20}]};
        assert_eq!(plan.evaluate(at, at, data).unwrap()["total"], want);
    }
}

#[test]
fn one_plan_exposes_each_root_interface_at_its_own_instant() {
    let mut engine = Engine::new();
    engine
        .load(
            r#"
spec rate
data percent: number
rule factor: percent / 100
spec rate 2026
data surcharge: number -> default 1
data percent: number
rule factor: (percent + surcharge) / 100
spec invoice 2025
uses rate
data net: number
rule tax: net * rate.factor
spec invoice 2027
data gross: number
rule tax: gross / 6
rule net: gross - tax
"#,
        )
        .unwrap();
    let plan = engine.plan("invoice").unwrap();
    assert!(plan
        .analysis("2027")
        .unwrap()
        .root_member("gross")
        .is_some());
    assert!(plan.analysis("2027").unwrap().root_member("rate").is_none());
    assert_eq!(
        plan.evaluate("2027", "2027", lemma_engine::data! {"gross":120})
            .unwrap()["net"],
        100
    );
    for (date, expected) in [("2026", 21), ("2025", 20), ("2026", 21)] {
        let answer = plan
            .evaluate(
                date,
                date,
                lemma_engine::data! {"rate.percent":20,"net":100},
            )
            .unwrap();
        assert_eq!(answer["tax"], expected);
        let trace = answer["tax"].explain();
        assert_eq!(trace.root().unwrap().spec, "invoice");
        assert_eq!(
            trace.root().unwrap().format().unwrap(),
            expected.to_string()
        );
        assert!(trace
            .steps()
            .iter()
            .any(|step| step.spec == "rate" && step.member.as_deref() == Some("factor")));
        assert!(answer.get("gross").is_none());
        assert_eq!(answer.get("rate.percent").unwrap(), 20);
        let missing = plan
            .evaluate(date, date, lemma_engine::data! {"net":100})
            .unwrap();
        assert_eq!(missing["tax"].open().paths(), ["rate.percent"]);
        assert!(plan
            .evaluate(date, date, lemma_engine::data! {"gross":120})
            .is_err());
    }
    assert_eq!(
        plan.evaluate("2027", "2027", lemma_engine::data! {"gross":60})
            .unwrap()["tax"],
        10
    );
}

#[test]
fn global_inputs_stay_in_the_selected_root() {
    let mut engine = Engine::new();
    engine.load("spec rates\ndata vat: number\nspec invoice 2025\nuses global current: rates\nrule tax: current.vat\nspec invoice 2026\nuses global current: rates\nrule tax: current.vat * 2").unwrap();
    let plan = engine.plan("invoice").unwrap();
    for (date, tax) in [("2026", 40), ("2025", 20)] {
        assert_eq!(
            plan.evaluate(date, date, lemma_engine::data! {"current.vat":20})
                .unwrap()["tax"],
            tax
        );
    }
}

#[test]
fn written_catalog_uses_the_evaluation_date_even_across_root_versions() {
    for import in ["uses item", "uses article: item"] {
        let row = if import == "uses item" {
            "item"
        } else {
            "article"
        };
        for later in ["", "spec shop 2026\nrule total: 25"] {
            let mut engine = Engine::new();
            engine
                .load(
                    format!(
                        r#"
spec item
data price: number
rule amount: price * 2
spec item 2025-06-01
data price: number
rule amount: price * 3
spec shop
{import}
rule items: {row} list -> add price: 5
rule total: items -> sum amount
{later}
"#
                    )
                    .as_str(),
                )
                .unwrap();
            engine.validate().unwrap();
            let plan = engine.plan("shop").unwrap();
            for evaluation_at in ["2025", "2025-07-01", "2026"] {
                for (day, total) in [
                    ("2025-05-31", 10),
                    ("2025-06-01", 15),
                    ("2026", if later.is_empty() { 15 } else { 25 }),
                ] {
                    let answer = plan
                        .evaluate(day, evaluation_at, lemma_engine::data! {})
                        .unwrap();
                    assert_eq!(answer["total"], total, "{evaluation_at} at {day}");
                }
            }
        }
    }
}

#[test]
fn written_catalog_checks_each_reachable_row_interface() {
    for (change, message) in [
        ("rule renamed: price * 3", "has no property 'amount'"),
        (
            "rule amount: \"waived\"",
            "a common data type for the result",
        ),
    ] {
        let mut engine = Engine::new();
        engine
            .load(
                format!(
                    r#"
spec item
data price: number
rule amount: price * 2
spec item 2025-06-01
data price: number
{change}
spec item 2026
data price: number
rule amount: price
spec shop
uses item
rule items: item list -> add price: 5
rule total: items -> sum amount
"#
                )
                .as_str(),
            )
            .unwrap();
        assert_incompatible(&engine, "shop", message);
    }
}

#[test]
fn written_catalog_resolves_fields_by_name_for_each_version() {
    for rows in ["add price: 5, quantity: 2", "add order"] {
        let mut engine = Engine::new();
        engine
            .load(&format!(
                r#"
spec item
data price: number
data quantity: number
rule amount: price * quantity
spec item 2025-06-01
data quantity: number
data price: number
rule discount: 1
rule amount: price * quantity - discount
spec shop
uses item
uses order: item -> with price: 5, quantity: 2
rule items: item list -> {rows} -> key price
rule selected: items -> first
rule total: selected.amount
rule found: (items -> find 5).amount
rule first_amount: (items -> first).amount
"#
            ))
            .unwrap();
        let plan = engine.plan("shop").unwrap();
        for (day, total) in [("2025", 10), ("2025-06-01", 9)] {
            let answer = plan.evaluate(day, day, lemma_engine::data! {}).unwrap();
            for rule in ["total", "found", "first_amount"] {
                assert_eq!(answer[rule], total, "{rows} {day} {rule}");
            }
        }
    }
}

#[test]
fn written_catalog_respects_transitive_changes_and_pinned_rows() {
    let mut engine = Engine::new();
    engine
        .load(
            r#"
spec tariff
rule rate: 2
spec tariff 2025-06-01
rule rate: 3
spec item
uses tariff
data price: number
rule amount: price * tariff.rate
spec shop
uses item
uses original: item 2025-01-01
rule current_items: item list -> add price: 5
rule original_items: original list -> add price: 5
rule total: current_items -> sum amount
rule previous: original_items -> sum amount
"#,
        )
        .unwrap();
    let plan = engine.plan("shop").unwrap();
    let answer = plan
        .evaluate("2025-06-01", "2025-06-01", lemma_engine::data! {})
        .unwrap();
    assert_eq!(answer["total"], 15);
    assert_eq!(answer["previous"], 10);
}

#[test]
fn written_catalog_checks_bound_field_constraints_inside_the_consumer_period() {
    let mut engine = Engine::new();
    engine
        .load(
            r#"
spec item
data price: number -> maximum 10
spec item 2025-06-01
data price: number -> maximum 20
spec shop
uses item
rule items: item list -> add price: 5
rule total: items -> sum price
"#,
        )
        .unwrap();
    assert_incompatible(&engine, "shop", "common constraints on price");
}

#[test]
fn written_catalog_forwards_lists_to_each_row_version() {
    let mut engine = Engine::new();
    engine
        .load(
            r#"
spec item
data price: number
spec basket
uses item
data lines: item list
rule amount: lines -> sum price
spec basket 2025-06-01
uses item
data lines: item list
rule amount: (lines -> sum price) * 2
spec shop
uses item
uses basket
rule items: item list -> add price: 5
rule baskets: basket list -> add lines: items
rule total: baskets -> sum amount
"#,
        )
        .unwrap();
    let plan = engine.plan("shop").unwrap();
    for (day, total) in [("2025", 5), ("2025-06-01", 10)] {
        let answer = plan.evaluate(day, day, lemma_engine::data! {}).unwrap();
        assert_eq!(answer["total"], total);
    }
}

#[test]
fn written_catalog_inline_selection_returns_a_row() {
    let mut engine = Engine::new();
    engine
        .load(
            r#"
spec item
data price: number
rule amount: price * 2
spec item 2025-06-01
data price: number
rule amount: price * 3
spec item 2026
rule renamed: 1
spec shop
uses item
rule selected: item list -> add price: 5 -> first
rule total: selected.amount
spec shop 2026
rule total: 25
"#,
        )
        .unwrap();
    engine.validate().unwrap();
    let plan = engine.plan("shop").unwrap();
    for (day, total) in [("2025", 10), ("2025-06-01", 15), ("2026", 25)] {
        let answer = plan.evaluate(day, day, lemma_engine::data! {}).unwrap();
        assert_eq!(answer["total"], total);
    }
}
