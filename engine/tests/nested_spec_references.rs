#![cfg(feature = "compiler")]

use lemma_engine::{data, Engine};
use rust_decimal::Decimal;

/// Rule references work through one level of spec reference.
#[test]
fn test_single_level_spec_ref_with_rule_reference() {
    let mut engine = Engine::new();

    let base_spec = r#"
spec pricing
data base_price: 100
data tax_rate: 21%
rule tax_amount: base_price * tax_rate
rule final_price: base_price + tax_amount
"#;

    let line_item_spec = r#"
spec line_item
uses pricing
data quantity: 10
rule line_total: pricing.final_price * quantity
"#;

    engine.load(("pricing.lemma", base_spec)).unwrap();
    engine.load(("line_item.lemma", line_item_spec)).unwrap();

    let response = engine
        .evaluate("line_item", "2026-01-01", "2026-01-01", data! {})
        .unwrap();
    let line_total = response.get("line_total").unwrap();

    // Should be: (100 * 1.21) * 10 = 1210
    assert!(line_total.violations().is_empty());
    let step = line_total.explain().last().expect("explanation");
    assert!(
        step.value().expect("value") == Decimal::from(1210),
        "unexpected line_total"
    );
}

/// Multi-level spec rule references should work correctly.
/// When spec A references spec B which references spec C,
/// rule references through the chain should resolve properly.
#[test]
fn test_multi_level_spec_rule_reference() {
    let mut engine = Engine::new();

    let base_spec = r#"
spec base
data value: 100
rule doubled: value * 2
"#;

    let middle_spec = r#"
spec middle
uses base_ref: base
rule middle_calc: base_ref.doubled + 50
"#;

    let top_spec = r#"
spec root_spec
uses middle_ref: middle
rule top_calc: middle_ref.middle_calc
"#;

    engine.load(base_spec).unwrap();
    engine.load(middle_spec).unwrap();
    engine.load(top_spec).unwrap();

    let response = engine
        .evaluate("root_spec", "2026-01-01", "2026-01-01", data! {})
        .unwrap();

    let top_calc = response
        .get("top_calc")
        .expect("top_calc rule not found in results");

    assert!(top_calc.violations().is_empty());
    let step = top_calc.explain().last().expect("explanation");
    assert!(
        step.value().expect("value") == Decimal::from(250),
        "unexpected top_calc"
    );
}

/// `data X: spec Y` RHS is rejected; spec imports use `uses`.
#[test]
fn test_data_spec_shorthand_rejected() {
    let mut engine = Engine::new();

    let specs = r#"
spec a
data x: spec other
"#;

    let errs = engine.load(specs).unwrap_err();
    let msg = errs.to_string();
    assert_eq!(
        msg,
        "source-1.lemma:3:9: Cannot import a spec with `data`; use `uses` Use `uses <spec_name>` or `uses <alias>: <spec_name>`"
    );
}

/// Accessing data through multi-level spec references with nested bindings works correctly.
#[test]
fn test_multi_level_data_access_through_spec_refs() {
    let mut engine = Engine::new();

    let base_spec = r#"
spec base
data value: 50
"#;

    let middle_spec = r#"
spec middle
uses config: base
  -> with value: 100
"#;

    let top_spec = r#"
spec root_spec
uses settings: middle
rule final_value: settings.config.value * 2
"#;

    engine.load(base_spec).unwrap();
    engine.load(middle_spec).unwrap();
    engine.load(top_spec).unwrap();

    let response = engine
        .evaluate("root_spec", "2026-01-01", "2026-01-01", data! {})
        .unwrap();
    let final_value = response.get("final_value").unwrap();

    // Should be: 100 * 2 = 200 (using the overridden value from middle)
    assert!(final_value.violations().is_empty());
    let step = final_value.explain().last().expect("explanation");
    assert!(
        step.value().expect("value") == Decimal::from(200),
        "unexpected final_value"
    );
}

/// Deep nested data bindings through multiple spec layers should work.
/// Overriding data like order.line.pricing.tax_rate through multiple levels.
#[test]
fn test_deep_nested_data_binding() {
    let mut engine = Engine::new();

    let pricing_spec = r#"
spec pricing
data base_price: 100
data tax_rate: 21%
rule tax_amount: base_price * tax_rate
rule final_price: base_price + tax_amount
"#;

    let line_item_spec = r#"
spec line_item
uses pricing
data quantity: 10
rule line_total: pricing.final_price * quantity
"#;

    let order_spec = r#"
spec order
uses line: line_item
  -> with pricing.tax_rate: 10%
  -> with quantity: 5
rule order_total: line.line_total
"#;

    engine.load(pricing_spec).unwrap();
    engine.load(line_item_spec).unwrap();
    engine.load(order_spec).unwrap();

    let response = engine
        .evaluate("order", "2026-01-01", "2026-01-01", data! {})
        .unwrap();

    let order_total = response
        .get("order_total")
        .expect("order_total rule not found");

    // base_price=100, tax_rate=10% (overridden), quantity=5
    // (100 * 1.10) * 5 = 550
    assert!(order_total.violations().is_empty());
    let step = order_total.explain().last().expect("explanation");
    assert!(
        step.value().expect("value") == Decimal::from(550),
        "unexpected order_total"
    );
}

/// Different data paths to the same base spec should produce different results
/// when bindings are applied. This tests that rule evaluation respects the specific
/// path through spec references.
#[test]
fn test_different_paths_different_results() {
    let mut engine = Engine::new();

    let base_spec = r#"
spec base
data price: 100
rule total: price * 1.21
"#;

    let wrapper_spec = r#"
spec wrapper
uses base
"#;

    let comparison_spec = r#"
spec comparison
uses path1: wrapper
uses path2: wrapper
  -> with base.price: 75
rule total1: path1.base.total
rule total2: path2.base.total
rule difference: total2 - total1
"#;

    engine.load(base_spec).unwrap();
    engine.load(wrapper_spec).unwrap();
    engine.load(comparison_spec).unwrap();

    let response = engine
        .evaluate("comparison", "2026-01-01", "2026-01-01", data! {})
        .unwrap();

    let total1 = response.get("total1").unwrap();
    let total2 = response.get("total2").unwrap();
    let difference = response.get("difference").unwrap();

    // path1: 100 * 1.21 = 121
    assert!(total1.violations().is_empty());
    let step = total1.explain().last().expect("explanation");
    assert!(
        step.value().expect("value") == Decimal::from(121),
        "unexpected total1"
    );
    // path2: 75 * 1.21 = 90.75
    assert!(total2.violations().is_empty());
    let step = total2.explain().last().expect("explanation");
    assert!(
        step.value().expect("value") == Decimal::new(9075, 2),
        "unexpected total2"
    );
    // difference: 90.75 - 121 = -30.25
    assert!(difference.violations().is_empty());
    let step = difference.explain().last().expect("explanation");
    assert!(
        step.value().expect("value") == Decimal::new(-3025, 2),
        "unexpected difference"
    );
}

/// Multiple independent spec references in a single spec should all work.
/// Each reference should be independently resolvable.
#[test]
fn test_multiple_independent_spec_refs() {
    let mut engine = Engine::new();

    let config1_spec = r#"
spec config1
data value: 100
rule doubled: value * 2
"#;

    let config2_spec = r#"
spec config2
data value: 50
rule tripled: value * 3
"#;

    let combined_spec = r#"
spec combined
uses c1: config1
uses c2: config2
rule added: c1.doubled + c2.tripled
rule multiplied: c1.value * c2.value
"#;

    engine.load(config1_spec).unwrap();
    engine.load(config2_spec).unwrap();
    engine.load(combined_spec).unwrap();

    let response = engine
        .evaluate("combined", "2026-01-01", "2026-01-01", data! {})
        .unwrap();

    let sum = response.get("added").unwrap();
    let product = response.get("multiplied").unwrap();

    // sum: (100 * 2) + (50 * 3) = 200 + 150 = 350
    assert!(sum.violations().is_empty());
    let step = sum.explain().last().expect("explanation");
    assert!(
        step.value().expect("value") == Decimal::from(350),
        "unexpected sum"
    );
    // product: 100 * 50 = 5000
    assert!(product.violations().is_empty());
    let step = product.explain().last().expect("explanation");
    assert!(
        step.value().expect("value") == Decimal::from(5000),
        "unexpected product"
    );
}

/// Referencing rules from a spec that itself has spec references.
/// This tests transitive rule dependencies across spec boundaries.
#[test]
fn test_transitive_rule_dependencies() {
    let mut engine = Engine::new();

    let base_spec = r#"
spec base
data x: 10
rule x_squared: x * x
"#;

    let middle_spec = r#"
spec middle
uses base_config: base
  -> with x: 20
rule x_squared_plus_ten: base_config.x_squared + 10
"#;

    let top_spec = r#"
spec root_spec
uses middle_config: middle
rule final_result: middle_config.x_squared_plus_ten * 2
"#;

    engine.load(("base.lemma", base_spec)).unwrap();
    engine.load(("middle.lemma", middle_spec)).unwrap();
    engine.load(top_spec).unwrap();

    let response = engine
        .evaluate("root_spec", "2026-01-01", "2026-01-01", data! {})
        .unwrap();

    let final_result = response.get("final_result").unwrap();

    // x=20 (overridden), x_squared=400, x_squared_plus_ten=410, final=820
    assert!(final_result.violations().is_empty());
    let step = final_result.explain().last().expect("explanation");
    assert!(
        step.value().expect("value") == Decimal::from(820),
        "unexpected final_result"
    );
}

/// Overriding the same spec reference in different ways should produce
/// different results based on the specific binding path.
#[test]
fn test_same_spec_different_bindings() {
    let mut engine = Engine::new();

    let pricing_spec = r#"
spec pricing
data price: 100
data discount: 0%
rule discount_amount: price * discount
rule final_price: price - discount_amount
"#;

    let scenario_spec = r#"
spec scenarios
uses retail: pricing
  -> with discount: 5%

uses wholesale: pricing
  -> with discount: 15%
  -> with price: 80

rule retail_final: retail.final_price
rule wholesale_final: wholesale.final_price
rule price_difference: retail_final - wholesale_final
"#;

    engine.load(pricing_spec).unwrap();
    engine.load(scenario_spec).unwrap();

    let response = engine
        .evaluate("scenarios", "2026-01-01", "2026-01-01", data! {})
        .unwrap();

    let retail_final = response.get("retail_final").unwrap();
    let wholesale_final = response.get("wholesale_final").unwrap();
    let price_difference = response.get("price_difference").unwrap();

    // retail: 100 * (1 - 0.05) = 95
    assert!(retail_final.violations().is_empty());
    let step = retail_final.explain().last().expect("explanation");
    assert!(
        step.value().expect("value") == Decimal::from(95),
        "unexpected retail_final"
    );
    // wholesale: 80 * (1 - 0.15) = 68
    assert!(wholesale_final.violations().is_empty());
    let step = wholesale_final.explain().last().expect("explanation");
    assert!(
        step.value().expect("value") == Decimal::from(68),
        "unexpected wholesale_final"
    );
    // difference: 95 - 68 = 27
    assert!(price_difference.violations().is_empty());
    let step = price_difference.explain().last().expect("explanation");
    assert!(
        step.value().expect("value") == Decimal::from(27),
        "unexpected price_difference"
    );
}

/// `data …: spec …` RHS is rejected even when the LHS is dotted (use `with`).
#[test]
fn test_data_spec_shorthand_rejected_with_dotted_lhs() {
    let mut engine = Engine::new();

    let specs = r#"
spec a
rule x: 5

spec c
uses aa: a
rule y: aa.x > 1

spec d
uses cc: c
data cc.aa: spec a
rule yy: cc.y
"#;

    let errs = engine.load(specs).unwrap_err();
    let msg = errs.to_string();
    assert_eq!(
        msg,
        "source-1.lemma:11:13: Dotted paths require `uses` with `-> with`; `data` declares local names only. Use `uses alias: spec` with `  -> with path.to.slot: <value or reference>`."
    );
}

/// A deep binding may set an open input. The importing spec cannot reopen a sealed one.
#[test]
fn consumer_deep_binding_requires_an_open_slot_on_every_read() {
    let mut engine = Engine::new();
    let specs = r#"
spec leaf
data x: number

spec mid
uses j: leaf
  -> with x: 1
rule mx: j.x

spec outer
uses i: mid
  -> with j.x: 2
rule direct: i.j.x
rule via: i.mx
"#;
    engine.load(specs).expect("load");
    let error = engine.plan("outer").err().expect("inner binding is sealed");
    assert_eq!(
        error.to_string(),
        "source-1.lemma:54..63: duplicate binding for x"
    );

    let mut engine = Engine::new();
    let open = specs.replace("  -> with x: 1\n", "");
    engine.load(open.as_str()).expect("open leaf input");
    let response = engine
        .evaluate("outer", "2026-01-01", "2026-01-01", data! {})
        .expect("evaluate");
    for rule in ["direct", "via"] {
        assert_eq!(
            response.get(rule).expect("rule result"),
            2,
            "{rule} must read outer's deep binding"
        );
    }
}

/// A `with` binding to an owner rule that reads the bound import rule is a cycle.
#[test]
fn with_rule_binding_through_import_rule_cycle_is_rejected() {
    let mut engine = Engine::new();
    let specs = r#"
spec inner
data x: number
rule y: x

spec outer
uses s: inner
  -> with x: r
rule r: s.y
"#;
    engine.load(specs).expect("valid declarations");
    let msg = engine
        .plan("outer")
        .err()
        .expect("cycle must be rejected")
        .to_string();
    assert_eq!(
        msg,
        "source-1.lemma:68..77: Circular dependency (rules: r, s.y)\nsource-1.lemma:86..89: Related dependency\nsource-1.lemma:35..36: Related dependency\nsource-1.lemma:12..26: Related dependency"
    );
}
