#![cfg(feature = "compiler")]

#[path = "support/document.rs"]
pub mod document;

#[test]
fn cross_rule_sqrt_product_is_exact_two() {
    let a = document::load_ok(
        r#"
spec test
rule sqrt_two: sqrt 2
rule sqrt_product: sqrt_two * sqrt_two
"#,
    )
    .evaluate("test", "2026", lemma_engine::data! {})
    .unwrap();
    assert_eq!(a["sqrt_product"], 2);
}

#[test]
fn cross_rule_log_exp_is_exact_one() {
    let a = document::load_ok(
        r#"
spec t
rule a: exp 1
rule b: log a
"#,
    )
    .evaluate("t", "2026", lemma_engine::data! {})
    .unwrap();
    assert_eq!(a["b"], 1);
}

#[test]
fn rule_chain_quadruple_is_exact_two_hundred() {
    let a = document::load_ok(
        r#"
spec t
data base_value: 50
rule doubled: base_value * 2
rule quadruple: doubled * 2
"#,
    )
    .evaluate("t", "2026", lemma_engine::data! {})
    .unwrap();
    assert_eq!(a["quadruple"], 200);
}
