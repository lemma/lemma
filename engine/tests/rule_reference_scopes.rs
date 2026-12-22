#![cfg(feature = "compiler")]

//! A rule reference reads the rule of the plan whose cell it is: a template's
//! reference reads the template's rule, even where the consumer has a rule of
//! the same name at another position.

use lemma_engine::{data, Engine};

const SOURCE: &str = r#"
spec tariff
data weight: number
rule handling: 3
rule surcharge: weight * 2 + handling

spec invoice
uses parcel: tariff
data base: number
rule net: base + handling
rule handling: 1000
rule shipping: parcel.surcharge
rule gross: net + shipping
"#;

#[test]
fn a_template_rule_reference_reads_the_template_rule() {
    let mut engine = Engine::new();
    engine.load(SOURCE).expect("load");
    let answer = engine
        .evaluate(
            "invoice",
            "2026-01-01",
            "2026-01-01",
            data! {"base":100,"parcel.weight":4},
        )
        .expect("evaluate");
    assert_eq!(answer["shipping"], 11);
    assert_eq!(answer["net"], 1100);
    assert_eq!(answer["gross"], 1111);
}
