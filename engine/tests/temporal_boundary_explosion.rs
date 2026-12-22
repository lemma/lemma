#![cfg(feature = "compiler")]

//! Adversarial: `effective_dates` unions every `effective_from` in the context; a consumer
//! whose range contains many foreign boundaries must still plan and evaluate consistently.

use lemma_engine::{data, Engine};

#[test]
fn many_global_boundaries_inside_consumer_range_plan_at_each_still_consistent() {
    let mut src = String::from(
        r#"spec stable
data v: 1

spec consumer 2025-01-01
uses s: stable
rule out: s.v

"#,
    );
    for m in 2..=11 {
        src.push_str(&format!("spec noise{m} 2025-{m:02}-15\ndata x: {m}\n\n"));
    }

    let mut engine = Engine::new();
    engine
        .load(("big.lemma", src.as_str()))
        .expect("many specs with boundaries inside consumer range");

    for month in 1..=12 {
        let d = format!("2025-{month:02}-05");
        let r = engine.evaluate("consumer", &d, &d, data! {});
        assert!(r.is_ok(), "month {month}: {:?}", r.err());
        let resp = r.unwrap();
        assert_eq!(resp["out"], 1, "month {month}");
    }
}
