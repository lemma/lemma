#![cfg(feature = "compiler")]

#[path = "support/document.rs"]
pub mod document;

#[test]
fn number_containment_is_half_open_and_reversed() {
    let code = r#"spec test
rule start: 3 in 3...5
rule end: 5 in 3...5
rule outside: 2 in 3...5
rule point: 5 in 5...5
rule reversed: 4 in 5...3"#;
    assert!(document::eval_bool(code, "test", "start"));
    assert!(!document::eval_bool(code, "test", "end"));
    assert!(!document::eval_bool(code, "test", "outside"));
    assert!(!document::eval_bool(code, "test", "point"));
    assert!(document::eval_bool(code, "test", "reversed"));
}

#[test]
fn number_mixed_addition_uses_range_size() {
    let code = r#"spec test
rule left: (3...5) + 2
rule right: 2 + (3...5)"#;
    assert_eq!(
        document::load_ok(code)
            .evaluate(
                "test",
                "2026-03-07T12:00:00Z",
                "2026-03-07T12:00:00Z",
                lemma_engine::data! {}
            )
            .expect("evaluate")["left"],
        4
    );
    assert_eq!(
        document::load_ok(code)
            .evaluate(
                "test",
                "2026-03-07T12:00:00Z",
                "2026-03-07T12:00:00Z",
                lemma_engine::data! {}
            )
            .expect("evaluate")["right"],
        4
    );
}

#[test]
fn number_mixed_subtraction_uses_range_size() {
    let code = r#"spec test
rule left: (3...5) - 2
rule right: 10 - (3...5)"#;
    assert_eq!(
        document::load_ok(code)
            .evaluate(
                "test",
                "2026-03-07T12:00:00Z",
                "2026-03-07T12:00:00Z",
                lemma_engine::data! {}
            )
            .expect("evaluate")["left"],
        0
    );
    assert_eq!(
        document::load_ok(code)
            .evaluate(
                "test",
                "2026-03-07T12:00:00Z",
                "2026-03-07T12:00:00Z",
                lemma_engine::data! {}
            )
            .expect("evaluate")["right"],
        8
    );
}

#[test]
fn number_range_span_is_independent_of_endpoint_order() {
    let code = r#"spec test
rule forward: (3...5) - (6...7)
rule reversed: (5...3) - (7...6)"#;
    assert_eq!(
        document::formatted(code, "test", "forward"),
        document::formatted(code, "test", "reversed")
    );
}

#[test]
fn number_range_arithmetic_and_comparison_use_sizes() {
    let code = r#"spec test
rule added: (3...5) + (6...7)
rule diff: (3...5) - (6...7)
rule gte: (3...5) >= 2
rule gt: (3...5) > 2
rule reversed_add: (5...3) + 2
rule reversed_cmp: (5...3) >= 0"#;
    assert_eq!(
        document::load_ok(code)
            .evaluate(
                "test",
                "2026-03-07T12:00:00Z",
                "2026-03-07T12:00:00Z",
                lemma_engine::data! {}
            )
            .expect("evaluate")["added"],
        3
    );
    assert_eq!(
        document::load_ok(code)
            .evaluate(
                "test",
                "2026-03-07T12:00:00Z",
                "2026-03-07T12:00:00Z",
                lemma_engine::data! {}
            )
            .expect("evaluate")["diff"],
        1
    );
    assert!(document::eval_bool(code, "test", "gte"));
    assert!(!document::eval_bool(code, "test", "gt"));
    assert_eq!(
        document::load_ok(code)
            .evaluate(
                "test",
                "2026-03-07T12:00:00Z",
                "2026-03-07T12:00:00Z",
                lemma_engine::data! {}
            )
            .expect("evaluate")["reversed_add"],
        4
    );
    assert!(document::eval_bool(code, "test", "reversed_cmp"));
}

#[test]
fn measure_mixed_arithmetic_uses_range_size() {
    let code = r#"spec test
data weight: measure -> unit gram: 1 -> unit kilogram: 1000
rule plus: (3 kilogram...5 kilogram) + 2 kilogram
rule rplus: 2 kilogram + (3 kilogram...5 kilogram)
rule minus: (3 kilogram...5 kilogram) - 2 kilogram
rule rminus: 5 kilogram - (3 kilogram...5 kilogram)"#;
    let answer = document::evaluate(code, "test");
    for (name, expected) in [("plus", 4), ("rplus", 4), ("minus", 0), ("rminus", 3)] {
        assert_eq!(
            answer[name].format().expect("amount"),
            format!("{expected} kilogram")
        );
    }
}

#[test]
fn measure_range_arithmetic_and_comparison_use_sizes() {
    let code = r#"spec test
data weight: measure -> unit gram: 1 -> unit kilogram: 1000
rule added: (3 kilogram...5 kilogram) + (6 kilogram...7 kilogram)
rule diff: (3 kilogram...5 kilogram) - (6 kilogram...7 kilogram)
rule cmp: (3 kilogram...5 kilogram) >= 2 kilogram"#;
    assert_eq!(document::formatted(code, "test", "added"), "3000 gram");
    assert_eq!(document::formatted(code, "test", "diff"), "1000 gram");
    assert!(document::eval_bool(code, "test", "cmp"));
}

#[test]
fn ratio_mixed_arithmetic_uses_range_size() {
    let code = r#"spec test
rule plus: (10%...50%) + 5%
rule rplus: 5% + (10%...50%)
rule minus: (10%...50%) - 40%
rule rminus: 60% - (10%...50%)"#;
    let answer = document::evaluate(code, "test");
    document::assert_percent(&answer["plus"], "45");
    document::assert_percent(&answer["rplus"], "45");
    document::assert_percent(&answer["minus"], "0");
    document::assert_percent(&answer["rminus"], "20");
}

#[test]
fn ratio_range_arithmetic_and_comparison_use_sizes() {
    let code = r#"spec test
rule added: (10%...50%) + (20%...30%)
rule diff: (10%...50%) - (20%...30%)
rule cmp: (10%...50%) >= 40%"#;
    let answer = document::evaluate(code, "test");
    document::assert_percent(&answer["added"], "50");
    document::assert_percent(&answer["diff"], "30");
    assert!(matches!(
        answer["cmp"].value(),
        Some(lemma_engine::Value::Boolean(true))
    ));
}

#[test]
fn date_mixed_duration_arithmetic_uses_range_size() {
    let code = r#"spec test
uses lemma units
rule plus: (2024-02-15...2024-03-15 + 1 day) as day as number
rule minus: (2024-02-15...2024-03-15 - 1 day) as day as number
rule rminus: (40 day - (2024-02-15...2024-03-15)) as day as number"#;
    let answer = document::evaluate(code, "test");
    assert_eq!(answer["plus"], 30);
    assert_eq!(answer["minus"], 28);
    assert_eq!(answer["rminus"], 11);
}

#[test]
fn date_range_arithmetic_and_comparison_use_sizes() {
    let code = r#"spec test
uses lemma units
rule added: ((2024-01-01...2024-01-03) + (2024-02-01...2024-02-02)) as day as number
rule diff: ((2024-01-01...2024-01-03) - (2024-02-01...2024-02-02)) as day as number
rule cmp: (2024-01-01...2024-01-03) >= 2 day
rule reversed: (2024-01-03...2024-01-01) as day as number"#;
    let answer = document::evaluate(code, "test");
    assert_eq!(answer["added"], 3);
    assert_eq!(answer["diff"], 1);
    assert!(matches!(
        answer["cmp"].value(),
        Some(lemma_engine::Value::Boolean(true))
    ));
    assert_eq!(answer["reversed"], 2);
}

#[test]
fn measure_range_arithmetic_rejects_mixed_families() {
    let code = r#"spec test
data weight: measure -> unit gram: 1 -> unit kilogram: 1000
data money: measure -> unit eur: 1
rule bad: (3 kilogram...5 kilogram) + (6 eur...7 eur)"#;
    document::expect_plan_error(code, "Cannot apply");
}
