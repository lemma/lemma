#![cfg(feature = "compiler")]

//! `lower` / `upper` read the ordered endpoints of a range.

#[path = "support/document.rs"]
pub mod document;

#[test]
fn number_endpoints_follow_written_order() {
    let code = r#"spec test
rule lo: lower (5...10)
rule hi: upper (5...10)"#;
    let values = document::evaluate(code, "test");
    assert_eq!(values["lo"].format().expect("endpoint"), "5");
    assert_eq!(values["hi"].format().expect("endpoint"), "10");
}

#[test]
fn reversed_number_range_orders_endpoints() {
    let code = r#"spec test
rule lo: lower (10...5)
rule hi: upper (10...5)"#;
    let values = document::evaluate(code, "test");
    assert_eq!(values["lo"].format().expect("endpoint"), "5");
    assert_eq!(values["hi"].format().expect("endpoint"), "10");
}

#[test]
fn date_endpoints() {
    let code = r#"spec test
rule lo: lower (2024-01-01...2024-06-15)
rule hi: upper (2024-01-01...2024-06-15)
rule start: 2024-01-01
rule end: 2024-06-15"#;
    let values = document::evaluate(code, "test");
    assert_eq!(
        values["lo"].format().expect("endpoint"),
        values["start"].format().expect("endpoint")
    );
    assert_eq!(
        values["hi"].format().expect("endpoint"),
        values["end"].format().expect("endpoint")
    );
}

#[test]
fn time_endpoints() {
    let code = r#"spec test
rule lo: lower (09:00...17:00)
rule hi: upper (09:00...17:00)
rule start: 09:00
rule end: 17:00"#;
    let values = document::evaluate(code, "test");
    assert_eq!(
        values["lo"].format().expect("endpoint"),
        values["start"].format().expect("endpoint")
    );
    assert_eq!(
        values["hi"].format().expect("endpoint"),
        values["end"].format().expect("endpoint")
    );
}

#[test]
fn measure_endpoint_keeps_written_unit() {
    let code = r#"spec test
uses lemma units
rule lo: lower (30 kilogram...35 kilogram)
rule hi: upper (30 kilogram...35 kilogram)
rule start: 30 kilogram
rule end: 35 kilogram"#;
    let values = document::evaluate(code, "test");
    assert_eq!(
        values["lo"].format().expect("endpoint"),
        values["start"].format().expect("endpoint")
    );
    assert_eq!(
        values["hi"].format().expect("endpoint"),
        values["end"].format().expect("endpoint")
    );
}

#[test]
fn named_money_range_endpoint_is_money() {
    let code = r#"spec test
data money: measure
  -> unit eur: 1
data band: money range
rule start: lower band"#;
    let plan = document::load_ok(code).plan("test").expect("plan");
    assert_eq!(plan.measure_name("2026-03-07", "start"), Some("money"));
    use lemma_engine::InputValue::Amount;
    let answer = plan.evaluate("2026-03-07", "2026-03-07", lemma_engine::data!{"band":Amount(10.into(),"eur".into())..Amount(40.into(),"eur".into())}).expect("evaluate");
    assert!(answer["start"].violations().is_empty());
    assert_eq!(answer["start"].format(), Some("10 eur"));
}

#[test]
fn ratio_endpoints() {
    let code = r#"spec test
rule lo: lower (10%...50%)
rule hi: upper (10%...50%)
rule start: 10%
rule end: 50%"#;
    let values = document::evaluate(code, "test");
    assert_eq!(
        values["lo"].format().expect("endpoint"),
        values["start"].format().expect("endpoint")
    );
    assert_eq!(
        values["hi"].format().expect("endpoint"),
        values["end"].format().expect("endpoint")
    );
}

#[test]
fn calendar_endpoints() {
    let code = r#"spec test
uses lemma units
rule lo: lower (18 year...67 year)
rule hi: upper (18 year...67 year)
rule start: 18 year
rule end: 67 year"#;
    let values = document::evaluate(code, "test");
    assert_eq!(
        values["lo"].format().expect("endpoint"),
        values["start"].format().expect("endpoint")
    );
    assert_eq!(
        values["hi"].format().expect("endpoint"),
        values["end"].format().expect("endpoint")
    );
}

#[test]
fn past_window_endpoints_match_now() {
    let code = r#"spec test
uses lemma units
rule start: lower (past 7 day)
rule from_now: now - 7 day
rule end: upper (past 7 day)
rule today: now"#;
    let values = document::with_clock(code, "2026-03-08T12:00:00Z");
    assert_eq!(
        values["start"].format().expect("endpoint"),
        values["from_now"].format().expect("endpoint")
    );
    assert_eq!(
        values["end"].format().expect("endpoint"),
        values["today"].format().expect("endpoint")
    );
}

#[test]
fn data_range_endpoints() {
    let code = r#"spec test
data tier: number range
rule lo: lower tier
rule hi: upper tier"#;
    let values = document::load_ok(code)
        .evaluate("test", "2026", "2026", lemma_engine::data! {"tier":3..9})
        .expect("tier");
    assert_eq!(values["lo"].format().expect("endpoint"), "3");
    assert_eq!(values["hi"].format().expect("endpoint"), "9");
}

#[test]
fn vetoed_range_propagates() {
    let code = r#"spec test
data closed: boolean
rule band:
  0...10
  unless closed then veto "closed"
rule start: lower band"#;
    let answer = document::load_ok(code)
        .evaluate(
            "test",
            "2026-03-07",
            "2026-03-07",
            lemma_engine::data! {"closed":true},
        )
        .expect("evaluate");
    let violations = answer["start"].violations();
    assert_eq!(violations.len(), 1);
    assert_eq!(violations[0].requirement, lemma_engine::Requirement::Stated);
    assert_eq!(violations[0].message.as_deref(), Some("closed"));
}

#[test]
fn non_range_operand_is_a_planning_error() {
    document::expect_plan_error(
        r#"spec test
rule bad: lower 5"#,
        "requires a range",
    );
    document::expect_plan_error(
        r#"spec test
rule bad: upper true"#,
        "requires a range",
    );
}
