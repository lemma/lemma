#![cfg(feature = "compiler")]

#[path = "support/document.rs"]
pub mod document;
const FILM_ACCESS: &str = r#"
spec premium_membership
uses lemma std
data start: date
data length: std.calendar
rule valid: now in start...start + length

spec film_access
uses premium_membership
data type: text
  -> option "rental"
  -> option "purchase"
data views_consumed: number
data premium_member: boolean
rule max_views: 3
  unless premium_membership.valid then 10
  unless premium_member then 5
rule can_view: no
  unless type is "rental" and views_consumed < max_views then yes
  unless type is "purchase" then yes
"#;
#[test]
fn evaluate_omits_membership_dates_when_premium_member_true() {
    let a = document::load_ok(FILM_ACCESS)
        .evaluate(
            "film_access",
            "2027-02-14T12:00:00Z",
            lemma_engine::data! {"type":"rental","views_consumed":6,"now":lemma_engine::InputValue::Date("2027-02-14T12:00:00Z".into()),"premium_member":true},
        )
        .unwrap();
    assert!(matches!(
        a["can_view"].value(),
        Some(lemma_engine::Value::Boolean(false))
    ));
}

#[test]
fn evaluate_includes_membership_dates_when_premium_member_false() {
    let a = document::load_ok(FILM_ACCESS)
        .evaluate(
            "film_access",
            "2027-02-14T12:00:00Z",
            lemma_engine::data! {"type":"rental","views_consumed":6,"now":lemma_engine::InputValue::Date("2027-02-14T12:00:00Z".into()),"premium_member":false},
        )
        .unwrap();
    assert_eq!(
        document::present_paths(&a, "can_view"),
        ["premium_membership.start", "premium_membership.length"]
    );
}

#[test]
fn evaluate_includes_membership_dates_when_premium_member_unknown() {
    let a = document::load_ok(FILM_ACCESS)
        .evaluate(
            "film_access",
            "2027-02-14T12:00:00Z",
            lemma_engine::data! {"type":"rental","views_consumed":6,"now":lemma_engine::InputValue::Date("2027-02-14T12:00:00Z".into())},
        )
        .unwrap();
    assert_eq!(document::present_paths(&a, "can_view"), ["premium_member"]);
    for key in [
        "premium_member",
        "premium_membership.start",
        "premium_membership.length",
    ] {
        assert!(a["can_view"].needed().contains(key), "{key}");
    }
}

#[test]
fn repeated_numeric_guards_retain_priority_and_lazy_results() {
    use lemma_engine::data;
    use std::fmt::Write;
    let mut source =
        String::from("spec invoice\ndata code: number\ndata discount: number\nrule amount: 99\n");
    for i in (0..100).rev() {
        writeln!(source, "  unless code is {i} then {i}").unwrap();
    }
    source.push_str("  unless code is 49 then discount\n  unless code is 3 then 700\n  unless code is 49.0 then 120\n  unless code is 78 then discount\n");
    let plan = document::load_ok(&source).plan("invoice", "2026").unwrap();
    for (code, expected) in [
        (0, 0),
        (3, 700),
        (20, 20),
        (49, 120),
        (51, 51),
        (99, 99),
        (101, 99),
    ] {
        let answer = plan.evaluate(data! {"code":code}).unwrap();
        assert_eq!(answer["amount"], expected);
        let explanation = answer["amount"].explain();
        assert_eq!(explanation.body(), expected.to_string());
        assert!(!explanation.to_string().contains("choose"));
        assert!(!explanation.to_string().contains("─ lt"));
        if code == 20 {
            assert!(explanation
                .conditions()
                .contains(&("code is 20".into(), true)));
        }
        assert!(answer["amount"].needed().is_empty());
        assert!(answer["amount"]
            .explain()
            .to_string()
            .contains(&format!("code: {code}")));
    }
    let missing = plan.evaluate(data! {"code":78}).unwrap();
    assert_eq!(missing["amount"].needed().paths(), ["discount"]);
    let unknown = plan.evaluate(data! {}).unwrap();
    assert_eq!(unknown["amount"].violations()[0].path, "code");
    assert!(unknown["amount"].needed().contains("discount"));
}

#[test]
fn mixed_guards_keep_written_priority_across_groups() {
    use lemma_engine::data;
    use std::fmt::Write;

    let mut source =
        String::from("spec invoice\ndata code: number\ndata rush: boolean\nrule amount: 0\n");
    for code in 1..=35 {
        writeln!(source, "  unless code is {code} then {code}").unwrap();
    }
    source.push_str("  unless rush then 100\n  unless code > 40 then 200\n");
    let plan = document::load_ok(&source).plan("invoice", "2026").unwrap();
    for (code, rush, expected) in [
        (1, false, 1),
        (24, true, 100),
        (41, true, 200),
        (40, false, 0),
    ] {
        let answer = plan.evaluate(data! {"code":code,"rush":rush}).unwrap();
        assert_eq!(answer["amount"], expected);
        let trace = answer["amount"].explain();
        assert_eq!(trace.body(), expected.to_string());
        assert!(!trace.to_string().contains("choose"));
    }
    let missing = plan.evaluate(data! {"code":1}).unwrap();
    assert_eq!(missing["amount"].violations()[0].path, "rush");
}
