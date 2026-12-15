#![cfg(feature = "compiler")]

#[path = "support/document.rs"]
pub mod document;
const FILM_ACCESS: &str = r#"
spec premium_membership
uses lemma std
data start: date
data length: std.calendar
rule valid: std.now in start...start + length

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
            lemma_engine::data! {"type":"rental","views_consumed":6,"std.now":lemma_engine::InputValue::Date("2027-02-14T12:00:00Z".into()),"premium_member":true},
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
            lemma_engine::data! {"type":"rental","views_consumed":6,"std.now":lemma_engine::InputValue::Date("2027-02-14T12:00:00Z".into()),"premium_member":false},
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
            lemma_engine::data! {"type":"rental","views_consumed":6,"std.now":lemma_engine::InputValue::Date("2027-02-14T12:00:00Z".into())},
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
