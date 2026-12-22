#![cfg(feature = "compiler")]

#[path = "support/document.rs"]
pub mod document;
const SPEC: &str = r#"
spec t
data s: text
  -> option "a"
  -> option "b"
  -> option "c"
data x: number

rule r: 0
  unless s is "a" and x > 1 and x < 100 then 10
  unless s is "a" and x > 5 and x < 200 then 20
  unless s is "b" and x > 2 and x < 50 then 30
  unless s is "b" and x > 7 then 40
"#;

#[test]
fn explanation_conjunctive_nest_follows_last_matching_unless() {
    let engine = document::load_ok(SPEC);
    let cases = [
        ("a", 0, 0),
        ("a", 3, 10),
        ("a", 7, 20),
        ("a", 150, 20),
        ("b", 1, 0),
        ("b", 3, 30),
        ("b", 8, 40),
        ("c", 7, 0),
    ];
    for (s, x, expected) in cases {
        let response = engine
            .evaluate(
                "t",
                "2026-10-05",
                "2026-10-05",
                lemma_engine::data! {"s":s,"x":x},
            )
            .expect("evaluate");
        let rule = &response["r"];
        assert_eq!(*rule, expected, "s={s} x={x}");
        assert!(
            !rule.explain().is_empty(),
            "s={s} x={x} missing explanation"
        );
    }
}
