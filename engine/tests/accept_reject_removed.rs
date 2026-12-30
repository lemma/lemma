#![cfg(feature = "compiler")]

#[path = "support/document.rs"]
pub mod document;
use lemma_engine::Engine;
#[test]
fn accept_and_reject_are_not_boolean_data_literals() {
    for keyword in ["accept", "reject"] {
        let code = format!("spec test\ndata flag: {keyword}");
        let err =
            document::plan_all(&mut Engine::new(), code.as_str()).expect_err("unknown identifier");
        let lemma_engine::Error::Source(issue) = err else {
            panic!("{err:?}")
        };
        let at = issue.source.unwrap();
        let message = issue.message;
        assert_eq!(message, format!("Unknown data type '{keyword}'."));
        assert_eq!(&code[at.start..at.end], format!("data flag: {keyword}"));
    }
}

#[test]
fn accept_and_reject_are_not_boolean_rule_literals() {
    for keyword in ["accept", "reject"] {
        let code = format!("spec test\nrule r: {keyword}");
        let err =
            document::plan_all(&mut Engine::new(), code.as_str()).expect_err("unknown identifier");
        let lemma_engine::Error::Source(issue) = err else {
            panic!("{err:?}")
        };
        let at = issue.source.unwrap();
        let message = issue.message;
        assert_eq!(message, format!("Spec 'test' has no property '{keyword}'."));
        assert_eq!(&code[at.start..at.end], keyword);
    }
}

#[test]
fn accept_and_reject_are_ordinary_identifiers() {
    let mut engine = lemma_engine::Engine::new();
    engine
        .load(
            r#"
spec test
data accept: number
rule reject: accept
"#,
        )
        .expect("accept/reject as identifiers must load");
    let response = engine
        .evaluate("test", "2026", "2026", lemma_engine::data! {"accept":1})
        .expect("evaluate");
    assert!(response["reject"].violations().is_empty());
    assert_eq!(response["reject"], 1);
}
