include!("support/unavailable.rs");

unavailable! { fixtures;
use indexmap::IndexMap;
use lemma::{DateTimeValue, Engine, ErrorKind};
}
unavailable! { "Aggregate document validation diagnostics";
#[test]
fn accept_and_reject_are_not_boolean_data_literals() {
    for keyword in ["accept", "reject"] {
        let code = format!("spec test\ndata flag: {keyword}");
        let mut engine = Engine::new();
        let err = engine
            .load([(lemma::SourceType::Volatile, code)])
            .expect_err("must not load");
        assert_eq!(err.errors.len(), 1);
        let e = &err.errors[0];
        assert_eq!(e.kind(), ErrorKind::Validation);
        let msg = e.to_string();
        assert!(
            msg.contains(keyword) && msg.contains("Unknown parent"),
            "'{keyword}' must fail as unknown type parent, not boolean literal; got: {msg}"
        );
    }
}
}

unavailable! { "Aggregate document validation diagnostics";
#[test]
fn accept_and_reject_are_not_boolean_rule_literals() {
    for keyword in ["accept", "reject"] {
        let code = format!("spec test\nrule r: {keyword}");
        let mut engine = Engine::new();
        let err = engine
            .load([(lemma::SourceType::Volatile, code)])
            .expect_err("must not load");
        assert_eq!(err.errors.len(), 1);
        let e = &err.errors[0];
        assert_eq!(e.kind(), ErrorKind::Validation);
        let msg = e.to_string();
        assert!(
            msg.contains(keyword) && msg.contains("not found"),
            "'{keyword}' must fail as missing reference, not boolean literal; got: {msg}"
        );
    }
}
}

#[test]
fn accept_and_reject_are_ordinary_identifiers() {
    let mut engine = lemma_engine::Engine::new();
    engine.load(r#"
spec test
data accept: number
rule reject: accept
"#).expect("accept/reject as identifiers must load");
    let response = engine.evaluate("test","2026",lemma_engine::data!{"accept":1}).expect("evaluate");
    assert!(response["reject"].violations().is_empty());
    assert_eq!(response["reject"],1);
}
