#![cfg(feature = "compiler")]

use lemma_engine::{data, DiagnosticKind, Engine, Error, Span};
use serde_json::json;

#[test]
fn duplicate_across_files_is_one_problem_with_two_sites() {
    let source = "spec payment\ndata gross: number";
    let mut engine = Engine::new();
    engine.load(("payment.lemma", source)).unwrap();
    let err = engine.load(("fees.lemma", source)).unwrap_err();
    let Error::DuplicateSpec { first, second, .. } = &err else {
        panic!("{err:?}")
    };
    assert_eq!(
        serde_json::to_value(err.diagnostics()).unwrap(),
        json!([{
            "code":"duplicate_spec",
            "message":"Spec 'payment' is also declared elsewhere.","details":{"spec":"payment"},
            "source":second,
            "label":"Duplicate declaration",
            "related":[{"source":first,"label":"First declaration"}],
            "help":null,
            "suggestions":[]
        }])
    );
    assert_eq!(
        serde_json::to_value(&err).unwrap(),
        serde_json::to_value(err.diagnostics()).unwrap()
    );
}

#[test]
fn parse_and_validation_use_byte_offsets_and_separate_text() {
    let mut engine = Engine::new();
    let source = "spec pricing\ndata currency: \"€\"\nrule total: 10 ** 2";
    let err = engine.load(("pricing.lemma", source)).unwrap_err();
    let Error::Parse(parse) = &err else {
        panic!("{err:?}")
    };
    let d = parse.diagnostic();
    assert_eq!(d.kind, DiagnosticKind::Parsing);
    assert_eq!(d.message, "Expected an expression, found '*'");
    let start = source.rfind('*').unwrap();
    assert_eq!(
        d.source,
        Some(Span {
            file: "pricing.lemma".into(),
            start,
            end: start + 1
        })
    );
    assert_eq!(err.diagnostics(), [d]);

    let source = "spec pricing\nrule total: 3 + true\nrule tax: false / 3";
    engine.load(("pricing.lemma", source)).unwrap();
    let err = Error::Multiple(engine.validate().unwrap_err());
    let diagnostics = err.diagnostics();
    assert_eq!(diagnostics.len(), 2);
    for (d, (expression, operator, left, right)) in diagnostics.iter().zip([
        ("3 + true", "+", "number", "boolean"),
        ("false / 3", "/", "boolean", "number"),
    ]) {
        assert_eq!(
            d.kind,
            DiagnosticKind::IncompatibleOperands {
                operator: operator.into(),
                left: left.into(),
                right: right.into()
            }
        );
        let at = d.source.as_ref().unwrap();
        assert_eq!(&source[at.start..at.end], expression);
        assert!(d.message.starts_with("Cannot apply"));
    }
}

#[test]
fn request_suggestion_is_help_without_an_authored_edit() {
    let mut engine = Engine::new();
    engine
        .load("spec pricing\ndata quantity: number\nrule total: quantity * 20")
        .unwrap();
    let Err(err) = engine.evaluate("pricing", "2026", "2026", data! {"quanity":3}) else {
        panic!("unknown input")
    };
    let diagnostics = err.diagnostics();
    assert_eq!(diagnostics.len(), 1);
    let d = &diagnostics[0];
    assert_eq!(d.source, None);
    assert!(d.suggestions.is_empty());
    assert_eq!(d.message, "Unknown input path 'quanity'.");
    assert_eq!(d.help.as_deref(), Some("Did you mean `quantity`?"));
    let json = serde_json::to_value(d).unwrap();
    assert_eq!(json["code"], "unknown_input");
    assert_eq!(
        json["details"],
        json!({"path":"quanity","suggestion":"quantity"})
    );
}

#[test]
fn nested_groups_preserve_cycle_sites_and_dependency_help() {
    let mut engine = Engine::new();
    engine
        .load(("pricing.lemma", "spec pricing\nrule total: total + 1"))
        .unwrap();
    let Err(cycle) = engine.plan("pricing") else {
        panic!("expected cycle")
    };
    let mut engine = Engine::new();
    engine
        .load((
            "rates.lemma",
            "spec order\nuses rates\nrule total: rates.fee\nspec rates 2026\ndata fee: 10",
        ))
        .unwrap();
    let Err(gap) = engine.plan("order") else {
        panic!("expected missing version")
    };
    let grouped = Error::Multiple(vec![Error::Multiple(vec![cycle]), gap]);
    let diagnostics = grouped.diagnostics();
    assert_eq!(json!(grouped), json!(diagnostics));
    let [cycle, gap] = diagnostics.as_slice() else {
        panic!("{diagnostics:?}")
    };
    assert_eq!(
        cycle.kind,
        DiagnosticKind::CircularDependency {
            rules: vec!["total".into()],
            data: vec![]
        }
    );
    assert_eq!(cycle.message, "Circular dependency (rules: total)");
    assert_eq!(cycle.source.as_ref().unwrap().file, "pricing.lemma");
    assert_eq!(cycle.related.len(), 1);
    assert_eq!(gap.kind, DiagnosticKind::MissingDependencyVersion);
    assert_eq!(gap.source.as_ref().unwrap().file, "rates.lemma");
    assert!(gap.help.as_ref().unwrap().contains("2026"));
}

#[test]
fn request_details_preserve_the_index_or_missing_row() {
    use lemma_engine::runtime::RequestError;
    let err = Error::Input(RequestError::DuplicateKey(1));
    assert_eq!(
        serde_json::to_value(&err).unwrap(),
        json!([{
            "code":"invalid_request","details":{"request_kind":"duplicate_key","index":1,"path":null},
            "message":"Duplicate input key at index 1.","label":null,"related":[],"source":null,"suggestions":[],"help":null
        }])
    );
    assert_eq!(
        err.diagnostics()[0].kind,
        DiagnosticKind::InvalidRequest {
            request_kind: "duplicate_key",
            index: Some(1),
            path: None
        }
    );
    let err = Error::Input(RequestError::MissingRow("staff.2".into()));
    assert_eq!(
        serde_json::to_value(&err).unwrap()[0]["details"]["path"],
        "staff.2"
    );
    let d = &err.diagnostics()[0];
    assert_eq!(
        d.kind,
        DiagnosticKind::InvalidRequest {
            request_kind: "missing_row",
            index: None,
            path: Some("staff.2".into())
        }
    );
    assert_eq!(
        d.help.as_deref(),
        Some("Supply the list with all of its rows.")
    );
}

#[test]
fn admission_keeps_the_location_of_each_rejection() {
    use lemma_engine::{
        core::plan::reports::{Reason, Rejection, Report, Spot},
        runtime,
    };
    let source = Span {
        file: "payroll.lemma".into(),
        start: 0,
        end: 12,
    };
    let err = Error::Admission(runtime::LoadError::Rejected(vec![runtime::Diagnostic {
        report: Report {
            spot: Spot::Definition(0),
            rejection: Rejection::Scope,
            reason: Reason::DuplicateName,
            secondary: false,
        },
        span: source.clone(),
    }]));
    let diagnostics = err.diagnostics();
    assert_eq!(diagnostics.len(), 1);
    assert_eq!(
        diagnostics[0].kind,
        DiagnosticKind::RejectedProgram { secondary: false }
    );
    assert_eq!(diagnostics[0].source.as_ref(), Some(&source));
}

#[test]
fn property_edit_replaces_one_reference_and_repairs_the_spec() {
    let source =
        "spec pricing\ndata currency: \"€\"\ndata quantity: number\nrule total: quanity * 20";
    let mut engine = Engine::new();
    engine.load(("pricing.lemma", source)).unwrap();
    let err = engine.plan("pricing").err().expect("invalid pricing");
    let diagnostics = err.diagnostics();
    let d = &diagnostics[0];
    assert_eq!(
        d.kind,
        DiagnosticKind::UnknownProperty {
            spec: "pricing".into(),
            property: "quanity".into()
        }
    );
    assert_eq!(d.help.as_deref(), Some("Did you mean `quantity`?"));
    let [edit] = d.suggestions.as_slice() else {
        panic!("{d:?}")
    };
    assert_eq!(Some(&edit.source), d.source.as_ref());
    let range = edit.source.start..edit.source.end;
    assert_eq!(&source[range.clone()], "quanity");
    let mut repaired = source.to_owned();
    repaired.replace_range(range, &edit.replacement);
    let mut engine = Engine::new();
    engine.load(("pricing.lemma", repaired.as_str())).unwrap();
    engine.plan("pricing").unwrap();
}

#[test]
fn ambiguous_names_and_self_references_have_no_suggestion() {
    for source in [
        "spec pricing\ndata cost: number\ndata cast: number\nrule total: cist",
        "spec pricing\nrule total: totl",
    ] {
        let mut engine = Engine::new();
        engine.load(source).unwrap();
        let err = engine.plan("pricing").err().expect("invalid pricing");
        let diagnostics = err.diagnostics();
        let d = &diagnostics[0];
        assert!(
            matches!(d.kind, DiagnosticKind::UnknownProperty { .. }),
            "{d:?}"
        );
        assert_eq!(d.help, None);
        assert!(d.suggestions.is_empty());
    }
}

#[test]
fn data_hint_does_not_replace_a_whole_declaration() {
    let mut engine = Engine::new();
    engine.load("spec pricing\ndata quantity: nubmer").unwrap();
    let err = engine.plan("pricing").err().expect("invalid pricing");
    let diagnostics = err.diagnostics();
    let d = &diagnostics[0];
    assert_eq!(
        d.kind,
        DiagnosticKind::UnknownDataType {
            name: "nubmer".into()
        }
    );
    assert_eq!(d.help.as_deref(), Some("Did you mean `number`?"));
    assert!(d.suggestions.is_empty());
}

#[test]
fn duplicate_property_follows_source_order_across_rules_and_data() {
    let source = "spec pricing\nrule amount: 10\ndata amount: number";
    let mut engine = Engine::new();
    engine.load(("pricing.lemma", source)).unwrap();
    let err = engine.plan("pricing").err().expect("duplicate amount");
    let diagnostics = err.diagnostics();
    let [d] = diagnostics.as_slice() else {
        panic!("{diagnostics:?}")
    };
    assert_eq!(
        d.kind,
        DiagnosticKind::DuplicateProperty {
            spec: "pricing".into(),
            property: "amount".into()
        }
    );
    let duplicate = d.source.as_ref().unwrap();
    assert_eq!(
        &source[duplicate.start..duplicate.end],
        "data amount: number"
    );
    let [first] = d.related.as_slice() else {
        panic!("{d:?}")
    };
    assert_eq!(first.label, "First declaration");
    assert_eq!(
        &source[first.source.start..first.source.end],
        "rule amount: 10"
    );
}
