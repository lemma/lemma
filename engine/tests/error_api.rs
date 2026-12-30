#![cfg(feature = "compiler")]

//! Structured errors from parsing, selection and validation.
use lemma_engine::{
    data,
    parsing::{parse, source::SourceType},
    Engine, Error, RegistryErrorKind, ResourceLimits, Span,
};
use serde_json::to_value;

#[test]
fn resource_limit_carries_structured_limit_fields() {
    let limits = ResourceLimits {
        max_source_size_bytes: 100,
        ..ResourceLimits::representation()
    };
    let large = "spec test\ndata x: 1\n".repeat(10);
    let Err(error) = parse(&large, SourceType::Volatile, &limits) else {
        panic!("source limit");
    };
    let json = &to_value(Error::Parse(Box::new(error))).unwrap()[0];
    assert_eq!(json["code"], "resource_limit");
    assert_eq!(json["details"]["limit_name"], "max_source_size_bytes");
    assert_eq!(json["details"]["limit_value"], "100 bytes (0 MB)");
    assert_eq!(json["details"]["actual_value"], "200 bytes (0.00 MB)");
}

#[test]
fn request_error_carries_sub_kind() {
    let err = Engine::new()
        .plan("no spec")
        .err()
        .expect("unknown selection");
    assert!(matches!(&err, Error::SpecNotFound { name, book: None } if name=="no spec"));
    let json = &to_value(err).unwrap()[0];
    assert_eq!(json["code"], "unknown_spec");
    assert_eq!(json["details"]["spec"], "no spec");
}

#[test]
fn source_location_uses_document_byte_range() {
    let error = Engine::new()
        .load(("bad.lemma", "this is not lemma"))
        .unwrap_err();
    let json = &to_value(error).unwrap()[0];
    let source = &json["source"];
    assert_eq!(source["file"], "bad.lemma");
    assert_eq!(source["start"], 0);
    assert_eq!(source["end"], 4);
    assert!(json.get("location").is_none());
}

#[test]
fn parse_error_carries_source() {
    let error = Engine::new()
        .load(("parse.lemma", "spec x\ndata :"))
        .unwrap_err();
    let json = &to_value(error).unwrap()[0];
    assert_eq!(json["code"], "parsing");
    assert_eq!(json["source"]["file"], "parse.lemma");
    assert_eq!(json["source"]["start"], 12);
}

#[test]
fn validation_error_carries_attribution_fields_when_applicable() {
    let mut engine = Engine::new();
    let code = r#"
spec s
data x: number
rule r: y
"#;
    engine.load(("val.lemma", code)).unwrap();
    let errors = engine.validate().unwrap_err();
    assert_eq!(errors.len(), 1);
    let json = &to_value(&errors[0]).unwrap()[0];
    assert_eq!(json["code"], "unknown_property");
    assert_eq!(json["source"]["file"], "val.lemma");
    let start = json["source"]["start"].as_u64().unwrap() as usize;
    let end = json["source"]["end"].as_u64().unwrap() as usize;
    assert_eq!(&code[start..end], "y");
}

#[test]
fn evaluate_missing_spec_is_request_error_on_api() {
    let err = Engine::new()
        .evaluate("absent", "2026", "2026", data! {})
        .err()
        .expect("missing spec");
    let json = &to_value(err).unwrap()[0];
    assert_eq!(json["code"], "unknown_spec");
    assert_eq!(json["details"]["spec"], "absent");
}

#[test]
fn registry_error_carries_sub_kind() {
    for (kind, spelling, message) in [
        (RegistryErrorKind::NotFound, "not_found", "not found"),
        (
            RegistryErrorKind::Unauthorized,
            "unauthorized",
            "access denied",
        ),
        (
            RegistryErrorKind::NetworkError,
            "network_error",
            "DNS resolution failed",
        ),
        (
            RegistryErrorKind::ServerError,
            "server_error",
            "registry returned HTTP 500",
        ),
        (RegistryErrorKind::Other, "other", "malformed response body"),
    ] {
        let error = Error::Registry {
            at: Span {
                file: "reg.lemma".into(),
                start: 0,
                end: 4,
            },
            book: "@iso/missing".into(),
            kind,
            message: message.into(),
        };
        assert_eq!(
            to_value(error).unwrap(),
            serde_json::json!([{
                "code":"registry","details":{"registry_kind":spelling,"book":"@iso/missing"},"label":null,"related":[],"help":null,"suggestions":[],
                "message":message,"source":{"file":"reg.lemma","start":0,"end":4}
            }])
        );
    }
}

#[test]
fn all_six_error_kind_snake_case_spellings_appear() {
    let parse_err = Engine::new().load(("p.lemma", "not lemma")).unwrap_err();
    let mut engine = Engine::new();
    engine
        .load(("v.lemma", "spec s\ndata x: number\nrule r: missing\n"))
        .unwrap();
    let mut errors = engine.validate().unwrap_err();
    assert_eq!(errors.len(), 1);
    let validation = errors.pop().unwrap();

    let registry = Error::Registry {
        at: Span {
            file: "r.lemma".into(),
            start: 0,
            end: 4,
        },
        book: "@x/y".into(),
        kind: RegistryErrorKind::NotFound,
        message: "gone".into(),
    };
    let mut consumer = Engine::new();
    consumer
        .load(("m.lemma", "spec sample\nuses @iso/countries country"))
        .unwrap();
    let missing = consumer.plan("sample").err().expect("unloaded dependency");
    let request = Engine::new().plan("bad").err().expect("unknown selection");
    let limits = ResourceLimits {
        max_source_size_bytes: 50,
        ..ResourceLimits::representation()
    };
    let Err(limit) = parse(
        &"spec t\ndata x: 1\n".repeat(20),
        SourceType::Volatile,
        &limits,
    ) else {
        panic!("source limit")
    };
    let actual = [
        parse_err,
        validation,
        registry,
        missing,
        request,
        Error::Parse(Box::new(limit)),
    ]
    .map(|error| {
        to_value(error).unwrap()[0]["code"]
            .as_str()
            .unwrap()
            .to_owned()
    });
    assert_eq!(
        actual,
        [
            "parsing",
            "unknown_property",
            "registry",
            "missing_book",
            "unknown_spec",
            "resource_limit"
        ]
    );
}

#[test]
fn unloaded_book_and_missing_spec_are_distinct() {
    let mut engine = Engine::new();
    let target = ("@iso/countries", "country");
    let missing = engine.plan(target).err().expect("unloaded book");
    assert_eq!(
        to_value(missing).unwrap(),
        serde_json::json!([{
            "code":"missing_book","label":null,"related":[],"help":null,"source":null,"suggestions":[],"message":"Book '@iso/countries' is not loaded. Load it to use spec 'country'.",
            "details":{"book":"@iso/countries","spec":"country"}
        }])
    );
    engine
        .load_in(target.0, ("regions.lemma", "spec region\ndata code: text"))
        .unwrap();
    let unknown = engine.plan(target).err().expect("unknown spec");
    assert!(
        matches!(unknown,Error::SpecNotFound{book:Some(book),name} if book==target.0 && name==target.1)
    );
    engine
        .load(("consumer.lemma", "spec sample\nuses @iso/countries country"))
        .unwrap();
    let unknown = engine.plan("sample").err().expect("unknown import");
    assert!(
        matches!(unknown,Error::Source(issue) if issue.source.as_ref().is_some_and(|at|at.file=="consumer.lemma" && at.start==12 && at.end==39) && issue.message=="Spec 'sample' requires the unknown spec 'country'.")
    );
}

#[test]
fn missing_book_is_reported_at_fixed_and_dynamic_imports() {
    for import in [
        "uses c: @iso/countries country 2025-01-01",
        "uses c: @iso/countries country -> effective chosen",
    ] {
        let code = format!("spec sample\ndata chosen: date\n{import}\nrule name: c.name");
        let mut engine = Engine::new();
        engine.load(("sample.lemma", code.as_str())).unwrap();
        let Err(Error::MissingBook {
            at: Some(at),
            book,
            name,
            message,
        }) = engine.plan("sample")
        else {
            panic!("expected a missing book at {import}")
        };
        assert_eq!(book, "@iso/countries");
        assert_eq!(name, "country");
        assert_eq!(
            message,
            "Book '@iso/countries' is not loaded. Load it to use spec 'country'."
        );
        assert_eq!(at.file, "sample.lemma");
        assert_eq!(&code[at.start..at.end], import);
    }
}
