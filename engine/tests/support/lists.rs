pub use crate::document::{load_err, load_ok, load_parse_err, load_planning_err, present_paths};
pub use lemma_engine::{Answer, Data, Engine, InputValue, Requirement, Value};

pub fn data<const N: usize>(entries: [(&str, InputValue); N]) -> Data {
    let mut data = Data::new();
    for (name, value) in entries {
        data.insert(name, value);
    }
    data
}

pub fn load_files(files: &[(&str, &str)]) -> Engine {
    let mut engine = Engine::new();
    for file in files {
        engine.load(*file).expect("load");
    }
    engine
}

pub fn evaluate(engine: &Engine, spec: &str, data: Data) -> Answer {
    engine
        .evaluate(spec, "2026-10-05", "2026-10-05", data)
        .expect("evaluate")
}

pub fn evaluate_err(engine: &Engine, spec: &str, data: Data) -> lemma_engine::Error {
    engine
        .evaluate(spec, "2026-10-05", "2026-10-05", data)
        .err()
        .expect("expected input error")
}

/// The request error for evaluation data under a key that a binding fills.
pub fn assert_sealed(error: &lemma_engine::Error, key: &str) {
    use lemma_engine::{runtime::RequestError, Error};
    let sealed = match error {
        Error::UnknownInput {
            path,
            suggestion: None,
        } => path == key,
        Error::Input(RequestError::Intake) => true,
        _ => false,
    };
    assert!(sealed, "expected {key} to be sealed, got {error:?}");
}

pub fn value(answer: &Answer, rule: &str) -> String {
    let outcome = answer
        .get(rule)
        .unwrap_or_else(|| panic!("expected {rule}"));
    outcome
        .format()
        .unwrap_or_else(|| panic!("expected scalar for {rule}, got {outcome:?}"))
        .to_owned()
}

pub fn assert_requirement(answer: &Answer, rule: &str, expected: Requirement) {
    let sources = answer[rule].violations();
    assert_eq!(sources.len(), 1, "{rule}: {sources:?}");
    assert_eq!(sources[0].requirement, expected, "{rule}: {sources:?}");
}

pub fn assert_instance(answer: &Answer, field: &str, spec: &str, instance: &str, expected: &str) {
    let outcome = answer.get(field).unwrap_or_else(|| panic!("{field}"));
    assert_eq!(outcome.format(), Some(expected));
    let root = outcome.explain().root().expect("field origin");
    assert_eq!(root.spec, spec);
    assert_eq!(root.instance(), instance);
}

pub fn load_with_dependency(book: &str, dependency: &str, files: &[(&str, &str)]) -> Engine {
    let mut engine = load_files(files);
    engine
        .load(format!("book {book}\n{dependency}").as_str())
        .unwrap();
    engine
}

pub fn assert_list_type_error(code: &str, expression: &str) {
    let err = crate::document::plan_all(&mut Engine::new(), code).expect_err("list type error");
    let lemma_engine::Error::Admission(lemma_engine::runtime::LoadError::Rejected(reports)) = err
    else {
        panic!("{err}")
    };
    assert_eq!(reports.len(), 1);
    let diagnostic = &reports[0];
    assert!(matches!(
        diagnostic.report.rejection,
        lemma_engine::core::plan::reports::Rejection::Typing
    ));
    assert_eq!(
        &code[diagnostic.span.start..diagnostic.span.end],
        expression
    );
}

pub fn assert_open_rule_row(code: &str, rule: &str, field: &str) {
    let error =
        crate::document::plan_all(&mut Engine::new(), code).expect_err("open constructed row");
    let lemma_engine::Error::Source(issue) = error else {
        panic!("{error}")
    };
    let at = issue.source.unwrap();
    let message = issue.message;
    assert_eq!(message, format!("{rule} row 1 leaves {field} open"));
    let declaration = code.find(&format!("rule {rule}:")).expect("offending rule");
    let next = code[declaration..]
        .find("\nrule ")
        .map_or(code.len(), |offset| declaration + offset);
    assert!(
        declaration <= at.start && at.start < at.end && at.end <= next,
        "{at:?}"
    );
}
