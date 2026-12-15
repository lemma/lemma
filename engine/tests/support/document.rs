use lemma_engine::{Engine, Error, Value};

pub fn plan_all<'a>(
    engine: &mut Engine,
    source: impl Into<lemma_engine::Document<'a>>,
) -> Result<(), Error> {
    engine.load(source)?;
    for spec in engine.specs() {
        let name = spec.declaration.name.as_str();
        let start = spec
            .declaration
            .effective_from
            .as_ref()
            .map(ToString::to_string);
        let date = start.as_deref().unwrap_or("0001-01-01");
        match &spec.repository {
            Some(repo) => engine.plan((repo.as_str(), name), date)?,
            None => engine.plan(name, date)?,
        };
    }
    Ok(())
}

pub fn planning_cycle<'a>(source: impl Into<lemma_engine::Document<'a>>) -> lemma_engine::Cycle {
    let error = plan_all(&mut Engine::new(), source).expect_err("expected a planning cycle");
    let Error::Cycle(cycle) = error else {
        panic!("expected a dependency cycle, got {error}");
    };
    cycle
}

pub fn load_ok(code: impl AsRef<str>) -> Engine {
    let mut engine = Engine::new();
    plan_all(&mut engine, code.as_ref()).expect("expected document to plan");
    engine
}

pub fn load_err(code: impl AsRef<str>) -> String {
    plan_all(&mut Engine::new(), code.as_ref())
        .expect_err("expected load or plan error")
        .to_string()
}

pub fn load_planning_err(code: &str) -> String {
    let error = plan_all(&mut Engine::new(), code).expect_err("expected planning error");
    assert!(
        !matches!(error, Error::Parse(_)),
        "unexpected parse error: {error}"
    );
    error.to_string()
}

pub fn load_parse_err(code: &str) -> String {
    let error = Engine::new().load(code).expect_err("expected parse error");
    assert!(
        matches!(error, Error::Parse(_)),
        "unexpected error: {error}"
    );
    error.to_string()
}

pub fn assert_contains(haystack: &str, needle: &str) {
    assert!(
        haystack.contains(needle),
        "expected {needle:?} in {haystack:?}"
    );
}

pub fn evaluate(code: &str, spec: &str) -> lemma_engine::Answer {
    load_ok(code)
        .evaluate(spec, "2026-03-07T12:00:00Z", lemma_engine::data! {})
        .expect("evaluate")
}

pub fn eval_bool(code: &str, spec: &str, rule: &str) -> bool {
    boolean_at(&load_ok(code), spec, rule, "2026-03-07T12:00:00Z")
}

pub fn expect_plan_error(code: impl AsRef<str>, fragment: &str) {
    assert_contains(&load_err(code), fragment);
}

pub fn expect_plan_error_insensitive(code: impl AsRef<str>, fragment: &str) {
    assert_contains(&load_err(code).to_lowercase(), &fragment.to_lowercase());
}

pub fn instant(y: i32, m: u32, d: u32, h: u32, min: u32, s: u32) -> String {
    format!("{y:04}-{m:02}-{d:02}T{h:02}:{min:02}:{s:02}Z")
}

pub fn boolean_at(engine: &Engine, spec: &str, rule: &str, date: &str) -> bool {
    boolean_with_data(engine, spec, rule, date, lemma_engine::data! {})
}

pub fn boolean_with_clock(engine: &Engine, spec: &str, rule: &str, now: &str) -> bool {
    boolean_with_data(
        engine,
        spec,
        rule,
        "2026-03-07",
        lemma_engine::data! {"std.now":lemma_engine::InputValue::Date(now.into())},
    )
}

pub fn boolean_with_data(
    engine: &Engine,
    spec: &str,
    rule: &str,
    date: &str,
    data: lemma_engine::Data,
) -> bool {
    let answer = engine.evaluate(spec, date, data).expect("evaluate");
    let Some(Value::Boolean(value)) = answer[rule].value() else {
        panic!("expected boolean for {rule}, got {:?}", answer[rule])
    };
    value
}

pub fn plan_file(code: &str, file: &str, message: &str) {
    plan_all(&mut Engine::new(), (file, code)).expect(message);
}

pub fn file_error(code: &str, file: &str) -> String {
    plan_all(&mut Engine::new(), (file, code))
        .expect_err("expected failure")
        .to_string()
}

pub fn file_error_contains(code: &str, file: &str, fragment: &str) {
    assert_contains(&file_error(code, file), fragment)
}

pub fn error_in(engine: &mut Engine, code: &str) -> String {
    plan_all(engine, code)
        .expect_err("expected failure")
        .to_string()
}

pub fn files_planning_error(files: &[(&str, &str)]) -> String {
    let mut engine = Engine::new();
    let (last, rest) = files.split_last().expect("expected source files");
    for file in rest {
        engine.load(*file).expect("parse");
    }
    let error = plan_all(&mut engine, *last).expect_err("expected planning failure");
    assert!(
        !matches!(error, Error::Parse(_)),
        "unexpected parse error: {error}"
    );
    error.to_string()
}

pub fn assert_percent(outcome: &lemma_engine::Outcome, percent: &str) {
    let Some(Value::Ratio(ratio)) = outcome.value() else {
        panic!("expected {percent}%, got {outcome:?}");
    };
    let expected = rust_decimal::Decimal::from_str_exact(percent).expect("decimal percentage");
    let fraction =
        rust_decimal::Decimal::from_i128_with_scale(expected.mantissa(), expected.scale() + 2);
    assert!(
        Value::Number(ratio) == fraction,
        "expected {percent}%, got {outcome:?}"
    );
}

pub fn formatted(code: impl AsRef<str>, spec: &str, rule: &str) -> String {
    formatted_at(code, spec, rule, "2026-03-07T12:00:00Z")
}

pub fn formatted_at(code: impl AsRef<str>, spec: &str, rule: &str, effective: &str) -> String {
    let answer = load_ok(code)
        .evaluate(spec, effective, lemma_engine::data! {})
        .expect("evaluate");
    let result = &answer[rule];
    result
        .format()
        .unwrap_or_else(|| panic!("expected scalar display for {rule}, got {result:?}"))
        .to_owned()
}

pub fn with_clock(code: &str, instant: &str) -> lemma_engine::Answer {
    load_ok(code)
        .evaluate(
            "test",
            instant,
            lemma_engine::data! {"std.now":lemma_engine::InputValue::Date(instant.into())},
        )
        .expect("evaluate with supplied clock")
}

pub fn assert_amount(
    outcome: &lemma_engine::Outcome,
    unit: &str,
    numerator: u32,
    denominator: u32,
) {
    let (name, value) = outcome
        .amount()
        .unwrap_or_else(|| panic!("expected amount, got {outcome:?}"));
    assert_eq!(name, unit);
    assert!(!value.is_negative());
    assert_eq!(value.numerator().limbs, [numerator]);
    assert_eq!(value.denominator().limbs, [denominator]);
}

/// Ordered sources of outcomes blocked solely by missing inputs.
pub fn present_paths(answer: &lemma_engine::Answer, rule: &str) -> Vec<String> {
    let outcome = &answer[rule];
    outcome
        .violations()
        .into_iter()
        .map(|source| {
            assert_eq!(source.requirement, lemma_engine::Requirement::Present);
            assert!(outcome.needed().contains(&source.path), "{}", source.path);
            source.path
        })
        .collect()
}

pub fn assert_uncatchable(code: &str, expression: &str, reported: &str) {
    let err = plan_all(&mut Engine::new(), code).expect_err("a violation cannot be caught");
    let Error::Source { at, message } = err else {
        panic!("{err:?}")
    };
    assert_eq!(
        message,
        "state the condition that prevents the value and guard the read with unless"
    );
    let start = code.find(expression).expect("comparison");
    assert_eq!(at.start, start);
    assert_eq!(&code[at.start..at.end], reported);
}

use rust_decimal::Decimal;
pub fn assert_close_decimal(actual: &lemma_engine::Outcome, expected: Decimal, tolerance: Decimal) {
    use lemma_engine::runtime::math::naturals::{at_most, from_u128, multiply};
    let Some(Value::Number(parts)) = actual.value() else {
        panic!("expected number, got {actual:?}");
    };
    let lower = expected - tolerance;
    let upper = expected + tolerance;
    assert_eq!(lower.is_sign_negative(), upper.is_sign_negative());
    assert_eq!(parts.is_negative(), expected.is_sign_negative());
    let (min, max) = if parts.is_negative() {
        (-upper, -lower)
    } else {
        (lower, upper)
    };
    // Compare the exact fraction with each decimal bound by cross multiplication.
    let scaled = |bound: Decimal| {
        (
            multiply(parts.numerator(), &from_u128(10u128.pow(bound.scale()))),
            multiply(
                parts.denominator(),
                &from_u128(bound.mantissa().unsigned_abs()),
            ),
        )
    };
    let (left, right) = scaled(min);
    assert!(
        at_most(&right, &left),
        "expected {expected} ± {tolerance}, got {actual:?}"
    );
    let (left, right) = scaled(max);
    assert!(
        at_most(&left, &right),
        "expected {expected} ± {tolerance}, got {actual:?}"
    );
}

pub fn tol(decimal_places: u32) -> Decimal {
    Decimal::new(1, decimal_places)
}
