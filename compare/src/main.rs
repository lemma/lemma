//! Runs every corpus file through the current engine and the core and compares
//! each rule's outcome. Prints one line per spec and a summary.
//!
//! `cargo run -p lemma-compare` from the repository root. Exits non-zero when a
//! spec disagrees or the core hits a `BUG:` panic.

use std::collections::BTreeSet;
use std::panic::{catch_unwind, AssertUnwindSafe};
use std::path::{Path, PathBuf};
use std::sync::Arc;

use rust_decimal::Decimal;

use lemma_core::elaborate::{elaborate, Elaborated};
use lemma_core::eval::{evaluate as core_evaluate, Rendered, Request, RequestValue};
use lemma_core::limits::ResourceLimits;
use lemma_core::parsing::{parse, source::SourceType as CoreSource};
use lemma_core::rational::{NumericFailure, RationalInteger};
use lemma_core::term::Scale;
use lemma_core::value::{Value, VetoReason};

const CORPUS: [&str; 3] = [
    "core/documentation/examples",
    "core/tests/fixtures",
    "core/benches/specs",
];
const EFFECTIVE: &str = "2025-01-01";

/// A number, compared exactly. The engine reports a `Decimal`, taken exactly as a
/// rational. The core's value is exact; when no `Decimal` holds it (`1/3`, or more
/// places than fit 96 bits), the engine can only report the nearest `Decimal` (an
/// exact half away from zero, as [`RationalInteger::try_to_decimal`] gives it), so
/// that is what it must report. Every other difference, in any place, disagrees.
#[derive(Clone)]
struct Number {
    exact: RationalInteger,
    /// The nearest `Decimal` to `exact`, as a rational: `exact` itself for an engine
    /// value and for a core value that a `Decimal` holds.
    nearest: RationalInteger,
}

impl Number {
    fn core(exact: RationalInteger) -> Result<Self, NumericFailure> {
        let nearest = lemma_core::rational::decimal_to_rational(exact.try_to_decimal()?)
            .expect("BUG: a Decimal is a rational");
        Ok(Self { exact, nearest })
    }

    fn engine(decimal: Decimal) -> Self {
        let exact = lemma_core::rational::decimal_to_rational(decimal)
            .expect("BUG: a Decimal is a rational");
        Self {
            nearest: exact.clone(),
            exact,
        }
    }

    fn held_by_a_decimal(&self) -> bool {
        self.exact == self.nearest
    }
}

impl PartialEq for Number {
    fn eq(&self, other: &Self) -> bool {
        self.exact == other.exact
            || (!self.held_by_a_decimal()
                && other.held_by_a_decimal()
                && self.nearest == other.exact)
            || (!other.held_by_a_decimal()
                && self.held_by_a_decimal()
                && other.nearest == self.exact)
    }
}

impl Eq for Number {}

impl std::fmt::Debug for Number {
    fn fmt(&self, f: &mut std::fmt::Formatter<'_>) -> std::fmt::Result {
        if self.held_by_a_decimal() {
            write!(f, "{}", self.exact)
        } else {
            write!(
                f,
                "{} (exactly {}/{}, nearest Decimal {})",
                self.exact,
                self.exact.numer_to_string(),
                self.exact.denom_to_string(),
                self.nearest
            )
        }
    }
}

/// A rule outcome in a form both engines produce.
#[derive(Debug, Clone, PartialEq, Eq)]
enum Normal {
    Missing(BTreeSet<String>),
    UserVeto(Option<String>),
    ComputationVeto,
    Number(Number),
    Bool(bool),
    Text(String),
    /// A ratio in percent, the unit the engine reports.
    Ratio(Number),
    Measure {
        unit: String,
        magnitude: Number,
    },
    /// An instant, in microseconds since the epoch in UTC; a calendar day at its start.
    Date(i128),
    /// A time of day, in microseconds since midnight UTC.
    Time(i128),
    Range(Box<Normal>, Box<Normal>),
    List(Vec<Normal>),
    /// A row by its path; an appended row (`-> with`) has none.
    Row(Option<String>),
    /// A value this harness does not compare yet, with its kind.
    Uncompared(String),
}

fn decimal(value: &RationalInteger) -> Normal {
    match Number::core(value.clone()) {
        Ok(number) => Normal::Number(number),
        Err(NumericFailure::Overflow) => {
            Normal::Uncompared("a number beyond the decimal range".to_string())
        }
        Err(NumericFailure::OutOfMemory) => {
            Normal::Uncompared("a number too large to convert to a decimal".to_string())
        }
        Err(failure) => panic!("BUG: converting a rational to a Decimal failed with {failure:?}"),
    }
}

fn core_normal(elaborated: &Elaborated, rendered: &Rendered, missing: &BTreeSet<String>) -> Normal {
    match rendered {
        Rendered::Veto(VetoReason::Missing(_)) => Normal::Missing(missing.clone()),
        Rendered::Veto(VetoReason::User(message)) => Normal::UserVeto(message.clone()),
        Rendered::Veto(VetoReason::Computation(_) | VetoReason::InvalidData { .. }) => {
            Normal::ComputationVeto
        }
        Rendered::List(elements) => Normal::List(
            elements
                .iter()
                .map(|element| core_normal(elaborated, element, &BTreeSet::new()))
                .collect(),
        ),
        Rendered::Instance(path) => Normal::Row(if path.rsplit('.').next() == Some("with") {
            None
        } else {
            Some(path.clone())
        }),
        Rendered::Value(value) => core_value(elaborated, value),
    }
}

fn core_value(elaborated: &Elaborated, value: &Value) -> Normal {
    match value {
        Value::Number(value) => decimal(value),
        Value::Bool(value) => Normal::Bool(*value),
        Value::Text(value) => Normal::Text(value.clone()),
        Value::Ratio(value) => match decimal(
            &lemma_core::rational::try_mul(value, &lemma_core::rational::rational_new(100, 1))
                .expect("BUG: a ratio times 100 is a rational"),
        ) {
            Normal::Number(percent) => Normal::Ratio(percent),
            other => other,
        },
        Value::Date(date) => {
            Normal::Date(date.utc_microseconds().expect("BUG: core dates are valid"))
        }
        Value::Time(time) => Normal::Time(time_microseconds(
            time.hour,
            time.minute,
            time.second,
            time.microsecond,
            time.offset_minutes
                .expect("BUG: a core time is placed in a zone"),
        )),
        Value::Range(low, high) => Normal::Range(
            Box::new(core_value(elaborated, low)),
            Box::new(core_value(elaborated, high)),
        ),
        Value::Measure(measure) => {
            let (unit_name, scale) =
                &elaborated.checked.program.families[measure.family.0].units[measure.unit];
            match scale {
                Scale::Literal(scale) => {
                    let magnitude = lemma_core::rational::try_div(&measure.base, scale)
                        .expect("BUG: a literal scale is positive");
                    match decimal(&magnitude) {
                        Normal::Number(magnitude) => Normal::Measure {
                            unit: unit_name.clone(),
                            magnitude,
                        },
                        other => other,
                    }
                }
                // Zero is zero in every unit, whatever its positive scale.
                Scale::Term(_) if measure.base.numer_is_zero() => match decimal(&measure.base) {
                    Normal::Number(magnitude) => Normal::Measure {
                        unit: unit_name.clone(),
                        magnitude,
                    },
                    other => other,
                },
                Scale::Term(_) => {
                    Normal::Uncompared("a measure in a unit with a dynamic scale".to_string())
                }
            }
        }
        other => Normal::Uncompared(format!("{other:?}").chars().take(40).collect()),
    }
}

fn engine_normal(result: &lemma::RuleResult) -> Normal {
    if result.vetoed {
        return match &result.veto_detail {
            Some(lemma::VetoType::MissingData { .. } | lemma::VetoType::MissingRowData { .. }) => {
                Normal::Missing(result.missing_data().iter().cloned().collect())
            }
            Some(lemma::VetoType::UserDefined { message }) => Normal::UserVeto(message.clone()),
            Some(lemma::VetoType::Computation { .. }) => Normal::ComputationVeto,
            None => unreachable!("BUG: a vetoed engine result has a veto detail"),
        };
    }
    let value = result
        .result
        .as_ref()
        .expect("BUG: an engine value has a result");
    engine_value(value, &result.rule_type)
}

fn time_microseconds(
    hour: u32,
    minute: u32,
    second: u32,
    microsecond: u32,
    offset_minutes: i32,
) -> i128 {
    ((i128::from(hour) * 60 + i128::from(minute) - i128::from(offset_minutes)) * 60
        + i128::from(second))
        * 1_000_000
        + i128::from(microsecond)
}

fn engine_date(date: &lemma::__test_support::SemanticDateTime) -> i128 {
    lemma_core::date::Date {
        year: date.year,
        month: date.month,
        day: date.day,
        hour: date.hour,
        minute: date.minute,
        second: date.second,
        microsecond: date.microsecond,
        offset_minutes: Some(
            date.timezone
                .as_ref()
                .map_or(0, |zone| zone.offset_seconds() / 60),
        ),
        granularity: lemma_core::date::Granularity::DateTime,
    }
    .utc_microseconds()
    .expect("BUG: engine dates are valid")
}

fn engine_value(value: &lemma::result_value::RuleResultValue, rule_type: &str) -> Normal {
    if let Some(date) = &value.date {
        return Normal::Date(engine_date(date));
    }
    if let Some(time) = &value.time {
        return Normal::Time(time_microseconds(
            time.hour,
            time.minute,
            time.second,
            time.microsecond,
            time.timezone
                .as_ref()
                .map_or(0, |zone| zone.offset_seconds() / 60),
        ));
    }
    if let Some(range) = &value.range {
        return Normal::Range(
            Box::new(engine_value(&range.from, rule_type)),
            Box::new(engine_value(&range.to, rule_type)),
        );
    }
    if let Some(list) = &value.list {
        return Normal::List(
            list.iter()
                .map(|element| engine_value(element, rule_type))
                .collect(),
        );
    }
    if let Some(row) = &value.row {
        return Normal::Row(row.instance.clone());
    }
    // An instance, a list row or a `uses` instance, by its path.
    if let Some(spec) = &value.spec {
        return Normal::Row(Some(spec.instance.clone()).filter(|path| !path.is_empty()));
    }
    if let Some(number) = value.number {
        return Normal::Number(Number::engine(number));
    }
    if let Some(boolean) = value.boolean {
        return Normal::Bool(boolean);
    }
    if let Some(text) = &value.text {
        return Normal::Text(text.clone());
    }
    if let Some(ratio) = &value.ratio {
        if let Some(percent) = ratio.get("percent") {
            return Normal::Ratio(Number::engine(*percent));
        }
    }
    if let Some(calendar) = &value.calendar {
        return Normal::Measure {
            unit: calendar.unit.clone(),
            magnitude: Number::engine(calendar.value),
        };
    }
    if let Some(measure) = &value.measure {
        // The unit a result is written in is in `unit`, else the last word of `result`.
        let unit = value
            .unit
            .clone()
            .or_else(|| {
                value
                    .result
                    .as_deref()
                    .and_then(|text| text.rsplit(' ').next())
                    .filter(|unit| measure.contains_key(*unit))
                    .map(str::to_string)
            })
            .or_else(|| {
                (measure.len() == 1)
                    .then(|| measure.keys().next().cloned())
                    .flatten()
            });
        if let Some(unit) = unit {
            if let Some(magnitude) = measure.get(&unit) {
                return Normal::Measure {
                    unit,
                    magnitude: Number::engine(*magnitude),
                };
            }
        }
    }
    Normal::Uncompared(
        format!("{rule_type}: {value:?}")
            .chars()
            .take(160)
            .collect(),
    )
}

/// A value for every open root parameter the harness can generate, from its type
/// and its refinements: the minimum or the first option where there is one.
fn generated_data(
    elaborated: &Elaborated,
    root: lemma_core::term::DefId,
) -> (
    std::collections::BTreeMap<String, RequestValue>,
    lemma::IndexMap<String, lemma::EvaluateDataValue>,
) {
    use lemma_core::term::{Literal, Predicate, Term, Type};
    let program = &elaborated.checked.program;
    let mut core = std::collections::BTreeMap::new();
    let mut engine = lemma::IndexMap::new();
    for param in &program.def(root).params {
        let literal = |term| match program.term(term) {
            Term::Literal(literal) => Some(literal.clone()),
            _ => None,
        };
        let option = param
            .predicates
            .iter()
            .find_map(|predicate| match predicate {
                Predicate::Options(options) => options.first().and_then(|option| literal(*option)),
                _ => None,
            });
        let minimum = param
            .predicates
            .iter()
            .find_map(|predicate| match predicate {
                Predicate::Minimum(bound) => literal(*bound),
                _ => None,
            });
        let decimal_text = |value: &RationalInteger| value.to_string();
        let (core_value, engine_value) = match (&param.ty, option.or(minimum)) {
            (Type::Number, Some(Literal::Number(value))) => (
                RequestValue::Value(Value::Number(value.clone())),
                lemma::EvaluateDataValue::Literal(decimal_text(&value)),
            ),
            (Type::Number, None) => (
                RequestValue::Value(Value::Number(lemma_core::rational::rational_new(7, 1))),
                lemma::EvaluateDataValue::Literal("7".to_string()),
            ),
            (Type::Text, Some(Literal::Text(text))) => (
                RequestValue::Value(Value::Text(text.clone())),
                lemma::EvaluateDataValue::Literal(text),
            ),
            (Type::Bool, _) => (
                RequestValue::Value(Value::Bool(true)),
                lemma::EvaluateDataValue::Boolean(true),
            ),
            (Type::Date, None) => (
                RequestValue::Value(Value::Date(
                    lemma_core::date::Date::parse("2025-03-01").expect("a fixed date parses"),
                )),
                lemma::EvaluateDataValue::Literal("2025-03-01".to_string()),
            ),
            (Type::Ratio, None) => (
                RequestValue::Value(Value::Ratio(lemma_core::rational::rational_new(1, 10))),
                lemma::EvaluateDataValue::Literal("10%".to_string()),
            ),
            (Type::Measure(family), None) => {
                let (unit, _) = &program.families[family.0].units[0];
                (
                    RequestValue::Measure {
                        magnitude: lemma_core::rational::rational_new(3, 1),
                        unit: 0,
                    },
                    lemma::EvaluateDataValue::Literal(format!("3 {unit}")),
                )
            }
            _ => continue,
        };
        core.insert(param.name.clone(), core_value);
        engine.insert(param.name.clone(), engine_value);
    }
    (core, engine)
}

enum Verdict {
    Agrees(usize),
    Disagrees(Vec<String>),
    Unsupported(String),
    CoreBug(String),
    BothReject,
    OnlyEngineRejects(String),
    OnlyCoreRejects(String),
    EnginePanic(String),
}

fn panic_message(payload: Box<dyn std::any::Any + Send>) -> String {
    payload
        .downcast_ref::<String>()
        .cloned()
        .or_else(|| payload.downcast_ref::<&str>().map(|text| text.to_string()))
        .expect("BUG: panics carry a message")
}

fn lemma_files(root: &Path) -> Vec<PathBuf> {
    let mut files = Vec::new();
    let mut pending = vec![root.to_path_buf()];
    while let Some(dir) = pending.pop() {
        for entry in std::fs::read_dir(&dir).expect("corpus directory is readable") {
            let path = entry.expect("corpus entry is readable").path();
            if path.is_dir() {
                pending.push(path);
            } else if path.extension().is_some_and(|ext| ext == "lemma") {
                files.push(path);
            }
        }
    }
    files.sort();
    files
}

/// Every `lemma` code block of the documentation (not `lemma-skip`).
fn documentation_sources(root: &Path) -> Vec<(String, String)> {
    let mut sources = Vec::new();
    let mut pending = vec![root.join("cli/documentation")];
    let mut files = Vec::new();
    while let Some(dir) = pending.pop() {
        for entry in std::fs::read_dir(&dir).expect("documentation directory is readable") {
            let path = entry.expect("documentation entry is readable").path();
            if path.is_dir() {
                pending.push(path);
            } else if path.extension().is_some_and(|ext| ext == "md") {
                files.push(path);
            }
        }
    }
    files.sort();
    for path in files {
        let text = std::fs::read_to_string(&path).expect("documentation file is readable");
        let label = path
            .strip_prefix(root)
            .unwrap_or(&path)
            .display()
            .to_string();
        let mut block: Option<(usize, Vec<&str>)> = None;
        for (number, line) in text.lines().enumerate() {
            match &mut block {
                None if line.trim_end() == "```lemma" => block = Some((number + 1, Vec::new())),
                Some((start, lines)) if line.trim_end() == "```" => {
                    sources.push((format!("{label}:{start}"), lines.join("\n")));
                    block = None;
                }
                Some((_, lines)) => lines.push(line),
                None => {}
            }
        }
    }
    sources
}

/// Every raw string of the engine's integration tests that holds a spec.
fn engine_test_sources(root: &Path) -> Vec<(String, String)> {
    let mut sources = Vec::new();
    let mut files = lemma_files_with(&root.join("engine/tests"), "rs");
    files.sort();
    for path in files {
        let text = std::fs::read_to_string(&path).expect("test file is readable");
        let label = path
            .strip_prefix(root)
            .unwrap_or(&path)
            .display()
            .to_string();
        let bytes = text.as_bytes();
        let mut index = 0;
        while index + 1 < bytes.len() {
            if bytes[index] == b'r' && (bytes[index + 1] == b'"' || bytes[index + 1] == b'#') {
                let mut hashes = 0;
                let mut cursor = index + 1;
                while cursor < bytes.len() && bytes[cursor] == b'#' {
                    hashes += 1;
                    cursor += 1;
                }
                if cursor < bytes.len() && bytes[cursor] == b'"' {
                    let close = format!("\"{}", "#".repeat(hashes));
                    if let Some(end) = text[cursor + 1..].find(&close) {
                        let body = &text[cursor + 1..cursor + 1 + end];
                        if body
                            .lines()
                            .any(|line| line.trim_start().starts_with("spec "))
                        {
                            let line = text[..index].lines().count();
                            sources.push((format!("{label}:{line}"), body.to_string()));
                        }
                        index = cursor + 1 + end + close.len();
                        continue;
                    }
                }
            }
            index += 1;
        }
    }
    sources
}

fn lemma_files_with(root: &Path, extension: &str) -> Vec<PathBuf> {
    let mut files = Vec::new();
    let mut pending = vec![root.to_path_buf()];
    while let Some(dir) = pending.pop() {
        for entry in std::fs::read_dir(&dir).expect("directory is readable") {
            let path = entry.expect("entry is readable").path();
            if path.is_dir() {
                pending.push(path);
            } else if path.extension().is_some_and(|ext| ext == extension) {
                files.push(path);
            }
        }
    }
    files
}

fn compare_file(path: &Path) -> Vec<(String, Verdict)> {
    let code = std::fs::read_to_string(path).expect("corpus file is readable");
    compare_source(path, code)
}

fn compare_source(path: &Path, code: String) -> Vec<(String, Verdict)> {
    let mut engine = lemma::Engine::new();
    let engine_load = match catch_unwind(AssertUnwindSafe(|| {
        engine.load([(
            lemma::SourceType::Path(Arc::new(path.to_path_buf())),
            code.clone(),
        )])
    })) {
        Ok(result) => result,
        Err(payload) => {
            return vec![(
                "(file)".to_string(),
                Verdict::EnginePanic(panic_message(payload)),
            )];
        }
    };
    let core = catch_unwind(AssertUnwindSafe(|| {
        let parsed = parse(&code, CoreSource::Volatile, &ResourceLimits::default())
            .map_err(|error| vec![error])?;
        elaborate(&parsed)
    }));
    let elaborated = match (engine_load, core) {
        (_, Err(payload)) => {
            let message = panic_message(payload);
            let verdict = if message.contains("BUG:") {
                Verdict::CoreBug(message)
            } else {
                Verdict::Unsupported(message)
            };
            return vec![("(file)".to_string(), verdict)];
        }
        (Err(_), Ok(Err(_))) => return vec![("(file)".to_string(), Verdict::BothReject)],
        (Err(errors), Ok(Ok(_))) => {
            return vec![(
                "(file)".to_string(),
                Verdict::OnlyEngineRejects(
                    errors
                        .errors
                        .iter()
                        .map(ToString::to_string)
                        .collect::<Vec<_>>()
                        .join("; "),
                ),
            )]
        }
        (Ok(()), Ok(Err(errors))) => {
            return vec![(
                "(file)".to_string(),
                Verdict::OnlyCoreRejects(
                    errors
                        .iter()
                        .map(ToString::to_string)
                        .collect::<Vec<_>>()
                        .join("; "),
                ),
            )]
        }
        (Ok(()), Ok(Ok(elaborated))) => elaborated,
    };
    let mut verdicts = Vec::new();
    // Specs of other repositories, such as the embedded standard library, are not
    // evaluated on their own here.
    for (spec, versions) in elaborated
        .versions
        .iter()
        .filter(|(spec, _)| !spec.contains(' '))
    {
        for ((start, _), generated) in versions
            .iter()
            .flat_map(|version| [(version, false), (version, true)])
        {
            let instant = match start {
                None => EFFECTIVE.to_string(),
                Some(start) if start.granularity == lemma_core::date::Granularity::Date => {
                    format!("{:04}-{:02}-{:02}", start.year, start.month, start.day)
                }
                Some(start) => {
                    let offset = match start.offset_minutes {
                        None => String::new(),
                        Some(0) => "Z".to_string(),
                        Some(minutes) => format!(
                            "{}{:02}:{:02}",
                            if minutes < 0 { '-' } else { '+' },
                            minutes.abs() / 60,
                            minutes.abs() % 60
                        ),
                    };
                    format!(
                        "{:04}-{:02}-{:02}T{:02}:{:02}:{:02}{offset}",
                        start.year, start.month, start.day, start.hour, start.minute, start.second
                    )
                }
            };
            let label = format!(
                "{spec} at {instant} ({})",
                if generated {
                    "generated data"
                } else {
                    "no data"
                }
            );
            let effective: lemma::DateTimeValue = instant.parse().expect("a version date parses");
            let now = lemma_core::date::Date::parse(&instant).expect("a version date parses");
            let root = elaborated
                .version_at(spec, &now)
                .expect("BUG: a version is in force at its own start");
            let (core_data, engine_data) = if generated {
                generated_data(&elaborated, root)
            } else {
                Default::default()
            };
            let request = Request {
                now,
                data: core_data,
            };
            let engine_response = match catch_unwind(AssertUnwindSafe(|| {
                engine.evaluate(None, spec, Some(&effective), engine_data, None, false)
            })) {
                Ok(response) => response,
                Err(payload) => {
                    verdicts.push((label, Verdict::EnginePanic(panic_message(payload))));
                    continue;
                }
            };
            let core_run = catch_unwind(AssertUnwindSafe(|| {
                core_evaluate(&elaborated.checked, root, &request)
            }));
            let verdict = match (engine_response, core_run) {
                (_, Err(payload)) => {
                    let message = panic_message(payload);
                    if message.contains("BUG:") {
                        Verdict::CoreBug(message)
                    } else {
                        Verdict::Unsupported(message)
                    }
                }
                (Err(error), Ok(_)) => Verdict::OnlyEngineRejects(error.to_string()),
                (Ok(response), Ok(evaluation)) => {
                    let mut differences = Vec::new();
                    let rules = &elaborated.rules[&root];
                    for result in evaluation
                        .results
                        .iter()
                        .filter(|result| rules.contains(&result.name))
                    {
                        let Some(engine_result) = response.results.get(&result.name) else {
                            differences.push(format!("{}: only in the core", result.name));
                            continue;
                        };
                        let core = core_normal(&elaborated, &result.rendered, &result.missing);
                        let engine = engine_normal(engine_result);
                        if let Normal::Uncompared(kind) = &core {
                            differences
                                .push(format!("{}: core value not compared ({kind})", result.name));
                        } else if core != engine {
                            differences
                                .push(format!("{}: core {core:?}, engine {engine:?}", result.name));
                        }
                    }
                    if differences.is_empty() {
                        Verdict::Agrees(rules.len())
                    } else {
                        Verdict::Disagrees(differences)
                    }
                }
            };
            verdicts.push((label, verdict));
        }
    }
    verdicts
}

fn main() {
    // Panics inside the engines are caught and reported per spec; their default
    // messages would only interleave with the report. LEMMA_COMPARE_PANICS keeps them.
    if std::env::var_os("LEMMA_COMPARE_PANICS").is_none() {
        std::panic::set_hook(Box::new(|_| {}));
    }
    let root = std::env::current_dir().expect("a working directory");
    let mut counts = [0usize; 7];
    let mut failed = false;
    let mut sources: Vec<(String, Option<String>)> = Vec::new();
    for corpus in CORPUS {
        for path in lemma_files(&root.join(corpus)) {
            let display = path
                .strip_prefix(&root)
                .unwrap_or(&path)
                .display()
                .to_string();
            sources.push((display, None));
        }
    }
    sources.extend(
        documentation_sources(&root)
            .into_iter()
            .map(|(label, code)| (label, Some(code))),
    );
    sources.extend(
        engine_test_sources(&root)
            .into_iter()
            .map(|(label, code)| (label, Some(code))),
    );
    {
        for (display, code) in sources {
            let verdicts = match code {
                None => compare_file(&root.join(&display)),
                Some(code) => compare_source(Path::new(&display), code),
            };
            for (spec, verdict) in verdicts {
                let line = match &verdict {
                    Verdict::Agrees(rules) => {
                        counts[0] += 1;
                        format!("agrees      {display} {spec} ({rules} rules)")
                    }
                    Verdict::Disagrees(differences) => {
                        counts[1] += 1;
                        failed = true;
                        format!("DISAGREES   {display} {spec}: {}", differences.join(" | "))
                    }
                    Verdict::Unsupported(message) => {
                        counts[2] += 1;
                        format!("unsupported {display} {spec}: {message}")
                    }
                    Verdict::CoreBug(message) => {
                        counts[3] += 1;
                        failed = true;
                        format!("CORE BUG    {display} {spec}: {message}")
                    }
                    Verdict::BothReject => {
                        counts[4] += 1;
                        format!("both reject {display}")
                    }
                    Verdict::OnlyEngineRejects(message) => {
                        counts[5] += 1;
                        failed = true;
                        format!("ENGINE ONLY REJECTS {display} {spec}: {message}")
                    }
                    Verdict::EnginePanic(message) => {
                        failed = true;
                        format!("ENGINE PANIC {display} {spec}: {message}")
                    }
                    Verdict::OnlyCoreRejects(message) => {
                        counts[6] += 1;
                        failed = true;
                        format!("CORE ONLY REJECTS   {display} {spec}: {message}")
                    }
                };
                println!("{line}");
            }
        }
    }
    println!(
        "\nagrees {}, disagrees {}, unsupported {}, core bugs {}, both reject {}, only the engine rejects {}, only the core rejects {}",
        counts[0], counts[1], counts[2], counts[3], counts[4], counts[5], counts[6]
    );
    if failed {
        std::process::exit(1);
    }
}
