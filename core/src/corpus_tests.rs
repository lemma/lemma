//! Every spec of the core's example corpus elaborates, checks and evaluates, with no
//! data and with generated data, at the start of each of its versions.
//!
//! Evaluation panics with a "BUG: ..." message when a term the checker accepted has no
//! recorded origin, or produces a measure without one (`Evaluator::origin`,
//! `Evaluator::eval`). These tests run those lookups over every measure the corpus has.

use std::collections::BTreeMap;
use std::path::{Path, PathBuf};

use crate::date::Date;
use crate::elaborate::{elaborate, Elaborated};
use crate::eval::{evaluate, Request, RequestValue};
use crate::limits::ResourceLimits;
use crate::parsing::parse;
use crate::parsing::source::SourceType;
use crate::rational::rational_new;
use crate::term::{DefId, Literal, Predicate, Program, Term, Type};
use crate::value::{Key, Value};

/// The corpus directories of the crate. Every file in them is accepted.
const CORE_CORPUS: [&str; 3] = ["documentation/examples", "tests/fixtures", "benches/specs"];

/// Rows generated for every instance list parameter.
const GENERATED_ROWS: usize = 2;

fn lemma_files(root: &Path) -> Vec<PathBuf> {
    let mut files = Vec::new();
    let mut pending = vec![root.to_path_buf()];
    while let Some(dir) = pending.pop() {
        for entry in std::fs::read_dir(&dir).expect("corpus directory must be readable") {
            let path = entry.expect("corpus entry must be readable").path();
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

fn literal(program: &Program, term: crate::term::TermId) -> Option<Literal> {
    match program.term(term) {
        Term::Literal(literal) => Some(literal.clone()),
        _ => None,
    }
}

/// A value for every parameter of `def` under `prefix` that has a generator for its
/// type: its first option or its minimum where it has one, else a fixed value. An
/// instance list gets [`GENERATED_ROWS`] rows, each with generated values.
fn generate(
    program: &Program,
    def: DefId,
    prefix: &str,
    stack: &mut Vec<DefId>,
    data: &mut BTreeMap<Key, RequestValue>,
) {
    stack.push(def);
    for param in &program.def(def).params {
        let key = if prefix.is_empty() {
            param.name.clone()
        } else {
            format!("{prefix}.{}", param.name)
        };
        let chosen = param
            .predicates
            .iter()
            .find_map(|predicate| match predicate {
                Predicate::Options(options) => {
                    options.first().and_then(|option| literal(program, *option))
                }
                _ => None,
            })
            .or_else(|| {
                param
                    .predicates
                    .iter()
                    .find_map(|predicate| match predicate {
                        Predicate::Minimum(bound) => literal(program, *bound),
                        _ => None,
                    })
            });
        let value = match (&param.ty, chosen) {
            (Type::Number, Some(Literal::Number(value))) => {
                RequestValue::Value(Value::Number(value))
            }
            (Type::Number, _) => RequestValue::Value(Value::Number(rational_new(7, 1))),
            (Type::Ratio, Some(Literal::Ratio(value))) => RequestValue::Value(Value::Ratio(value)),
            (Type::Ratio, _) => RequestValue::Value(Value::Ratio(rational_new(1, 10))),
            (Type::Text, Some(Literal::Text(text))) => RequestValue::Value(Value::Text(text)),
            (Type::Text, _) => RequestValue::Value(Value::Text("standard".to_string())),
            (Type::Bool, _) => RequestValue::Value(Value::Bool(true)),
            (Type::Date, Some(Literal::Date(date))) => RequestValue::Value(Value::Date(date)),
            (Type::Date, _) => RequestValue::Value(Value::Date(
                Date::parse("2025-03-01").expect("a fixed date parses"),
            )),
            (Type::Measure(_), _) => RequestValue::Measure {
                magnitude: rational_new(3, 1),
                unit: 0,
            },
            // Ends in descending order, which reading the request swaps (`CORE.md` 7.2).
            (Type::Range(element), _) => match element.as_ref() {
                Type::Number => RequestValue::Value(Value::Range(
                    Box::new(Value::Number(rational_new(9, 1))),
                    Box::new(Value::Number(rational_new(2, 1))),
                )),
                Type::Ratio => RequestValue::Value(Value::Range(
                    Box::new(Value::Ratio(rational_new(1, 2))),
                    Box::new(Value::Ratio(rational_new(1, 10))),
                )),
                Type::Date => RequestValue::Value(Value::Range(
                    Box::new(Value::Date(
                        Date::parse("2025-09-01").expect("a fixed date parses"),
                    )),
                    Box::new(Value::Date(
                        Date::parse("2025-03-01").expect("a fixed date parses"),
                    )),
                )),
                Type::Measure(family) if !program.families[family.0].units.is_empty() => {
                    RequestValue::MeasureRange {
                        low: (rational_new(9, 1), 0),
                        high: (rational_new(2, 1), 0),
                    }
                }
                _ => continue,
            },
            (Type::List(element), _) => match element.as_ref() {
                Type::Instance(row) if !stack.contains(row) => {
                    for number in 1..=GENERATED_ROWS {
                        generate(program, *row, &format!("{key}.{number}"), stack, data);
                    }
                    RequestValue::Rows(GENERATED_ROWS)
                }
                _ => continue,
            },
            _ => continue,
        };
        data.insert(key, value);
    }
    stack.pop();
}

fn generated_data(elaborated: &Elaborated, root: DefId) -> BTreeMap<Key, RequestValue> {
    let mut data = BTreeMap::new();
    generate(
        &elaborated.checked.program,
        root,
        "",
        &mut Vec::new(),
        &mut data,
    );
    data
}

/// The start of a version as a request date: the corpus's fixed date for the first.
fn version_instant(start: &Option<Date>) -> Date {
    match start {
        None => Date::parse("2025-01-01").expect("a fixed date parses"),
        Some(start) => start.clone(),
    }
}

/// Evaluates every version of every spec of the file, with no data and with generated
/// data. Returns the number of evaluated rules whose result is a measure.
fn evaluate_all(path: &Path, elaborated: &Elaborated) -> usize {
    let program = &elaborated.checked.program;
    let mut measures = 0;
    // Specs of other repositories, such as the embedded standard library, are not
    // evaluated on their own.
    for (spec, versions) in elaborated
        .versions
        .iter()
        .filter(|(spec, _)| !spec.contains(' '))
    {
        for (start, _) in versions {
            let now = version_instant(start);
            let root = elaborated
                .version_at(spec, &now)
                .expect("BUG: a version is in force at its own start");
            for data in [BTreeMap::new(), generated_data(elaborated, root)] {
                let request = Request {
                    now: now.clone(),
                    data,
                };
                let evaluation = evaluate(&elaborated.checked, root, &request);
                assert!(
                    !evaluation.results.is_empty() || elaborated.rules[&root].is_empty(),
                    "{}: {spec} evaluates no rule",
                    path.display()
                );
                let decl = program.def(root);
                measures += decl
                    .results
                    .iter()
                    .enumerate()
                    .filter(|(index, result)| {
                        elaborated.rules[&root].contains(&result.name)
                            && matches!(
                                elaborated.checked.result_types.get(&(root, *index)),
                                Some(Type::Measure(_))
                            )
                    })
                    .count();
            }
        }
    }
    measures
}

fn elaborate_file(path: &Path) -> Result<Elaborated, String> {
    let source = std::fs::read_to_string(path).expect("corpus file must be readable");
    let parsed = parse(&source, SourceType::Volatile, &ResourceLimits::default())
        .map_err(|error| error.to_string())?;
    elaborate(&parsed).map_err(|errors| {
        errors
            .iter()
            .map(ToString::to_string)
            .collect::<Vec<_>>()
            .join("; ")
    })
}

#[test]
fn every_core_corpus_file_elaborates_and_evaluates_with_and_without_data() {
    let manifest = Path::new(env!("CARGO_MANIFEST_DIR"));
    let mut files = 0;
    let mut measures = 0;
    for dir in CORE_CORPUS {
        for path in lemma_files(&manifest.join(dir)) {
            let elaborated = elaborate_file(&path)
                .unwrap_or_else(|errors| panic!("{} must elaborate: {errors}", path.display()));
            measures += evaluate_all(&path, &elaborated);
            files += 1;
        }
    }
    assert!(files >= 25, "corpus too small: {files} files");
    assert!(measures > 0, "the corpus evaluates no measure rule");
}
