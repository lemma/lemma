//! Production path shared by every fuzz target: format, load, show, source,
//! evaluate with explanations, determinism.

use lemma_cli::{evaluation, openapi};
use lemma_engine::{
    formatting,
    parsing::{source::SourceType, DateTimeValue},
    Engine, SpecName,
};
use serde_json::{json, Value};
use std::str::FromStr;
use std::sync::Arc;

fn fixed_now() -> DateTimeValue {
    DateTimeValue::from_str("2024-06-15T12:00:00Z").expect("BUG: fixed fuzz datetime")
}

fn source_type(label: &str) -> SourceType {
    SourceType::Path(Arc::new(std::path::PathBuf::from(label)))
}

pub fn check_format(label: &str, source: &str) {
    match formatting::format_source(source, source_type(label)) {
        Ok(formatted) => {
            let again = formatting::format_source(&formatted, source_type(label))
                .expect("BUG: canonical Lemma source must format again");
            assert_eq!(again, formatted, "BUG: format_source must be idempotent");
            std::hint::black_box(again);
        }
        Err(error) => {
            std::hint::black_box(error);
        }
    }
}

pub fn exercise_source(label: &str, source: &str) {
    check_format(label, source);
    let mut engine = Engine::new();
    let loaded = engine.load((label, source));
    if let Err(error) = loaded {
        std::hint::black_box(error);
        return;
    }
    exercise_loaded(&engine, &json!({}), None);
}

pub fn exercise_loaded(engine: &Engine, data: &Value, rules: Option<&[String]>) {
    let fixed = fixed_now();
    for spec in engine.specs() {
        let name = spec.declaration.name.as_str();
        let from = spec
            .declaration
            .effective_from()
            .filter(|date| *date != &fixed);
        for at in std::iter::once(&fixed).chain(from) {
            let target = || -> SpecName<'_> {
                match spec.repository.as_deref() {
                    Some(repo) => (repo, name).into(),
                    None => name.into(),
                }
            };
            if let Ok(source) = engine.declaration(target(), at) {
                std::hint::black_box(formatting::format_spec_refs(&[&source.declaration]));
            }
            let Ok(plan) = evaluation::Target::new(engine, target(), &at.to_string()) else {
                continue;
            };
            std::hint::black_box(openapi::show_document(&plan).to_string());
            let evaluate = || {
                evaluation::bind(&plan, data.clone(), &[])
                    .and_then(|input| {
                        evaluation::Evaluation::run(&plan, input, rules.unwrap_or_default())
                    })
                    .map(|answer| {
                        let response = answer.json(evaluation::Explain::Everything);
                        for row in response["results"]
                            .as_object()
                            .expect("BUG: evaluation results")
                            .values()
                        {
                            assert!(row["explanation"].is_object(), "BUG: missing explanation");
                        }
                        (response.to_string(), answer.explanations())
                    })
                    .map_err(|error| error.to_string())
            };
            assert_eq!(
                evaluate(),
                evaluate(),
                "BUG: evaluation must be deterministic"
            );
        }
    }
}
