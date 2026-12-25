#![cfg(feature = "compiler")]

//! Specs planned in one engine give what each gives planned on its own: what planning
//! shares between them changes nothing a plan holds.

use lemma_engine::{data, Engine};
use serde_json::{json, Value};

const EFFECTIVE: &str = "2026-06-01";

fn observed(engine: &Engine, repository: Option<&str>, name: &str) -> Value {
    let plan = match repository {
        Some(repository) => engine.plan((repository, name)),
        None => engine.plan(name),
    }
    .unwrap_or_else(|error| panic!("{name} plans: {error}"));
    let Ok(answer) = plan.evaluate(EFFECTIVE, EFFECTIVE, data! {}) else {
        panic!("{name} evaluates at {EFFECTIVE}")
    };
    let rules: Vec<Value> = answer
        .iter()
        .map(|(rule, outcome)| json!([rule, outcome, outcome.required(), outcome.explain()]))
        .collect();
    json!([
        plan.input_schema(EFFECTIVE).expect("schema"),
        plan.show(EFFECTIVE).expect("show"),
        rules
    ])
}

fn assert_shared_like_separate(file: &str, code: &str) {
    let loaded = || {
        let mut engine = Engine::new();
        engine
            .load((file, code))
            .unwrap_or_else(|error| panic!("{file} loads: {error}"));
        engine
    };
    let shared = loaded();
    let mut names: Vec<(Option<String>, String)> = shared
        .specs()
        .map(|spec| {
            (
                spec.repository.as_ref().map(|name| name.to_string()),
                spec.declaration.name.clone(),
            )
        })
        .collect();
    names.dedup();
    assert!(!names.is_empty(), "{file} declares specs");
    for (repository, name) in &names {
        assert_eq!(
            observed(&shared, repository.as_deref(), name),
            observed(&loaded(), repository.as_deref(), name),
            "{file}: {name} planned differently"
        );
    }
}

#[test]
fn shared_spec_types_plan_like_separate_passes() {
    let root = std::path::Path::new(env!("CARGO_MANIFEST_DIR"));
    for dir in [
        "../cli/tests/integrations/examples",
        "../cli/documentation/mcp/examples",
        "benches/specs",
        "tests/fixtures/explain",
    ] {
        let mut paths: Vec<_> = std::fs::read_dir(root.join(dir))
            .expect("example directory")
            .map(|entry| entry.expect("directory entry").path())
            .filter(|path| {
                path.extension()
                    .is_some_and(|extension| extension == "lemma")
            })
            // Reads `@iso/countries`, a repository installed from a registry.
            .filter(|path| !path.ends_with("12_registry_references.lemma"))
            .collect();
        paths.sort();
        for path in paths {
            let code = std::fs::read_to_string(&path).expect("example source");
            assert_shared_like_separate(&path.display().to_string(), &code);
        }
    }
}

#[test]
fn versions_globals_and_lists_plan_like_separate_passes() {
    assert_shared_like_separate(
        "temporal_globals_lists.lemma",
        r#"
global spec scales
data factor: number

spec rates
data per_unit: number
data money: measure
  -> unit eur: 1
  -> unit usd: per_unit

spec rates 2026-01-01
data per_unit: number
data money: measure
  -> unit eur: 1
  -> unit usd: per_unit

spec component
uses scales
uses r: rates
data price: r.money
rule scaled: price * scales.factor

spec article
uses scales -> with factor: 3
uses c: component -> with scales.factor: scales.factor
uses pinned: component 2025-03-01 -> with scales.factor: scales.factor
data parts: c list
rule total: c.scaled
rule part_count: parts -> count
"#,
    );
}

/// `leaf` is reached along two routes.
#[test]
fn a_diamond_plans_like_separate_passes() {
    assert_shared_like_separate(
        "diamond.lemma",
        r#"
spec leaf
data amount: number

spec left
uses l: leaf

spec right
uses l: leaf

spec whole
uses a: left
uses b: right
"#,
    );
}
