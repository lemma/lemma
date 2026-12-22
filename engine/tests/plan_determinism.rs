#![cfg(feature = "compiler")]

use lemma_engine::{data, Engine};
const EFFECTIVE: &str = "2026-06-15T12:00:00Z";
const SPEC: &str = r#"
spec determinism_test
uses lemma std

data alpha: number
data bravo: number
data charlie: text
data delta: number
data echo: boolean

rule added: alpha + bravo + delta
rule over: added > 100
rule active: echo AND over
rule label: charlie
"#;

#[test]
fn repeated_load_produces_identical_json_responses() {
    let mut runs = Vec::new();
    for _ in 0..5 {
        let mut engine = Engine::new();
        engine.load(SPEC).unwrap();
        let plan = engine.plan("determinism_test").unwrap();
        let answer = plan
            .evaluate(
                EFFECTIVE,
                EFFECTIVE,
                data! {"alpha":30,"bravo":40,"charlie":"hello","delta":50,"echo":true},
            )
            .unwrap();
        assert_eq!(answer["added"], 120);
        let traces = plan
            .show(EFFECTIVE)
            .unwrap()
            .declaration
            .rules
            .iter()
            .map(|rule| answer[rule.name.as_str()].explain())
            .collect::<Vec<_>>();
        runs.push(serde_json::to_string_pretty(&(&answer, traces)).unwrap());
    }
    for (i, current) in runs.iter().enumerate().skip(1) {
        assert_eq!(&runs[0], current, "run 0 differs from run {i}");
    }
}

#[test]
fn repeated_show_is_identical() {
    let mut runs = Vec::new();
    for _ in 0..5 {
        let mut engine = Engine::new();
        engine.load(SPEC).unwrap();
        let plan = engine.plan("determinism_test").unwrap();
        let show = plan.show(EFFECTIVE).unwrap();
        assert_eq!(&*show.source, SPEC);
        runs.push((
            serde_json::to_string_pretty(show).unwrap(),
            show.declaration.clone(),
            show.repository.clone(),
            show.location.clone(),
        ));
    }
    for (i, current) in runs.iter().enumerate().skip(1) {
        assert_eq!(&runs[0], current, "run 0 differs from run {i}");
    }
}
