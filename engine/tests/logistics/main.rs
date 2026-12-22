#![cfg(feature = "compiler")]

mod external_catalog;
mod fixture;
mod import_template_arc_sharing;
mod list_load_arc_sharing;
mod load_split;
mod sharing;
mod source_lens;

use fixture::LogisticsFixture;
use lemma_engine::{parsing::DataValue, Data, Engine};
use std::collections::BTreeSet;

fn cheapest(engine: &Engine, data: Data) -> String {
    let answer = engine
        .evaluate(LogisticsFixture::SPEC_NAME, "2026", "2026", data)
        .expect("evaluate rate shop");
    let result = &answer[LogisticsFixture::TERMINAL_RULE];
    assert!(
        matches!(result.value(), Some(lemma_engine::Value::Number(_))),
        "{result:?}"
    );
    result.format().expect("formatted rate").to_owned()
}

fn imports(engine: &Engine, spec: &str) -> BTreeSet<String> {
    let mut paths = vec![spec.to_owned()];
    let mut seen = BTreeSet::new();
    while let Some(current) = paths.pop() {
        let declaration = engine
            .specs()
            .find(|candidate| candidate.declaration.name == current)
            .expect("declared spec");
        for field in &declaration.declaration.data {
            if let DataValue::Import { spec_ref, .. } = &field.value {
                if seen.insert(spec_ref.name.clone()) {
                    paths.push(spec_ref.name.clone());
                }
            }
        }
    }
    seen
}
