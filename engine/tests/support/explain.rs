use lemma_engine::{Data, Engine, Outcome};

pub fn evaluate(source: &str, spec: &str, rule: &str, data: Data, effective: &str) -> Outcome {
    let mut engine = Engine::new();
    engine.load(source).expect("load explanation fixture");
    engine
        .evaluate(spec, effective, effective, data)
        .expect("evaluate explanation fixture")[rule]
        .clone()
}
