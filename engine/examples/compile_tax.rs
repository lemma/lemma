//! Compile in CI. The destination file is the only input to run_tax.
use lemma_engine::{compile, data, Engine, Limits, ResourceLimits, Selection};

fn main() {
    let source = "spec tax\ndata income: number\nrule net: income * 0.8";
    let mut engine = Engine::new();
    engine.load(("tax.lemma", source)).unwrap();
    let plan = engine
        .plan("tax", lemma_engine::runtime::date_at(0).unwrap())
        .unwrap();
    for (income, expected) in [(100, 80), (50, 40), (100, 80)] {
        let answer = plan.evaluate(data! { "income": income }).unwrap();
        assert_eq!(answer["net"], expected);
        let Some(lemma_engine::Value::Number(net)) = answer["net"].value() else {
            panic!("expected numeric net income")
        };
        println!("{}", net.numerator().limbs[0]);
    }
    let artifact = compile(
        "tax.lemma",
        source,
        Selection {
            repository: None,
            name: "tax",
            instant: 0,
        },
        Limits {
            steps: 5000,
            rows: 0,
        },
        &ResourceLimits::default(),
    )
    .unwrap();
    std::fs::write(
        std::env::args_os().nth(1).expect("output path"),
        artifact.into_bytes().unwrap(),
    )
    .unwrap();
}
