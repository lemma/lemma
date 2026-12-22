#[path = "common/inputs.rs"]
mod inputs;

use lemma_engine::{Data, Engine, Value};
use rust_decimal::Decimal;
use serde_json::json;

fn outputs(fixture: &inputs::Fixture) -> serde_json::Value {
    let source = std::fs::read_to_string(
        std::path::Path::new(env!("CARGO_MANIFEST_DIR"))
            .parent()
            .expect("workspace")
            .join(fixture.lemma_path),
    )
    .expect("benchmark source");
    let mut engine = Engine::new();
    engine
        .load((fixture.lemma_path, source.as_str()))
        .expect("load benchmark");
    let plan = engine.plan(fixture.spec_name).expect("plan benchmark");
    let mut data = Data::new();
    for &(key, raw) in fixture.inputs {
        match key {
            "customer_tier" | "payment_method" | "shipping_zone" | "destination"
            | "product_type" => data.insert(key, raw),
            field if field.starts_with("is_") => {
                data.insert(key, raw.parse::<bool>().expect("benchmark boolean"))
            }
            _ => data.insert(key, raw.parse::<Decimal>().expect("benchmark decimal")),
        }
    }
    let answer = plan
        .evaluate("2026", "2026", data)
        .expect("evaluate benchmark");
    let mut outputs = serde_json::Map::new();
    for rule in &plan.show("2026").unwrap().declaration.rules {
        let result = &answer[rule.name.as_str()];
        std::hint::black_box(result.explain());
        let (kind, value) = match result.value().expect("benchmark rule must return a value") {
            Value::Ratio(_) => {
                let percent = result
                    .format()
                    .expect("formatted percentage")
                    .strip_suffix('%')
                    .expect("benchmark ratios use percent");
                (
                    "ratio",
                    (percent.parse::<Decimal>().expect("benchmark percentage")
                        / Decimal::ONE_HUNDRED)
                        .normalize()
                        .to_string(),
                )
            }
            Value::Text(value) => ("text", value),
            Value::Boolean(value) => ("boolean", value.to_string()),
            Value::Number(_) => (
                "number",
                result.format().expect("formatted number").to_owned(),
            ),
            _ => panic!("BUG: unhandled benchmark result for {}", rule.name),
        };
        outputs.insert(rule.name.clone(), json!({"kind":kind,"value":value}));
    }
    json!({"spec_name":fixture.spec_name,"python_module":fixture.python_module,"outputs":outputs})
}

fn main() {
    let fixtures: Vec<_> = inputs::FIXTURES.iter().map(outputs).collect();
    println!("{}", json!({"fixtures":fixtures}));
}
