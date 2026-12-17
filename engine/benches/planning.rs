//! Plan from parsed sources, including Core admission. Workspace validation
//! plans every root independently, as the CLI does before listing specs.
use criterion::{criterion_group, criterion_main, Criterion, SamplingMode};
use lemma_engine::Engine;
use std::time::Duration;

fn planning(c: &mut Criterion) {
    let mut group = c.benchmark_group("planning");
    group
        .sample_size(10)
        .sampling_mode(SamplingMode::Flat)
        .warm_up_time(Duration::from_secs(1))
        .measurement_time(Duration::from_secs(20));
    let mut engine = Engine::new();
    engine
        .load(include_str!("specs/radio_network.lemma"))
        .expect("parse radio network");
    for (name, root) in [
        ("standard_import", "radio"),
        ("keyed_catalog", "catalog"),
        ("nested_imports", "subscription"),
    ] {
        group.bench_function(name, |b| {
            b.iter(|| engine.plan(root, "2026").expect("plan network spec"))
        });
    }
    group.bench_function("workspace", |b| {
        b.iter(|| engine.validate().expect("validate all network specs"))
    });
    group.finish();
}

criterion_group!(group, planning);
criterion_main!(group);
