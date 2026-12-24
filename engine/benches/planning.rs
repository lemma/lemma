//! Plan from parsed sources, including Core admission. Workspace validation
//! plans every root independently, as the CLI does before listing specs.
use criterion::{criterion_group, criterion_main, BatchSize, BenchmarkId, Criterion, SamplingMode};
use lemma_engine::{Data, Engine};
use std::cell::LazyCell;
use std::fmt::Write;
use std::time::Duration;

fn planning_group<'a>(
    c: &'a mut Criterion,
    name: &str,
) -> criterion::BenchmarkGroup<'a, criterion::measurement::WallTime> {
    let mut group = c.benchmark_group(name);
    group
        .sample_size(10)
        .sampling_mode(SamplingMode::Flat)
        .warm_up_time(Duration::from_secs(1))
        .measurement_time(Duration::from_secs(20));
    group
}

fn planning(c: &mut Criterion) {
    let mut group = planning_group(c, "planning");
    let load = || {
        let mut engine = Engine::new();
        engine
            .load(include_str!("specs/radio_network.lemma"))
            .expect("parse radio network");
        engine
    };
    let engine = load();
    engine.validate().expect("prepare all network specs");
    for (name, root) in [
        ("standard_import", "radio"),
        ("keyed_catalog", "catalog"),
        ("nested_imports", "subscription"),
    ] {
        group.bench_function(name, |b| {
            b.iter_batched_ref(
                load,
                |fresh| fresh.plan(root).expect("plan network spec"),
                BatchSize::PerIteration,
            )
        });
        group.bench_function(format!("warm_{name}"), |b| {
            b.iter(|| engine.plan(root).expect("plan network spec"))
        });
    }
    group.bench_function("workspace", |b| {
        b.iter_batched_ref(
            load,
            |fresh| fresh.validate().expect("validate all network specs"),
            BatchSize::PerIteration,
        )
    });
    group.bench_function("warm_workspace", |b| {
        b.iter(|| engine.validate().expect("validate all network specs"))
    });
    group.finish();
}

// Hold the number of keyed rows fixed while more independent roots import
// them. The cold measurement includes admission of every distinct root.
fn catalog(c: &mut Criterion) {
    let mut group = planning_group(c, "planning/catalog");
    for consumers in [1, 10, 40] {
        let mut source = String::from(
            "spec tariff\ndata code: number\ndata cents: number\nspec catalog\nuses tariff\nrule rates: tariff list -> key code\n",
        );
        for code in 1..=2_000 {
            writeln!(source, "  -> with code: {code}, cents: {}", 2 * code).unwrap();
        }
        for i in 1..=consumers {
            writeln!(
                source,
                "spec invoice_{i}\nuses catalog\nrule fee: (catalog.rates -> find {i}).cents"
            )
            .unwrap();
        }
        let load = || {
            let mut engine = Engine::new();
            engine
                .load(("catalog.lemma", source.as_str()))
                .expect("parse catalog");
            engine
                .load(("store.lemma", "spec store\nrule quantity: 3"))
                .expect("parse inventory");
            engine
        };
        // Do not admit a large workspace when a benchmark filter excludes it.
        let prepared = LazyCell::new(|| {
            let engine = load();
            engine.validate().expect("validate catalog consumers");
            for i in [1, consumers] {
                let name = format!("invoice_{i}");
                let invoice = engine
                    .evaluate(name.as_str(), "2026", "2026", Data::new())
                    .expect("invoice");
                assert_eq!(invoice["fee"], i64::from(2 * i));
            }
            engine
        });
        group.bench_function(BenchmarkId::new("cold", consumers), |b| {
            LazyCell::force(&prepared);
            b.iter_batched_ref(
                load,
                |fresh| fresh.validate().expect("validate catalog"),
                BatchSize::PerIteration,
            )
        });
        group.bench_function(BenchmarkId::new("warm", consumers), |b| {
            let engine = LazyCell::force(&prepared);
            b.iter(|| engine.validate().expect("validate catalog"))
        });
        for (case, label, text) in [
            ("unchanged_catalog", "catalog.lemma", source.as_str()),
            (
                "unrelated_edit",
                "store.lemma",
                "spec store\nrule quantity: 4",
            ),
        ] {
            group.bench_function(BenchmarkId::new(case, consumers), |b| {
                let engine = LazyCell::force(&prepared);
                b.iter_batched_ref(
                    || engine.clone(),
                    |edited| edited.replace(label, text).expect("replace document"),
                    BatchSize::PerIteration,
                )
            });
        }
    }
    group.finish();
}

criterion_group!(group, planning, catalog);
criterion_main!(group);
