//! Compare independent outputs with the same number of dependent outputs.
use criterion::{criterion_group, criterion_main, BenchmarkId, Criterion};
use lemma_engine::runtime::plan::reports::Limits;
use lemma_engine::runtime::{Input, Segment};
use lemma_engine::ResourceLimits;
use lemma_engine::{compile, Selection};
use std::fmt::Write;

fn scaling(c: &mut Criterion) {
    for shape in ["independent", "chain", "diamond"] {
        let mut group = c.benchmark_group(shape);
        for n in [8, 16, 32, 64] {
            let mut source = String::from("spec balances\nrule opening: 100\n");
            let mut base = String::from("opening");
            for i in 1..=n {
                let addend = if shape == "diamond" {
                    base.clone()
                } else {
                    i.to_string()
                };
                writeln!(source, "rule balance_{i}: {base} + {addend}")
                    .expect("BUG: write to string");
                if shape != "independent" {
                    base = format!("balance_{i}");
                }
            }
            let limits = Limits {
                steps: 5000,
                rows: 5,
            };
            let build = || {
                compile(
                    "balances.lemma",
                    &source,
                    Selection {
                        repository: None,
                        name: "balances",
                        instant: 0,
                    },
                    limits,
                    &ResourceLimits::default(),
                )
                .expect("balance program")
                .load(limits)
                .expect("plan")
            };
            let plan = build();
            if shape == "chain" {
                let key = plan
                    .key(&[Segment::Member(base.clone())])
                    .expect("last balance");
                let [lemma_engine::runtime::eval::heap::Seg::Label(last)] = key.as_slice() else {
                    panic!("BUG: balance is a root member");
                };
                let mut answer = plan.evaluate(Input::default()).expect("balances");
                group.bench_function(BenchmarkId::new("trace", n), |b| {
                    b.iter(|| answer.trace(*last).expect("balance trace"))
                });
            }
            group.bench_function(BenchmarkId::new("plan", n), |b| b.iter(build));
            group.bench_function(BenchmarkId::new("evaluate", n), |b| {
                b.iter(|| plan.evaluate(Input::default()).expect("balances"))
            });
        }
        group.finish();
    }
}
fn discounts(source: &str) -> lemma_engine::runtime::ExecutionPlan {
    let limits = Limits {
        steps: 5000,
        rows: 5,
    };
    compile(
        "discounts.lemma",
        source,
        Selection {
            repository: None,
            name: "discounts",
            instant: 0,
        },
        limits,
        &ResourceLimits::default(),
    )
    .expect("discount program")
    .load(limits)
    .expect("plan")
}

fn conditions(c: &mut Criterion) {
    let mut group = c.benchmark_group("conditions");
    for n in [16, 32, 64, 128, 256, 512] {
        let mut source =
            String::from("spec discounts\ndata level: number -> with 0\nrule discount: 0\n");
        for i in 1..=n {
            writeln!(source, "  unless level is {i} then {i}").expect("BUG: write to string");
        }
        let plan = discounts(&source);
        group.bench_function(BenchmarkId::new("evaluate", n), |b| {
            b.iter(|| plan.evaluate(Input::default()).expect("discount"))
        });
    }
    group.finish();
}

fn junction(c: &mut Criterion) {
    let mut group = c.benchmark_group("junction");
    for n in [16, 32, 64, 128, 256, 512] {
        let mut source =
            String::from("spec discounts\ndata level: number -> with 0\nrule eligible: level is 0");
        for i in 1..n {
            write!(source, " and level < {i}").expect("BUG: write to string");
        }
        let plan = discounts(&source);
        let key = plan
            .key(&[Segment::Member("eligible".into())])
            .expect("eligible");
        let [lemma_engine::runtime::eval::heap::Seg::Label(label)] = key.as_slice() else {
            panic!("BUG: eligible is a root member");
        };
        let answer = plan.evaluate(Input::default()).expect("discount");
        assert!(
            matches!(answer.outcome(*label), Some(lemma_engine::runtime::eval::outcome::Outcome::Val(id))
            if matches!(answer.heap().cells[id], lemma_engine::runtime::eval::heap::Cell::Bool(true)))
        );
        group.bench_function(BenchmarkId::new("evaluate", n), |b| {
            b.iter(|| plan.evaluate(Input::default()).expect("discount"))
        });
    }
    group.finish();
}
criterion_group!(group, scaling, conditions, junction);
criterion_main!(group);
