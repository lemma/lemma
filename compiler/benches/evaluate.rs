use criterion::{criterion_group, criterion_main, Criterion, Throughput};
mod common;

fn plan_only(fixture: &common::Fixture) {
    std::hint::black_box(fixture.plan(false));
}

fn bench_fixture(criterion: &mut Criterion, fixture: &common::Fixture) {
    let mut group = criterion.benchmark_group(format!("core/{}", fixture.spec_name));
    group.throughput(Throughput::Elements(1));

    group.bench_function("plan", |bencher| {
        bencher.iter(|| plan_only(fixture));
    });

    group.bench_function("direct_plan", |bencher| {
        bencher.iter(|| fixture.plan(true));
    });

    let engine = fixture.plan(false);
    let terminal = fixture.terminal(&engine);

    group.bench_function("evaluate", |bencher| {
        bencher.iter(|| {
            fixture.evaluate(&engine, terminal, false);
        });
    });

    for (name, detailed) in [("evaluate_explain", true), ("evaluate_then_explain", false)] {
        group.bench_function(name, |bencher| {
            bencher.iter(|| {
                let mut answer = fixture.evaluate(&engine, terminal, detailed);
                std::hint::black_box(answer.explain(terminal).expect("benchmark explanation"));
            });
        });
    }

    group.finish();
}

fn benches(criterion: &mut Criterion) {
    for fixture in common::fixtures() {
        bench_fixture(criterion, &fixture);
    }
}

criterion_group!(group, benches);
criterion_main!(group);
