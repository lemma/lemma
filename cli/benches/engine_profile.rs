// Criterion cases synced with xtask/src/benchmarks/cli.rs PROFILE_BENCH_CASES.
use criterion::{criterion_group, criterion_main, Criterion};
use lemma_cli::{
    evaluation::{bind, Evaluation, Explain},
    workspace::compile_workspace,
};
use serde_json::json;
use std::hint::black_box;

fn bench_dutch_salary_profile(c: &mut Criterion) {
    let path = std::path::Path::new(env!("CARGO_MANIFEST_DIR")).join("documentation/mcp/examples");
    let engine = compile_workspace(&path).expect("compile salary specs");
    let target =
        lemma_cli::evaluation::Target::new(&engine, "net_salary", "2026").expect("salary target");
    let data = || {
        bind(&target,json!({"gross_salary":"5000 eur","pay_period":"month","income_source":"employment","pension_contribution":"150 eur","payroll_tax_credit":true,"now":"2026-03-15"}),&[]).expect("salary data")
    };
    let mut group = c.benchmark_group("dutch_salary");
    group.bench_function("engine_evaluate", |b| {
        b.iter(|| {
            let answer = target
                .plan
                .evaluate(target.effective_at, target.effective_at, data().data)
                .expect("evaluate");
            for (_, outcome) in answer.iter() {
                black_box(outcome.value());
            }
        })
    });
    group.bench_function("single_rule", |b| {
        b.iter(|| {
            let answer = target
                .plan
                .evaluate(target.effective_at, target.effective_at, data().data)
                .expect("evaluate");
            black_box(answer["periods_per_year"].value())
        })
    });
    let evaluation = Evaluation::run(&target, data(), &[]).expect("evaluation");
    group.bench_function("json_envelope", |b| {
        b.iter(|| {
            black_box(
                serde_json::to_vec(&evaluation.json(Explain::Nothing)).expect("serialize envelope"),
            )
        })
    });
    let answer = target
        .plan
        .evaluate(target.effective_at, target.effective_at, data().data)
        .expect("evaluate");
    group.bench_function("json_raw_response", |b| {
        b.iter(|| black_box(serde_json::to_vec(&answer).expect("serialize response")))
    });
    group.finish();
}
criterion_group!(benches, bench_dutch_salary_profile);
criterion_main!(benches);
