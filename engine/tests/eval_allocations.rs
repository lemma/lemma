#![cfg(feature = "compiler")]

//! Count the cost of reading one result from a prepared shipping calculation.
use lemma_engine::{data, Engine, Plan};
use stats_alloc::{Region, StatsAlloc, INSTRUMENTED_SYSTEM};
use std::alloc::System;

#[global_allocator]
static GLOBAL: &StatsAlloc<System> = &INSTRUMENTED_SYSTEM;

const SHIPPING: &str = include_str!("../benches/specs/shipping.lemma");

const SHIPPING_EVAL_ALLOCATIONS: usize = 46;

fn evaluate_once(plan: &Plan) {
    let answer = plan
        .evaluate(data! {"weight":3,"destination":"domestic","is_member":false})
        .unwrap();
    std::hint::black_box(answer["total"].value().expect("shipping total"));
}

#[test]
fn shipping_evaluate_allocation_count() {
    let mut engine = Engine::new();
    engine.load(("shipping.lemma", SHIPPING)).unwrap();
    let plan = engine.plan("bench_shipping", "2026-01-01").unwrap();
    for _ in 0..100 {
        evaluate_once(&plan);
    }

    let mut total = 0usize;
    const N: usize = 200;
    for _ in 0..N {
        let region = Region::new(GLOBAL);
        evaluate_once(&plan);
        total += region.change().allocations;
    }
    let avg = total / N;
    assert_eq!(
        avg, SHIPPING_EVAL_ALLOCATIONS,
        "shipping evaluate allocations changed: got {avg} (total {total} over {N}), \
         expected {SHIPPING_EVAL_ALLOCATIONS}. Update SHIPPING_EVAL_ALLOCATIONS deliberately \
         if the eval allocation shape changed."
    );
}
