#![cfg(feature = "compiler")]

//! Count the cost of reading one result from a prepared shipping calculation.
use lemma_engine::{data, Engine, Plan};
use stats_alloc::{Region, StatsAlloc, INSTRUMENTED_SYSTEM};
use std::alloc::System;

#[global_allocator]
static GLOBAL: &StatsAlloc<System> = &INSTRUMENTED_SYSTEM;

const SHIPPING: &str = include_str!("../benches/specs/shipping.lemma");

const SHIPPING_EVAL_BUDGET: usize = 46;
const SHIPPING_EVAL_ALLOCATIONS: usize = 37;
const _: () = assert!(SHIPPING_EVAL_ALLOCATIONS <= SHIPPING_EVAL_BUDGET);

fn evaluate_once(plan: &Plan, instant: chrono::DateTime<chrono::Utc>) {
    let answer = plan
        .evaluate(
            instant,
            instant,
            data! {"weight":3,"destination":"domestic","is_member":false},
        )
        .unwrap();
    std::hint::black_box(answer["total"].value().expect("shipping total"));
}

#[test]
fn shipping_evaluate_allocation_count() {
    let mut engine = Engine::new();
    engine.load(("shipping.lemma", SHIPPING)).unwrap();
    let plan = engine.plan("bench_shipping").unwrap();
    let instant = chrono::DateTime::try_from(lemma_engine::Effective::Literal("2026")).unwrap();
    for _ in 0..100 {
        evaluate_once(&plan, instant);
    }

    for iteration in 1..=200 {
        let region = Region::new(GLOBAL);
        evaluate_once(&plan, instant);
        assert_eq!(
            region.change().allocations,
            SHIPPING_EVAL_ALLOCATIONS,
            "shipping evaluation {iteration}"
        );
    }
}
