//! Logistics ladder benches: embedded-catalog and external-catalog JSON.
//!
//! Prints two markdown tables (embedded first, then external). xtask parses both
//! from this single bench stdout.

use stats_alloc::{Region, Stats, StatsAlloc, INSTRUMENTED_SYSTEM};
use std::alloc::System;
use std::fmt::Write;
use std::time::{Duration, Instant};

#[global_allocator]
static GLOBAL: &StatsAlloc<System> = &INSTRUMENTED_SYSTEM;

#[path = "../../tests/logistics/fixture.rs"]
mod fixture;

use fixture::LogisticsFixture;
use lemma_engine::{Engine, Plan};
use serde_json::Value;

const WARMUP_ITERATIONS: usize = 1;
const MEASURED_ITERATIONS: usize = 10;

fn live_bytes(stats: &Stats) -> i128 {
    stats.bytes_allocated as i128 - stats.bytes_deallocated as i128
}

fn median_ms(samples: &mut [Duration]) -> f64 {
    samples.sort();
    let middle = samples.len() / 2;
    let median = if samples.len().is_multiple_of(2) {
        (samples[middle - 1] + samples[middle]) / 2
    } else {
        samples[middle]
    };
    median.as_secs_f64() * 1_000.0
}

fn prepare(source: &str) -> Plan {
    let mut engine = Engine::new();
    engine.load(source).expect("logistics fixture must load");
    engine
        .plan(LogisticsFixture::SPEC_NAME)
        .expect("logistics fixture must plan")
}

fn cheapest(plan: &Plan, data: lemma_engine::Data) -> String {
    let response = plan
        .evaluate("2026", "2026", data)
        .expect("logistics must evaluate");
    response[LogisticsFixture::TERMINAL_RULE]
        .format()
        .expect("cheapest shipment must have a value")
        .to_owned()
}

fn embedded_terminal_display(plan: &Plan) -> String {
    cheapest(plan, LogisticsFixture::inputs())
}

fn external_cheapest_display(plan: &Plan, catalog_json: &Value) -> String {
    cheapest(plan, fixture::catalog_inputs(catalog_json))
}

fn embedded_cheapest(rate_cells: usize) -> String {
    let embedded = fixture::logistics(rate_cells);
    let engine = prepare(&embedded.source);
    embedded_terminal_display(&engine)
}

struct LogisticsRow {
    profile: &'static str,
    rate_cells: usize,
    source_bytes: usize,
    load_ms: f64,
    loaded_heap_bytes: i128,
    eval_ms: f64,
}

fn measure_embedded(rate_cells: usize) -> LogisticsRow {
    let embedded = fixture::logistics(rate_cells);
    assert!(
        embedded.catalog_json.is_none(),
        "BUG: embedded logistics must not carry catalog_json"
    );
    let source_bytes = embedded.source.len();

    let load_region = Region::new(GLOBAL);
    let load_started = Instant::now();
    let engine = prepare(&embedded.source);
    let load_ms = load_started.elapsed().as_secs_f64() * 1_000.0;
    let loaded_heap_bytes = live_bytes(&load_region.change());

    let expected_display = embedded_terminal_display(&engine);

    let mut eval_samples = Vec::with_capacity(MEASURED_ITERATIONS);
    for iteration in 0..WARMUP_ITERATIONS + MEASURED_ITERATIONS {
        let started = Instant::now();
        let display = embedded_terminal_display(&engine);
        assert_eq!(display, expected_display);
        let elapsed = started.elapsed();
        if iteration >= WARMUP_ITERATIONS {
            eval_samples.push(elapsed);
        }
    }

    LogisticsRow {
        profile: embedded.profile,
        rate_cells: embedded.rate_cells,
        source_bytes,
        load_ms,
        loaded_heap_bytes,
        eval_ms: median_ms(&mut eval_samples),
    }
}

fn measure_external(rate_cells: usize) -> LogisticsRow {
    let expected_display = embedded_cheapest(rate_cells);
    let skeleton = fixture::logistics_external_catalog(rate_cells);
    let catalog_json = skeleton
        .catalog_json
        .clone()
        .expect("BUG: external fixture must carry catalog_json");
    let source_bytes = skeleton.source.len();

    let load_region = Region::new(GLOBAL);
    let load_started = Instant::now();
    let engine = prepare(&skeleton.source);
    let load_ms = load_started.elapsed().as_secs_f64() * 1_000.0;
    let loaded_heap_bytes = live_bytes(&load_region.change());

    let loaded_display = external_cheapest_display(&engine, &catalog_json);
    assert_eq!(
        loaded_display,
        expected_display,
        "BUG: external catalog evaluates {} differently from embedded",
        LogisticsFixture::TERMINAL_RULE
    );

    let mut eval_samples = Vec::with_capacity(MEASURED_ITERATIONS);
    for iteration in 0..WARMUP_ITERATIONS + MEASURED_ITERATIONS {
        let started = Instant::now();
        let display = external_cheapest_display(&engine, &catalog_json);
        assert_eq!(display, expected_display);
        let elapsed = started.elapsed();
        if iteration >= WARMUP_ITERATIONS {
            eval_samples.push(elapsed);
        }
    }

    LogisticsRow {
        profile: skeleton.profile,
        rate_cells: skeleton.rate_cells,
        source_bytes,
        load_ms,
        loaded_heap_bytes,
        eval_ms: median_ms(&mut eval_samples),
    }
}

fn main() {
    let mut table = String::new();
    writeln!(
        &mut table,
        "| Profile | Rate cells | Source bytes | Load | Loaded heap | Eval median |"
    )
    .expect("BUG: writing to String never fails");
    writeln!(
        &mut table,
        "|---------|-----------:|-------------:|-----:|------------:|------------:|"
    )
    .expect("BUG: writing to String never fails");

    for rung in &fixture::LADDER {
        let row = measure_embedded(rung.rate_cells);
        writeln!(
            &mut table,
            "| logistics_{} | {} | {} | {:.3} ms | {} | {:.3} ms |",
            row.profile,
            row.rate_cells,
            row.source_bytes,
            row.load_ms,
            row.loaded_heap_bytes,
            row.eval_ms,
        )
        .expect("BUG: writing to String never fails");
    }

    writeln!(
        &mut table,
        "| Profile | Rate cells | Source bytes | Load | Loaded heap | Eval median |"
    )
    .expect("BUG: writing to String never fails");
    writeln!(
        &mut table,
        "|---------|-----------:|-------------:|-----:|------------:|------------:|"
    )
    .expect("BUG: writing to String never fails");

    for rung in &fixture::LADDER {
        let row = measure_external(rung.rate_cells);
        writeln!(
            &mut table,
            "| logistics_ext_{} | {} | {} | {:.3} ms | {} | {:.3} ms |",
            row.profile,
            row.rate_cells,
            row.source_bytes,
            row.load_ms,
            row.loaded_heap_bytes,
            row.eval_ms,
        )
        .expect("BUG: writing to String never fails");
    }

    print!("{table}");
}
