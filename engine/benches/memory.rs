use stats_alloc::{Region, StatsAlloc, INSTRUMENTED_SYSTEM};
use std::alloc::System;
use std::fmt::Write;

#[global_allocator]
static GLOBAL: &StatsAlloc<System> = &INSTRUMENTED_SYSTEM;

mod common;
pub mod growth;

const EVAL_WARMUP_ITERATIONS: usize = 100;
const EVAL_MEASURED_ITERATIONS: usize = 1_000;
const PLAN_WARMUP_ITERATIONS: usize = 5;
const PLAN_MEASURED_ITERATIONS: usize = 50;

struct IterationStats {
    allocations: usize,
    bytes_allocated: usize,
    reallocations: usize,
}

/// Mean allocation counts of `iteration` over `measured` runs, after `warmup` unmeasured runs.
fn measure(warmup: usize, measured: usize, mut iteration: impl FnMut()) -> IterationStats {
    for _ in 0..warmup {
        iteration();
    }
    let mut totals = IterationStats {
        allocations: 0,
        bytes_allocated: 0,
        reallocations: 0,
    };
    for _ in 0..measured {
        let region = Region::new(GLOBAL);
        iteration();
        let stats = region.change();
        totals.allocations += stats.allocations;
        totals.bytes_allocated += stats.bytes_allocated;
        totals.reallocations += stats.reallocations;
    }
    totals
}

fn push_header(table: &mut String, unit: &str) {
    writeln!(
        table,
        "| Spec | Iterations | Allocations/{unit} | Bytes allocated/{unit} | Reallocations/{unit} |"
    )
    .expect("BUG: writing to String never fails");
    writeln!(
        table,
        "|------|-----------:|-----------------:|---------------------:|-------------------:|"
    )
    .expect("BUG: writing to String never fails");
}

fn push_row(table: &mut String, spec_name: &str, measured: usize, totals: &IterationStats) {
    let n = measured as f64;
    writeln!(
        table,
        "| {} | {} | {:.2} | {:.0} | {:.2} |",
        spec_name,
        measured,
        totals.allocations as f64 / n,
        totals.bytes_allocated as f64 / n,
        totals.reallocations as f64 / n,
    )
    .expect("BUG: writing to String never fails");
}

fn main() -> std::process::ExitCode {
    if std::env::args().nth(1).as_deref() == Some("--growth") {
        return growth::suite(true);
    }
    let fixtures = common::fixtures();

    for (name, explain) in [("eval", false), ("evaluate_explain", true)] {
        let mut table = String::new();
        push_header(&mut table, name);
        for fixture in &fixtures {
            let engine = fixture.plan(false);
            let terminal = fixture.terminal(&engine);
            let totals = measure(EVAL_WARMUP_ITERATIONS, EVAL_MEASURED_ITERATIONS, || {
                let mut answer = fixture.evaluate(&engine, terminal);
                if explain {
                    std::hint::black_box(
                        answer
                            .explain(terminal)
                            .unwrap()
                            .expect("benchmark explanation"),
                    );
                }
            });
            push_row(
                &mut table,
                fixture.spec_name,
                EVAL_MEASURED_ITERATIONS,
                &totals,
            );
        }
        println!("{table}");
    }

    let mut plan_table = String::new();
    push_header(&mut plan_table, "plan");
    for fixture in &fixtures {
        let totals = measure(PLAN_WARMUP_ITERATIONS, PLAN_MEASURED_ITERATIONS, || {
            std::hint::black_box(fixture.plan(false));
        });
        push_row(
            &mut plan_table,
            fixture.spec_name,
            PLAN_MEASURED_ITERATIONS,
            &totals,
        );
    }

    print!("{plan_table}");
    std::process::ExitCode::SUCCESS
}
