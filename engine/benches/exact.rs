//! Time, allocations and bytes of exact arithmetic, with evaluation,
//! explanation and previews measured separately.
//!
//! Run with `nix develop -c cargo bench -p lemma-engine --bench exact`.
use lemma_engine::{data, Answer, Data, Engine, Plan, Preview, Requirement};
use stats_alloc::{Region, StatsAlloc, INSTRUMENTED_SYSTEM};
use std::alloc::System;
use std::hint::black_box;
use std::time::{Duration, Instant};

#[global_allocator]
static GLOBAL: &StatsAlloc<System> = &INSTRUMENTED_SYSTEM;

const RULES: usize = 64;

/// `r(n) = r(n-1) * 1.04 + 1 / 3`: every result is a fraction.
fn rational_chain() -> String {
    let mut code = String::from("spec workload\ndata amount: number\nrule r000: amount\n");
    for index in 1..=RULES {
        code.push_str(&format!(
            "rule r{index:03}: r{:03} * 1.04 + 1 / 3\n",
            index - 1
        ));
    }
    code
}

/// `r(n) = r(n-1) * sqrt amount + 1`: every result has a rational and a radical part.
fn symbolic_chain() -> String {
    let mut code = String::from(
        "spec workload\ndata amount: number\nrule root: sqrt amount\nrule r000: root\n",
    );
    for index in 1..=RULES {
        code.push_str(&format!("rule r{index:03}: r{:03} * root + 1\n", index - 1));
    }
    code
}

/// `r(n) = r(n-1) + r(n-1)`: every rule reads its symbolic predecessor twice.
fn shared_chain() -> String {
    let mut code = String::from("spec workload\ndata amount: number\nrule r000: sqrt amount\n");
    for index in 1..=RULES {
        let previous = index - 1;
        code.push_str(&format!(
            "rule r{index:03}: r{previous:03} + r{previous:03}\n"
        ));
    }
    code
}

/// A radical whose coefficient is `2 ^ exponent`, and the root of its inverse.
const LIMITS: &str = "spec workload
data exponent: number
data amount: number
rule scale: 2 ^ exponent
rule root: sqrt amount
rule r000: scale * root
rule tiny: sqrt (1 / scale)
";

/// What the terminal rule must be before its cost means anything.
enum Expected {
    Fraction,
    Symbolic(fn(&Preview) -> bool),
    Violation(Requirement),
}

struct Workload {
    name: &'static str,
    source: String,
    terminal: String,
    input: fn() -> Data,
    expected: Expected,
    iterations: usize,
}

fn rounded(preview: &Preview) -> bool {
    matches!(preview, Preview::Rounded(_))
}

fn unavailable(preview: &Preview) -> bool {
    matches!(preview, Preview::Unavailable)
}

fn zero(preview: &Preview) -> bool {
    matches!(preview, Preview::Rounded(decimal) if decimal == "0")
}

fn workloads() -> Vec<Workload> {
    let last = format!("r{RULES:03}");
    let chain = |name, source, expected| Workload {
        name,
        source,
        terminal: last.clone(),
        input: || data! {"amount": 2},
        expected,
        iterations: 200,
    };
    let limit = |name, terminal: &str, input: fn() -> Data, expected| Workload {
        name,
        source: LIMITS.to_owned(),
        terminal: terminal.to_owned(),
        input,
        expected,
        iterations: 10,
    };
    vec![
        chain(
            "rational chain, 64 rules",
            rational_chain(),
            Expected::Fraction,
        ),
        chain(
            "symbolic chain, 64 rules",
            symbolic_chain(),
            Expected::Symbolic(rounded),
        ),
        chain(
            "shared symbolic chain, 64 rules",
            shared_chain(),
            Expected::Symbolic(rounded),
        ),
        limit(
            "coefficient of 16,001 bits, preview certified",
            "r000",
            || data! {"exponent": 16000, "amount": 2},
            Expected::Symbolic(rounded),
        ),
        limit(
            "coefficient of 16,384 bits, preview not certified",
            "r000",
            || data! {"exponent": 16383, "amount": 2},
            Expected::Symbolic(unavailable),
        ),
        limit(
            "coefficient of 32,768 bits, the exact limit",
            "r000",
            || data! {"exponent": 32767, "amount": 2},
            Expected::Symbolic(unavailable),
        ),
        limit(
            "coefficient of 32,769 bits, beyond the exact limit",
            "r000",
            || data! {"exponent": 32768, "amount": 2},
            Expected::Violation(Requirement::WithinExactLimit),
        ),
        limit(
            "root of 1 / 2^32767, preview of zero",
            "tiny",
            || data! {"exponent": 32767, "amount": 2},
            Expected::Symbolic(zero),
        ),
    ]
}

#[derive(Default)]
struct Cost {
    time: Duration,
    allocations: usize,
    bytes: usize,
}

/// Mean cost of `run` alone. `setup` prepares its argument outside the measurement.
fn measure<T>(iterations: usize, setup: impl Fn() -> T, run: impl Fn(&T)) -> Cost {
    for _ in 0..iterations.min(10) {
        run(&setup());
    }
    let mut total = Cost::default();
    for _ in 0..iterations {
        let prepared = setup();
        let region = Region::new(GLOBAL);
        let started = Instant::now();
        run(&prepared);
        total.time += started.elapsed();
        let stats = region.change();
        total.allocations += stats.allocations;
        total.bytes += stats.bytes_allocated;
    }
    Cost {
        time: total.time / iterations as u32,
        allocations: total.allocations / iterations,
        bytes: total.bytes / iterations,
    }
}

fn check(workload: &Workload, answer: &Answer) {
    let outcome = &answer[workload.terminal.as_str()];
    match &workload.expected {
        Expected::Fraction => {
            assert!(outcome.value().is_some(), "{}", workload.name);
            assert_eq!(outcome.preview(), None, "{}", workload.name);
        }
        Expected::Symbolic(status) => {
            assert!(outcome.value().is_some(), "{}", workload.name);
            let preview = outcome
                .preview()
                .expect("a symbolic value has a preview status");
            assert!(status(&preview), "{}: {preview:?}", workload.name);
        }
        Expected::Violation(requirement) => {
            assert!(outcome.value().is_none(), "{}", workload.name);
            let sources = outcome.violations();
            assert_eq!(sources.len(), 1, "{}", workload.name);
            assert_eq!(&sources[0].requirement, requirement, "{}", workload.name);
        }
    }
}

fn plan(source: &str) -> Plan {
    let mut engine = Engine::new();
    engine.load(source).expect("load workload");
    engine.plan("workload", "2026").expect("plan workload")
}

fn main() {
    println!("| Workload | Phase | Iterations | Time/iteration | Allocations/iteration | Bytes allocated/iteration |");
    println!("|----------|-------|-----------:|---------------:|----------------------:|--------------------------:|");
    for workload in workloads() {
        let plan = plan(&workload.source);
        let terminal = workload.terminal.as_str();
        let evaluate = || {
            plan.evaluate((workload.input)())
                .expect("evaluate workload")
        };
        check(&workload, &evaluate());
        let phases: [(&str, Cost); 3] = [
            (
                "evaluation",
                measure(workload.iterations, workload.input, |_| {
                    black_box(evaluate()[terminal].value());
                }),
            ),
            (
                "explanation",
                measure(workload.iterations, evaluate, |answer| {
                    black_box(answer[terminal].explain().len());
                }),
            ),
            (
                "previews",
                measure(workload.iterations, evaluate, |answer| {
                    for (_, outcome) in answer.iter() {
                        black_box(outcome.preview());
                    }
                }),
            ),
        ];
        for (phase, cost) in phases {
            println!(
                "| {} | {phase} | {} | {:?} | {} | {} |",
                workload.name, workload.iterations, cost.time, cost.allocations, cost.bytes
            );
        }
    }
}
