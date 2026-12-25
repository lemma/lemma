//! How time and memory grow with the size of a request or a spec.
//!
//! Every measurement runs in its own process. The parent stops a process that reaches the
//! time or memory limit, reports that, and leaves out the larger sizes of that phase.
//! Linux only: memory is read from `/proc`.
//!
//! Run on an idle machine, all workloads or the named ones:
//!
//! ```text
//! nix develop -c taskset -c 2 cargo bench -p lemma-engine --bench growth
//! nix develop -c taskset -c 2 cargo bench -p lemma-engine --bench growth -- invoice_total --max-size 1000
//! ```
use lemma_engine::core::{
    eval::{heap::Seg, outcome::Outcome, query::machine::RequiredKeys},
    math::rationals::from_i64,
};
use lemma_engine::runtime::{ExecutionPlan, Input, ReqVal, Segment};
use lemma_engine::{
    compile_plan, data, Answer, Data, Engine, InputValue, Plan, Requirement, ResourceLimits,
    Selection,
};
use std::fs;
use std::hint::black_box;
use std::io::Read;
use std::process::{Command, ExitCode, Stdio};
use std::time::{Duration, Instant};

#[path = "../tests/load_scaling/sources.rs"]
mod sources;

const RUNS: usize = 3;
/// A process that takes longer is measured once: noise is small next to its time.
const REPEAT_BELOW: Duration = Duration::from_secs(10);
const TIME_LIMIT: Duration = Duration::from_secs(60);
const MEMORY_LIMIT_KIB: u64 = 16 * 1024 * 1024;
const POLL: Duration = Duration::from_millis(20);

const ROWS: &[usize] = &[1_000, 4_000, 16_000, 64_000, 256_000, 1_000_000];
const DEPTHS_AND_RULES: &[usize] = &[500, 1_000, 2_500, 5_000, 10_000];

/// The first argument of a process that takes one measurement.
const MEASURE: &str = "--measure-one";

struct Workload {
    name: &'static str,
    sizes: &'static [usize],
    build: fn(usize) -> Fixture,
}

const WORKLOADS: [Workload; 8] = [
    Workload {
        name: "invoice_total",
        sizes: ROWS,
        build: invoice_total,
    },
    Workload {
        name: "rate_lookup",
        sizes: ROWS,
        build: rate_lookup,
    },
    Workload {
        name: "missing_prices",
        sizes: ROWS,
        build: missing_prices,
    },
    Workload {
        name: "missing_rate_key",
        sizes: ROWS,
        build: missing_rate_key,
    },
    Workload {
        name: "component_chain",
        sizes: DEPTHS_AND_RULES,
        build: component_chain,
    },
    Workload {
        name: "wide_rules",
        sizes: DEPTHS_AND_RULES,
        build: wide_rules,
    },
    Workload {
        name: "deep_rules",
        sizes: DEPTHS_AND_RULES,
        build: deep_rules,
    },
    Workload {
        name: "unless_branches",
        sizes: DEPTHS_AND_RULES,
        build: unless_branches,
    },
];

/// What the terminal rule must be before its cost means anything.
enum Expected {
    Value(i64),
    /// This many sources, each about data that was not supplied.
    Missing(usize),
}

struct Fixture {
    source: String,
    spec: &'static str,
    terminal: String,
    data: Data,
    expected: Expected,
    /// A supplied scalar of the root spec.
    scalar: String,
    /// An input path that `needed` must hold exactly when the terminal rule has no value.
    witness: Vec<Segment>,
}

fn count(size: usize) -> i64 {
    i64::try_from(size).expect("BUG: benchmark sizes fit i64")
}

fn member(name: &str) -> Segment {
    Segment::Member(name.to_owned())
}

fn row_field(list: &str, row: usize, field: &str) -> Vec<Segment> {
    vec![member(list), Segment::Position(row), member(field)]
}

const INVOICE: &str = "spec line
data quantity: number
data price: number
rule amount: quantity * price

spec invoice
uses line
data lines: line list
data shipping: number
rule total: (lines -> sum amount) + shipping
";

fn invoice(size: usize, priced: bool) -> Fixture {
    let lines = (1..=count(size))
        .map(|price| {
            if priced {
                data! {"quantity": 2, "price": price}
            } else {
                data! {"quantity": 2}
            }
        })
        .collect();
    Fixture {
        source: INVOICE.to_owned(),
        spec: "invoice",
        terminal: "total".to_owned(),
        data: data! {"lines": InputValue::Rows(lines), "shipping": 5},
        expected: if priced {
            Expected::Value(count(size) * (count(size) + 1) + 5)
        } else {
            Expected::Missing(size)
        },
        scalar: "shipping".to_owned(),
        witness: row_field("lines", size, "price"),
    }
}

fn invoice_total(size: usize) -> Fixture {
    invoice(size, true)
}

fn missing_prices(size: usize) -> Fixture {
    invoice(size, false)
}

const RATED_INVOICE: &str = "spec rate
data code: number
data cents: number

spec line
data item: number
data quantity: number

spec invoice
uses rate
uses line
data rates: rate list
  -> key code
data lines: line list
data shipping: number
rule total: (lines -> sum((rates -> find item).cents * quantity)) + shipping
";

/// As many lines as rates. The lines ask for the rates in an order other than that of the list.
fn rated_invoice(size: usize, last_line_has_item: bool) -> Fixture {
    let n = count(size);
    let rates = (1..=n)
        .map(|code| data! {"code": code, "cents": code})
        .collect();
    let items: Vec<i64> = (1..=n).map(|line| line * 7_919 % n + 1).collect();
    let mut lines: Vec<Data> = items
        .iter()
        .map(|&item| data! {"item": item, "quantity": 2})
        .collect();
    if !last_line_has_item {
        lines.pop();
        lines.push(data! {"quantity": 2});
    }
    Fixture {
        source: RATED_INVOICE.to_owned(),
        spec: "invoice",
        terminal: "total".to_owned(),
        data: data! {
            "rates": InputValue::Rows(rates),
            "lines": InputValue::Rows(lines),
            "shipping": 5
        },
        expected: if last_line_has_item {
            Expected::Value(2 * items.iter().sum::<i64>() + 5)
        } else {
            Expected::Missing(1)
        },
        scalar: "shipping".to_owned(),
        witness: row_field("lines", size, "item"),
    }
}

fn rate_lookup(size: usize) -> Fixture {
    rated_invoice(size, true)
}

fn missing_rate_key(size: usize) -> Fixture {
    rated_invoice(size, false)
}

const PART: &str = "spec part
data components: part list
data quantity: number
data own_cost: number
rule unit_cost: own_cost + (components -> sum(components.quantity * components.unit_cost))
";

/// Each part has one component, `size` levels below the root.
fn component_chain(size: usize) -> Fixture {
    let mut part = data! {"quantity": 1, "own_cost": 1};
    for _ in 0..size {
        part = data! {
            "quantity": 1,
            "own_cost": 1,
            "components": InputValue::Rows(vec![part])
        };
    }
    Fixture {
        source: PART.to_owned(),
        spec: "part",
        terminal: "unit_cost".to_owned(),
        data: part,
        expected: Expected::Value(count(size) + 1),
        scalar: "own_cost".to_owned(),
        witness: vec![member("own_cost")],
    }
}

fn wide_rules(size: usize) -> Fixture {
    let mut data = Data::new();
    for i in 0..size {
        data.insert(format!("d{i}"), count(i));
    }
    Fixture {
        source: sources::wide_source(size),
        spec: "bench_wide",
        terminal: format!("s{}", size - 1),
        data,
        expected: Expected::Value(count(size) * (count(size) - 1)),
        scalar: "d0".to_owned(),
        witness: vec![member("d0")],
    }
}

fn deep_rules(size: usize) -> Fixture {
    Fixture {
        source: sources::deep_source(size),
        spec: "bench_deep",
        terminal: format!("r{size}"),
        data: data! {"x0": 1},
        expected: Expected::Value(count(size) + 1),
        scalar: "x0".to_owned(),
        witness: vec![member("x0")],
    }
}

fn unless_branches(size: usize) -> Fixture {
    Fixture {
        source: sources::unless_source(size),
        spec: "bench_unless",
        terminal: "r".to_owned(),
        data: data! {"x": count(size / 2)},
        expected: Expected::Value(count(size / 2)),
        scalar: "x".to_owned(),
        witness: vec![member("x")],
    }
}

#[derive(Clone, Copy)]
enum Phase {
    /// Parse, check and prepare the spec.
    Plan,
    /// Convert the request data. An answer computes its results when they are read.
    Input,
    /// Read the terminal rule.
    Evaluate,
    /// Explain the terminal rule, already evaluated.
    Explain,
    /// Write every root result as JSON, already evaluated.
    Serialize,
    /// Evaluate the members of every row, which `query` and `required` need first.
    Complete,
    /// Find the needed and the known inputs of the terminal rule, already completed.
    Query,
    /// Find the inputs the terminal rule cannot do without, already completed.
    Required,
}

const PHASES: [(&str, Phase); 8] = [
    ("plan", Phase::Plan),
    ("input", Phase::Input),
    ("evaluate", Phase::Evaluate),
    ("explain", Phase::Explain),
    ("serialize", Phase::Serialize),
    ("complete", Phase::Complete),
    ("query", Phase::Query),
    ("required", Phase::Required),
];

/// A `/proc/<pid>/status` field in KiB. A process that has ended has none.
fn status_kib(pid: &str, field: &str) -> Option<u64> {
    let status = fs::read_to_string(format!("/proc/{pid}/status")).ok()?;
    let line = status.lines().find_map(|line| line.strip_prefix(field))?;
    line.trim_start_matches(':')
        .trim()
        .strip_suffix(" kB")?
        .parse()
        .ok()
}

/// Time `run` and report it to the parent, with the memory of this process before it and at most.
fn measure<T>(run: impl FnOnce() -> T) -> T {
    println!("measuring");
    // Writing 5 sets the recorded peak to the current size.
    fs::write("/proc/self/clear_refs", "5").expect("reset the memory peak");
    let before = status_kib("self", "VmRSS").expect("memory before the measurement");
    let started = Instant::now();
    let result = black_box(run());
    let elapsed = started.elapsed();
    let peak = status_kib("self", "VmHWM").expect("memory peak of the measurement");
    println!("measured {} {before} {peak}", elapsed.as_nanos());
    println!("checking");
    result
}

fn plan(fixture: &Fixture) -> (Engine, Plan) {
    let mut engine = Engine::new();
    engine.load(fixture.source.as_str()).expect("load workload");
    let plan = engine.plan(fixture.spec).expect("plan workload");
    (engine, plan)
}

fn check(fixture: &Fixture, answer: &Answer) {
    let outcome = &answer[fixture.terminal.as_str()];
    match fixture.expected {
        Expected::Value(value) => assert_eq!(*outcome, value),
        Expected::Missing(sources) => {
            assert!(outcome.value().is_none());
            let violations = outcome.violations();
            assert_eq!(violations.len(), sources);
            assert!(violations
                .iter()
                .all(|violation| violation.requirement == Requirement::Present));
        }
    }
}

/// The request as the runtime takes it. `Data` is only accepted by `Plan`, which has no `required`.
fn runtime_input(plan: &ExecutionPlan, data: &Data) -> Input {
    let mut input = Input::default();
    input.paths.push(Vec::new());
    let mut pending = vec![(0, Vec::new(), data)];
    while let Some((path, owner, data)) = pending.pop() {
        for (name, value) in data.iter() {
            // Every list of these workloads is declared by the root spec, and the rows of
            // one list share their labels, so the first row stands for all of them.
            let mut caller = owner.clone();
            caller.push(member(name));
            let key = plan.key(&caller).expect("workload input");
            let label = *key.last().expect("BUG: an input key ends in its label");
            let at = input.extend_path(path, vec![label]);
            match value {
                InputValue::Integer(number) => {
                    input.supply_at(at, ReqVal::Num(from_i64(*number)));
                }
                InputValue::Rows(rows) => {
                    input.supply_at(at, ReqVal::Rows(rows.len()));
                    for (index, row) in rows.iter().enumerate() {
                        let row_path = input.extend_path(at, vec![Seg::Position(index + 1)]);
                        let row_owner = vec![member(name), Segment::Position(1)];
                        pending.push((row_path, row_owner, row));
                    }
                }
                other => panic!("BUG: workloads supply integers and rows, not {other:?}"),
            }
        }
    }
    input
}

/// Take one measurement and end the process, without the time to release its memory.
fn measure_one(fixture: Fixture, phase: Phase) -> ! {
    match phase {
        Phase::Plan | Phase::Input | Phase::Evaluate | Phase::Explain | Phase::Serialize => {
            measure_answer(fixture, phase);
        }
        Phase::Complete | Phase::Query | Phase::Required => measure_dependencies(&fixture, phase),
    }
    println!("checked");
    std::process::exit(0)
}

fn measure_answer(mut fixture: Fixture, phase: Phase) {
    let data = std::mem::take(&mut fixture.data);
    let evaluate = |plan: &Plan, data| {
        plan.evaluate("2026", "2026", data)
            .expect("evaluate workload")
    };
    if matches!(phase, Phase::Plan) {
        let (_, plan) = measure(|| plan(&fixture));
        check(&fixture, &evaluate(&plan, data));
        return;
    }
    let (_, plan) = plan(&fixture);
    if matches!(phase, Phase::Input) {
        let answer = measure(|| evaluate(&plan, data));
        check(&fixture, &answer);
        return;
    }
    let answer = evaluate(&plan, data);
    let terminal = fixture.terminal.as_str();
    match phase {
        Phase::Evaluate => {
            measure(|| &answer[terminal]);
        }
        Phase::Explain => {
            black_box(&answer[terminal]);
            let explanation = measure(|| answer[terminal].explain());
            assert!(!explanation.is_empty());
        }
        Phase::Serialize => {
            for result in answer.iter() {
                black_box(result);
            }
            let json = measure(|| serde_json::to_vec(&answer).expect("serialize workload"));
            assert!(!json.is_empty());
        }
        _ => unreachable!("BUG: phase without a compiler answer"),
    }
    check(&fixture, &answer);
}

fn measure_dependencies(fixture: &Fixture, phase: Phase) {
    let plan = compile_plan(
        "workload.lemma",
        &fixture.source,
        Selection {
            repository: None,
            name: fixture.spec,
            instant: 0,
        },
        &ResourceLimits::representation(),
    )
    .unwrap_or_else(|error| panic!("cannot plan workload: {error}"));
    let label = plan.label(&fixture.terminal).expect("terminal rule");
    let input = runtime_input(&plan, &fixture.data);
    let mut answer = plan.evaluate(input).expect("evaluate workload");
    let has_value = match answer.outcome(label).expect("terminal outcome") {
        Outcome::Val(_) => true,
        Outcome::Violation(_) => false,
    };
    assert_eq!(has_value, matches!(fixture.expected, Expected::Value(_)));

    // The first dependency query completes the answer. One about a supplied scalar adds
    // next to nothing of its own.
    let scalar = [member(&fixture.scalar)];
    let mut complete = || {
        answer
            .query_at(&scalar)
            .expect("complete workload")
            .expect("supplied scalar")
    };
    if matches!(phase, Phase::Complete) {
        measure(complete);
        return;
    }
    complete();
    match phase {
        Phase::Query => {
            let (needed, _) = measure(|| answer.query(label))
                .expect("query workload")
                .expect("terminal rule");
            let witness = plan.key(&fixture.witness).expect("witness input");
            assert_eq!(needed.spells(&witness), !has_value);
        }
        Phase::Required => {
            let keys = measure(|| answer.required(label))
                .expect("required inputs of workload")
                .expect("terminal rule");
            assert!(
                matches!(keys, RequiredKeys::Keys(_)),
                "more data can give every workload a value"
            );
        }
        _ => unreachable!("BUG: phase without a dependency query"),
    }
}

struct Sample {
    time: Duration,
    before_kib: u64,
    peak_kib: u64,
}

enum Run {
    Measured(Sample),
    Stopped(String),
    Failed(String),
}

/// Start one measuring process and stop it at a limit.
fn run(workload: &str, size: usize, phase: &str) -> Run {
    let program = std::env::current_exe().expect("path of this benchmark");
    let mut child = Command::new(program)
        .args([MEASURE, workload, &size.to_string(), phase])
        .stdout(Stdio::piped())
        .spawn()
        .expect("start a measuring process");
    let pid = child.id().to_string();
    let started = Instant::now();
    let mut stopped = None;
    let status = loop {
        if let Some(status) = child.try_wait().expect("state of the measuring process") {
            break status;
        }
        let limit = if started.elapsed() > TIME_LIMIT {
            Some(format!("{} s", TIME_LIMIT.as_secs()))
        } else if status_kib(&pid, "VmRSS").is_some_and(|kib| kib > MEMORY_LIMIT_KIB) {
            Some(format!("{} GiB", MEMORY_LIMIT_KIB / 1024 / 1024))
        } else {
            None
        };
        if limit.is_some() {
            stopped = limit;
            child.kill().expect("stop the measuring process");
            break child.wait().expect("end of the measuring process");
        }
        std::thread::sleep(POLL);
    };
    let mut output = String::new();
    child
        .stdout
        .take()
        .expect("BUG: the output is piped")
        .read_to_string(&mut output)
        .expect("output of the measuring process");
    let stage = match output.lines().last() {
        None => "preparing",
        Some(line) => line,
    };
    if stage == "checked" && status.success() {
        return Run::Measured(sample(&output));
    }
    match stopped {
        Some(limit) => Run::Stopped(format!("stopped at {limit} while {stage}")),
        None => Run::Failed(format!("failed while {stage}, {status}")),
    }
}

fn sample(output: &str) -> Sample {
    let line = output
        .lines()
        .find_map(|line| line.strip_prefix("measured "))
        .expect("BUG: a checked process has measured");
    let numbers: Vec<u64> = line
        .split(' ')
        .map(|number| number.parse().expect("BUG: a measurement is a number"))
        .collect();
    let [nanos, before_kib, peak_kib] = numbers[..] else {
        panic!("BUG: a measurement has three numbers, not {line:?}")
    };
    Sample {
        time: Duration::from_nanos(nanos),
        before_kib,
        peak_kib,
    }
}

/// The median. A run over `REPEAT_BELOW` ends the repeats, so there can be an even number
/// of samples, of which this takes the higher middle one.
fn median<T: Ord + Copy>(samples: &[Sample], of: impl Fn(&Sample) -> T) -> T {
    let mut values: Vec<T> = samples.iter().map(of).collect();
    values.sort();
    values[values.len() / 2]
}

/// Print a row for every size of one phase. Gives whether every process that ended was right.
fn report(workload: &Workload, phase: &str, max_size: usize) -> bool {
    let mut previous: Option<(usize, Duration)> = None;
    let mut stopped = false;
    let mut right = true;
    for &size in workload.sizes.iter().filter(|&&size| size <= max_size) {
        let row = |cells: &str| println!("| {} | {phase} | {size} | {cells} |", workload.name);
        if stopped {
            row("not run | | | | |");
            continue;
        }
        let mut samples = Vec::with_capacity(RUNS);
        let mut problem = None;
        for _ in 0..RUNS {
            let started = Instant::now();
            match run(workload.name, size, phase) {
                Run::Measured(sample) => samples.push(sample),
                Run::Stopped(reason) => {
                    stopped = true;
                    problem = Some(reason);
                }
                Run::Failed(reason) => {
                    right = false;
                    problem = Some(reason);
                }
            }
            if problem.is_some() || started.elapsed() > REPEAT_BELOW {
                break;
            }
        }
        if let Some(reason) = problem {
            row(&format!("{reason} | | | | |"));
            previous = None;
            continue;
        }
        let time = median(&samples, |sample| sample.time);
        let before = median(&samples, |sample| sample.before_kib);
        let peak = median(&samples, |sample| sample.peak_kib);
        let growth = previous.map_or(String::from(" | "), |(old_size, old_time)| {
            format!(
                "{:.2}x | {:.2}x",
                size as f64 / old_size as f64,
                time.as_secs_f64() / old_time.as_secs_f64()
            )
        });
        row(&format!(
            "{time:?} | {growth} | {:.1} | {:.1} | {}",
            before as f64 / 1024.0,
            peak as f64 / 1024.0,
            peak.saturating_sub(before) * 1024 / size as u64
        ));
        previous = Some((size, time));
    }
    right
}

fn output_of(program: &str, args: &[&str]) -> String {
    let output = Command::new(program)
        .args(args)
        .output()
        .unwrap_or_else(|error| panic!("cannot run {program}: {error}"));
    assert!(output.status.success(), "{program} {args:?} failed");
    String::from_utf8(output.stdout)
        .expect("command output is UTF-8")
        .trim()
        .to_owned()
}

fn print_environment() {
    let cpus = fs::read_to_string("/proc/cpuinfo").expect("processor information");
    let cpu = cpus
        .lines()
        .find(|line| line.starts_with("model name"))
        .and_then(|line| line.split_once(": "))
        .expect("processor name")
        .1;
    let load = fs::read_to_string("/proc/loadavg").expect("load average");
    let changed = output_of("git", &["status", "--porcelain"]).lines().count();
    println!("- Commit: {}", output_of("git", &["rev-parse", "HEAD"]));
    println!("- Paths with uncommitted changes: {changed}");
    println!("- Processor: {cpu}");
    println!("- Load average at the start: {}", load.trim());
    println!("- Compiler: {}", output_of("rustc", &["--version"]));
    println!(
        "- Each row: median of {RUNS} processes, or one if it takes over {} s, each stopped at {} s or {} GiB\n",
        REPEAT_BELOW.as_secs(),
        TIME_LIMIT.as_secs(),
        MEMORY_LIMIT_KIB / 1024 / 1024
    );
}

fn workload(name: &str) -> &'static Workload {
    WORKLOADS
        .iter()
        .find(|workload| workload.name == name)
        .unwrap_or_else(|| {
            let known: Vec<_> = WORKLOADS.iter().map(|workload| workload.name).collect();
            panic!("unknown workload {name:?}, expected one of {known:?}")
        })
}

fn main() -> ExitCode {
    let args: Vec<String> = std::env::args()
        .skip(1)
        // Cargo adds this flag to every benchmark.
        .filter(|arg| arg != "--bench")
        .collect();
    if let [first, name, size, phase] = args.as_slice() {
        if first == MEASURE {
            let size = size.parse().expect("BUG: the parent passes a size");
            let (_, phase) = PHASES
                .into_iter()
                .find(|(name, _)| name == phase)
                .expect("BUG: the parent passes a phase");
            measure_one((workload(name).build)(size), phase)
        }
    }

    let mut max_size = usize::MAX;
    let mut selected = Vec::new();
    let mut args = args.iter();
    while let Some(arg) = args.next() {
        if arg == "--max-size" {
            let size = args.next().expect("--max-size takes a number");
            max_size = size.parse().expect("--max-size takes a number");
        } else {
            selected.push(workload(arg));
        }
    }
    if selected.is_empty() {
        selected.extend(&WORKLOADS);
    }

    print_environment();
    println!("| Workload | Phase | Size | Time | Size growth | Time growth | Before (MiB) | Peak (MiB) | Added bytes/item |");
    println!("|----------|-------|-----:|-----:|------------:|------------:|-------------:|-----------:|-----------------:|");
    let mut right = true;
    for workload in selected {
        for (phase, _) in PHASES {
            right &= report(workload, phase, max_size);
        }
    }
    if right {
        ExitCode::SUCCESS
    } else {
        ExitCode::FAILURE
    }
}
