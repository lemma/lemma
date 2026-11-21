//! Differential test oracle: random core programs, evaluated by the Rust core
//! (`lemma-core`) and by the Lean model (`core/lean`, executable `oracle`), compared
//! result by result: outcome, open keys and asked keys.
//!
//! ```text
//! lemma-oracle --seed <u64> --count <n> --lean <path to the Lean oracle executable>
//! ```
//!
//! Exits non-zero when the two disagree on any result.

mod gen;
mod ir;
mod lean_side;
mod rng;
mod rust_side;

use std::collections::{BTreeMap, BTreeSet};
use std::panic::{catch_unwind, AssertUnwindSafe};
use std::path::PathBuf;
use std::process::ExitCode;

use serde_json::Value as Json;

use crate::ir::{Expr, Program, Ty, INNER};
use crate::rng::Rng;

/// A request value.
#[derive(Debug, Clone, Copy)]
pub enum Datum {
    Num(i64),
    Bool(bool),
}

/// Cases per Lean process.
const BATCH: usize = 250;

/// Disagreements printed in full; the rest are counted per class.
const PRINTED: usize = 25;

struct Args {
    seed: u64,
    count: usize,
    lean: PathBuf,
}

fn args() -> Args {
    let mut seed = None;
    let mut count = None;
    let mut lean = None;
    let mut iter = std::env::args().skip(1);
    while let Some(flag) = iter.next() {
        let value = iter
            .next()
            .unwrap_or_else(|| panic!("{flag} needs a value"));
        match flag.as_str() {
            "--seed" => seed = Some(value.parse().expect("--seed takes a u64")),
            "--count" => count = Some(value.parse().expect("--count takes a count")),
            "--lean" => lean = Some(PathBuf::from(value)),
            other => {
                panic!("unknown argument {other}; usage: --seed <u64> --count <n> --lean <path>")
            }
        }
    }
    Args {
        seed: seed.expect("--seed is required"),
        count: count.expect("--count is required"),
        lean: lean.expect("--lean is required"),
    }
}

fn apply_names(expr: &Expr, names: &mut BTreeSet<String>) {
    match expr {
        Expr::Num(..)
        | Expr::Bool(_)
        | Expr::Veto(_)
        | Expr::Param { .. }
        | Expr::Result { .. }
        | Expr::Bound(_) => {}
        Expr::Op(_, operands) | Expr::And(operands) | Expr::Or(operands) => {
            for operand in operands {
                apply_names(operand, names);
            }
        }
        Expr::List(elements, _) => {
            for element in elements {
                apply_names(element, names);
            }
        }
        Expr::Choose(default, branches) => {
            apply_names(default, names);
            for (condition, body) in branches {
                apply_names(condition, names);
                apply_names(body, names);
            }
        }
        Expr::IsVeto(operand)
        | Expr::Project(operand, _)
        | Expr::First(operand)
        | Expr::Last(operand) => apply_names(operand, names),
        Expr::Apply { name, args, .. } => {
            names.insert(name.clone());
            for (_, arg) in args {
                apply_names(arg, names);
            }
        }
        Expr::Binding { list, body, .. } => {
            apply_names(list, names);
            apply_names(body, names);
        }
    }
}

/// The type of the parameter a key names: its last segment is a parameter name, and
/// parameter names are distinct across the two definitions.
fn key_type(program: &Program, key: &str) -> Ty {
    let name = key.rsplit('.').next().expect("BUG: split yields a segment");
    program
        .defs
        .iter()
        .flat_map(|def| &def.params)
        .find(|param| param.name == name)
        .unwrap_or_else(|| panic!("BUG: key {key} names no parameter"))
        .ty
}

/// A random subset of the keys the program can read: the root's parameters, those
/// of every application at the root, and the open keys of the empty request.
fn request(rng: &mut Rng, program: &Program, open: &BTreeSet<String>) -> Vec<(String, Datum)> {
    let mut keys: BTreeSet<String> = program.defs[gen::ROOT]
        .params
        .iter()
        .map(|param| param.name.clone())
        .collect();
    let mut names = BTreeSet::new();
    for result in &program.defs[gen::ROOT].results {
        apply_names(&result.body, &mut names);
    }
    for name in names {
        for param in &program.defs[INNER].params {
            keys.insert(format!("{name}.{}", param.name));
        }
    }
    keys.extend(open.iter().cloned());
    // The share of keys provided varies per request, from none to all.
    let share = rng.pick(vec![(1, 0), (2, 30), (2, 60), (2, 85), (1, 100)]);
    let mut data = Vec::new();
    for key in keys {
        if !rng.chance(share) {
            continue;
        }
        let datum = match key_type(program, &key) {
            Ty::Num => Datum::Num(rng.range(-3, 6)),
            Ty::Bool => Datum::Bool(rng.flip()),
            Ty::Inner => panic!("BUG: parameters of generated programs are scalars"),
        };
        data.push((key, datum));
    }
    data
}

fn panic_message(payload: &(dyn std::any::Any + Send)) -> String {
    if let Some(message) = payload.downcast_ref::<String>() {
        message.clone()
    } else if let Some(message) = payload.downcast_ref::<&str>() {
        (*message).to_string()
    } else {
        "a panic without a message".to_string()
    }
}

struct Case {
    program: Program,
    data: Vec<(String, Datum)>,
    /// The Rust results, or the message of a panic.
    rust: Result<Vec<Json>, String>,
}

fn generate(rng: &mut Rng) -> Case {
    let program = gen::program(rng);
    let checked = rust_side::build(&program);
    let open: BTreeSet<String> =
        match catch_unwind(AssertUnwindSafe(|| rust_side::evaluate(&checked, &[]))) {
            Ok(results) => results
                .iter()
                .flat_map(|result| {
                    result["open"]
                        .as_array()
                        .expect("BUG: open keys are a list")
                        .iter()
                        .map(|key| key.as_str().expect("BUG: keys are strings").to_string())
                })
                .collect(),
            Err(_) => BTreeSet::new(),
        };
    let data = request(rng, &program, &open);
    let rust = catch_unwind(AssertUnwindSafe(|| rust_side::evaluate(&checked, &data)))
        .map_err(|payload| panic_message(payload.as_ref()));
    Case {
        program,
        data,
        rust,
    }
}

/// The kind of an outcome: a value, an instance, or the kind of a veto.
fn kind(outcome: &Json) -> String {
    if let Some(veto) = outcome.get("veto") {
        format!(
            "veto {}",
            veto.as_str().expect("BUG: veto kinds are strings")
        )
    } else if outcome.get("instance").is_some() {
        "instance".to_string()
    } else {
        "value".to_string()
    }
}

/// What differs between two result reports, as a class label.
fn class(rust: &Json, lean: &Json) -> String {
    let mut parts = Vec::new();
    if rust["name"] != lean["name"] {
        parts.push("name".to_string());
    }
    if rust["outcome"] != lean["outcome"] {
        parts.push(format!(
            "outcome (rust {}, lean {})",
            kind(&rust["outcome"]),
            kind(&lean["outcome"])
        ));
    }
    if rust["open"] != lean["open"] {
        parts.push("open".to_string());
    }
    if rust["ask"] != lean["ask"] {
        parts.push("ask".to_string());
    }
    parts.join(", ")
}

fn main() -> ExitCode {
    let args = args();
    let mut rng = Rng::new(args.seed);
    let cases: Vec<Case> = (0..args.count).map(|_| generate(&mut rng)).collect();
    let mut lean = Vec::with_capacity(cases.len());
    for batch in cases.chunks(BATCH) {
        let inputs = batch
            .iter()
            .map(|case| lean_side::case(&case.program, &case.data))
            .collect();
        lean.extend(lean_side::run(&args.lean, inputs));
    }
    let mut compared = 0usize;
    let mut agreed = 0usize;
    let mut classes: BTreeMap<String, usize> = BTreeMap::new();
    let mut printed = 0usize;
    let mut kinds: BTreeMap<String, usize> = BTreeMap::new();
    let mut with_open = 0usize;
    let mut element_keys = 0usize;
    for (index, (case, lean)) in cases.iter().zip(&lean).enumerate() {
        let differences: Vec<(Json, String)> = match &case.rust {
            Err(message) => vec![(Json::Null, format!("rust panics: {message}"))],
            Ok(rust) => {
                assert_eq!(
                    rust.len(),
                    lean.len(),
                    "BUG: both evaluate every root result"
                );
                compared += rust.len();
                for result in rust {
                    *kinds.entry(kind(&result["outcome"])).or_insert(0) += 1;
                    let open = result["open"]
                        .as_array()
                        .expect("BUG: open keys are a list");
                    if !open.is_empty() {
                        with_open += 1;
                    }
                    // A key below an application inside a list operator: `e3.1.inner.y0`.
                    if open
                        .iter()
                        .any(|key| key.as_str().is_some_and(|key| key.starts_with('e')))
                    {
                        element_keys += 1;
                    }
                }
                rust.iter()
                    .zip(lean)
                    .filter_map(|(r, l)| {
                        if r == l {
                            agreed += 1;
                            None
                        } else {
                            Some((r["name"].clone(), class(r, l)))
                        }
                    })
                    .collect()
            }
        };
        for (_, label) in &differences {
            *classes.entry(label.clone()).or_insert(0) += 1;
        }
        if !differences.is_empty() && printed < PRINTED {
            printed += 1;
            println!("=== disagreement in case {index} (seed {})", args.seed);
            print!("{}", case.program.render());
            println!(
                "request: {}",
                case.data
                    .iter()
                    .map(|(key, datum)| match datum {
                        Datum::Num(n) => format!("{key} = {n}"),
                        Datum::Bool(b) => format!("{key} = {b}"),
                    })
                    .collect::<Vec<_>>()
                    .join(", ")
            );
            for (name, label) in &differences {
                println!("  {name}: {label}");
            }
            match &case.rust {
                Ok(rust) => println!("rust: {}", Json::Array(rust.clone())),
                Err(message) => println!("rust: panic: {message}"),
            }
            println!("lean: {}", Json::Array(lean.clone()));
        }
    }
    println!(
        "seed {}: {} programs, {} results compared, {} agree, {} disagree",
        args.seed,
        cases.len(),
        compared,
        agreed,
        compared - agreed
    );
    println!(
        "Rust outcomes: {}; {with_open} with open keys, {element_keys} of them below list elements",
        kinds
            .iter()
            .map(|(kind, count)| format!("{count} {kind}"))
            .collect::<Vec<_>>()
            .join(", ")
    );
    for (label, count) in &classes {
        println!("  {count:>6}  {label}");
    }
    if classes.is_empty() {
        ExitCode::SUCCESS
    } else {
        ExitCode::FAILURE
    }
}
