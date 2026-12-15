#![cfg(feature = "compiler")]

//! Linear rule-chain stack safety: tip-only eval and deep load must not abort.
//!
//! Rule references are evaluation boundaries and count as leaves. These tests pin success
//! (correct values / successful load) on small stacks that previously SIGSEGV'd.

#[path = "support/document.rs"]
pub mod document;
use std::fmt::Write;

const ONE_MIB: usize = 1024 * 1024;

fn deep_chain_source(n: usize) -> String {
    assert!(n >= 1, "chain needs at least r1");
    let mut code = String::with_capacity(n * 32);
    write!(code, "spec bench_deep\ndata x0: number\nrule r1: x0 + 1\n").unwrap();
    for i in 2..=n {
        writeln!(code, "rule r{i}: r{} + 1", i - 1).unwrap();
    }
    code
}

fn load_deep(n: usize) -> lemma_engine::Engine {
    document::load_ok(deep_chain_source(n))
}

fn assert_tip(engine: &lemma_engine::Engine, tip: &str, expected: i64) {
    let answer = engine
        .evaluate("bench_deep", "2026", lemma_engine::data! {"x0": 0})
        .expect("evaluate tip");
    assert_eq!(answer[tip], expected);
}

fn assert_tip_on_small_stack(engine: lemma_engine::Engine, tip: &'static str, expected: i64) {
    std::thread::Builder::new()
        .stack_size(ONE_MIB)
        .spawn(move || assert_tip(&engine, tip, expected))
        .expect("spawn with 1 MiB stack")
        .join()
        .expect("evaluate on small stack");
}

#[test]
fn deep_chain_tip_r1_on_1mib_stack_succeeds() {
    assert_tip_on_small_stack(load_deep(200), "r1", 1);
}

#[test]
fn deep_chain_tip_r56_and_r100_on_1mib_stack_succeeds() {
    assert_tip_on_small_stack(load_deep(200), "r56", 56);
    assert_tip_on_small_stack(load_deep(200), "r100", 100);
}

fn assert_explained_tip(engine: &lemma_engine::Engine, tip: &str, expected: i64) {
    let answer = engine
        .evaluate("bench_deep", "2026", lemma_engine::data! {"x0": 0})
        .expect("evaluate tip");
    assert_eq!(answer[tip], expected);
    let explanation = answer[tip].explain();
    let root = explanation.root().expect("tip");
    assert_eq!(root.member.as_deref(), Some(tip));
    assert!(root.value().expect("number") == rust_decimal::Decimal::from(expected));
}

#[test]
fn deep_chain_tip_r56_explain_on_1mib_stack_succeeds() {
    let engine = load_deep(200);
    std::thread::Builder::new()
        .stack_size(ONE_MIB)
        .spawn(move || assert_explained_tip(&engine, "r56", 56))
        .expect("spawn with 1 MiB stack")
        .join()
        .expect("explain r56");
}

// Tip-only eval of r1000 on the default test stack.
#[test]
fn deep_chain_tip_r1000_on_default_stack_succeeds() {
    assert_tip(&load_deep(1000), "r1000", 1000);
}

// Tip-only explain of r100 on the default test stack.
#[test]
fn deep_chain_tip_r100_explain_on_default_stack_succeeds() {
    assert_explained_tip(&load_deep(200), "r100", 100);
}

// Load of a 1600-rule linear chain must not abort during planning.
#[test]
fn load_linear_chain_1600_succeeds() {
    load_deep(1600);
}

// Load of a 5000-rule linear chain must not abort during planning.
#[test]
fn load_linear_chain_5000_succeeds() {
    load_deep(5000);
}

// Load of N=5000 on a 1 MiB stack (planning walks must not recurse).
#[test]
fn load_linear_chain_5000_on_1mib_stack_succeeds() {
    let handle = std::thread::Builder::new()
        .stack_size(ONE_MIB)
        .spawn(|| {
            load_deep(5000);
        })
        .unwrap_or_else(|e| {
            panic!("spawn with stack_size={ONE_MIB} failed (do not silently raise stack): {e}")
        });
    handle
        .join()
        .expect("load thread panicked or aborted (stack overflow)");
}
