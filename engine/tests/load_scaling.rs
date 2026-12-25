#![cfg(feature = "compiler")]

//! Planning time and transitive input dependencies on wide and deep specifications.

use lemma_engine::Engine;
use std::fmt::Write;
use std::time::{Duration, Instant};

#[path = "load_scaling/sources.rs"]
mod sources;
use sources::{deep_source, unless_source, wide_source};

const DEEP_5000_MAX: Duration = Duration::from_secs(6);
const WIDE_5000_MAX: Duration = Duration::from_secs(21);
const UNLESS_5000_MAX: Duration = Duration::from_secs(4);

fn load_elapsed(code: String) -> Duration {
    let mut engine = Engine::new();
    let start = Instant::now();
    engine.load(code.as_str()).expect("load source");
    engine.validate().expect("validate catalog");
    start.elapsed()
}
#[test]
fn load_deep_5000_under_bound() {
    let elapsed = load_elapsed(deep_source(5000));
    assert!(
        elapsed < DEEP_5000_MAX,
        "deep N=5000 load {elapsed:?} exceeded bound {DEEP_5000_MAX:?}"
    );
}

#[test]
fn load_wide_5000_under_bound() {
    let elapsed = load_elapsed(wide_source(5000));
    assert!(
        elapsed < WIDE_5000_MAX,
        "wide N=5000 load {elapsed:?} exceeded bound {WIDE_5000_MAX:?}"
    );
}

#[test]
fn load_unless_5000_under_bound() {
    let elapsed = load_elapsed(unless_source(5000));
    assert!(
        elapsed < UNLESS_5000_MAX,
        "unless N=5000 load {elapsed:?} exceeded bound {UNLESS_5000_MAX:?}"
    );
}
/// One catalog of `rows` spec-written list rows; `consumers` specs each `uses`
/// it, and one shop `uses` every consumer. Rows are checked once against the
/// shared template plan and Arc-shared by every consumer, so load scales with
/// `rows`, not `rows × consumers`.
fn nested_catalog_source(rows: usize, consumers: usize) -> String {
    let mut code = String::with_capacity(rows * 40 + consumers * 120);
    writeln!(code, "spec cell\ndata zone: number\ndata price: number\n").unwrap();
    writeln!(
        code,
        "spec catalog\nuses cell\ndata cells: cell list\n  -> key zone"
    )
    .unwrap();
    for i in 0..rows {
        writeln!(code, "  -> with zone: {i}, price: {i}").unwrap();
    }
    for c in 0..consumers {
        writeln!(
            code,
            "\nspec consumer_{c}\nuses cat: catalog\nrule total_{c}: cat.cells -> sum price"
        )
        .unwrap();
    }
    writeln!(code, "\nspec shop").unwrap();
    for c in 0..consumers {
        writeln!(code, "uses c{c}: consumer_{c}").unwrap();
    }
    writeln!(code, "rule cheapest: c0.total_0").unwrap();
    code
}

// Pins full alphabetical transitive `needed_by_rules` for the wide shape.
#[test]
fn show_wide_200_needed_by_rules_alphabetical_transitive() {
    const N: usize = 200;
    let mut engine = Engine::new();
    engine
        .load(wide_source(N).as_str())
        .expect("wide N=200 must load");
    let show = engine.plan("bench_wide").expect("show must succeed");

    let mut expected_d0: Vec<String> = vec!["p0".to_string()];
    expected_d0.extend((0..N).map(|i| format!("s{i}")));
    expected_d0.sort();
    assert_eq!(
        show.needed_by("2026", "d0").expect("d0"),
        expected_d0,
        "d0 must list p0 and every s* in byte order"
    );

    let mut expected_d199 = vec!["p199".to_string(), "s199".to_string()];
    expected_d199.sort();
    assert_eq!(
        show.needed_by("2026", "d199").expect("d199"),
        expected_d199,
        "d199 must list only p199 and s199"
    );
}
const NESTED_CATALOG_MAX: Duration = Duration::from_secs(11);
#[test]
fn load_nested_catalog_scales_with_unique_rows() {
    let elapsed = load_elapsed(nested_catalog_source(2000, 40));
    assert!(
        elapsed < NESTED_CATALOG_MAX,
        "nested catalog rows=2000 consumers=40 load {elapsed:?} exceeded bound {NESTED_CATALOG_MAX:?}"
    );
}
