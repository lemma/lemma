//! Run with cargo bench -p lemma-engine --bench scaling -- language
use criterion::{BenchmarkId, Criterion};
use lemma_engine::{data, Engine, Plan};
use std::fmt::Write;

fn prepare(source: &str) -> Plan {
    let mut e = Engine::new();
    e.load(source).expect("load");
    e.plan("invoice").expect("plan")
}

fn measure(c: &mut Criterion, name: &str, size: i64, source: &str, expected: impl Fn(i64) -> i64) {
    let plan = prepare(source);
    for x in [1, 2] {
        let result = plan
            .evaluate("2026", "2026", data! {"x":x})
            .expect("check invoice");
        assert_eq!(result["total"], expected(x), "{name} with {size} rows");
    }
    let mut group = c.benchmark_group(format!("language/{name}"));
    group.bench_function(BenchmarkId::new("prepare", size), |b| {
        b.iter(|| prepare(source))
    });
    group.bench_function(BenchmarkId::new("selected", size), |b| {
        let mut x = 1;
        b.iter(|| {
            x = 3 - x;
            let result = plan
                .evaluate("2026", "2026", data! {"x":x})
                .expect("invoice");
            std::hint::black_box(result["total"].format());
        });
    });
    if matches!(name, "chain" | "independent") {
        group.bench_function(BenchmarkId::new("all", size), |b| {
            b.iter(|| {
                let result = plan
                    .evaluate("2026", "2026", data! {"x":1})
                    .expect("invoice");
                for (_, outcome) in result.iter() {
                    std::hint::black_box(outcome.format());
                }
            })
        });
        let result = plan
            .evaluate("2026", "2026", data! {"x":1})
            .expect("invoice");
        group.bench_function(BenchmarkId::new("serialize", size), |b| {
            b.iter(|| serde_json::to_vec(&result).expect("results"))
        });
    }
    group.finish();
}

pub fn language(c: &mut Criterion) {
    let header = "spec invoice\ndata x: number\n";
    measure(
        c,
        "invoice",
        3,
        &format!(
            "{header}rule subtotal: x * 75\nrule tax: subtotal * 20%\nrule total: subtotal + tax"
        ),
        |x| x * 90,
    );
    let mut history = String::new();
    for year in 2001..=2026 {
        writeln!(
            history,
            "spec tariff {year}-01-01\nrule factor: {}",
            year - 2000
        )
        .unwrap();
    }
    let source = format!("{history}spec invoice 2001-01-01\ndata x: number\nuses tariff\nrule total: x * tariff.factor");
    measure(c, "temporal", 26, &source, |x| x * 26);
    let plan = prepare(&source);
    let mut year = "2026";
    c.bench_function("language/temporal/alternating", |b| {
        b.iter(|| {
            year = if year == "2026" { "2012" } else { "2026" };
            let a = plan
                .evaluate(year, year, data! {"x":1})
                .expect("select tariff");
            assert_eq!(a["total"], if year == "2026" { 26 } else { 12 });
        })
    });
    for size in [100, 1000, 5000] {
        let mut independent = header.to_owned();
        let mut chain = header.to_owned();
        let mut ascending = format!("{header}rule total: 0\n");
        let mut descending = ascending.clone();
        let mut miss = ascending.clone();
        let mut list=String::from("spec line\ndata price: number\nspec invoice\nuses line\ndata x: number\ndata lines: line list\n");
        for i in 0..size {
            writeln!(independent, "rule r{i}: x + {i}").unwrap();
            let previous = if i == 0 {
                "x".into()
            } else {
                format!("r{}", i - 1)
            };
            writeln!(chain, "rule r{i}: {previous} + 1").unwrap();
            writeln!(ascending, "  unless x is {i} then {i}").unwrap();
            writeln!(miss, "  unless x is {} then {i}", i + 3).unwrap();
            let key = size - i;
            writeln!(descending, "  unless x is {key} then {key}").unwrap();
            writeln!(list, "  -> with price: {}", i + 1).unwrap();
        }
        for source in [&mut chain, &mut independent] {
            writeln!(source, "rule total: r{}", size - 1).unwrap();
        }
        measure(c, "independent", size, &independent, |x| x + size - 1);
        measure(c, "chain", size, &chain, |x| x + size);
        measure(c, "late", size, &ascending, |x| x);
        measure(c, "early", size, &descending, |x| x);
        measure(c, "miss", size, &miss, |_| 0);
        list.push_str("rule total: (lines -> sum price) + x");
        let sum = size * (size + 1) / 2;
        measure(c, "list", size, &list, |x| sum + x);
        let plan = prepare(&list);
        let prices = (1..=size)
            .map(|p| p.to_string())
            .collect::<Vec<_>>()
            .join(", ");
        let cells = prepare(&format!(
            "spec invoice\ndata prices: number list -> with {prices}\nrule total: prices -> sum"
        ));
        let mut group = c.benchmark_group("language/list");
        group.bench_function(BenchmarkId::new("cell", size), |b| {
            b.iter(|| {
                let a = cells
                    .evaluate("2026", "2026", data! {"prices.2":7})
                    .unwrap();
                assert_eq!(a["total"], sum + 5);
            })
        });
        group.bench_function(BenchmarkId::new("replace", size), |b| {
            b.iter(|| {
                let a = plan
                    .evaluate("2026", "2026", data! {"lines":[{"price":45}],"x":2})
                    .unwrap();
                assert_eq!(a["total"], 47);
            })
        });
        group.finish();
    }
}
