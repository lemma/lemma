//! Wide and deep specifications, shared with `engine/benches/growth.rs`.
use std::fmt::Write;

pub fn deep_source(n: usize) -> String {
    let mut code = String::with_capacity(n * 32);
    write!(code, "spec bench_deep\ndata x0: number\nrule r1: x0 + 1\n").unwrap();
    for i in 2..=n {
        writeln!(code, "rule r{i}: r{} + 1", i - 1).unwrap();
    }
    code
}

pub fn wide_source(n: usize) -> String {
    let mut code = String::with_capacity(n * 80);
    writeln!(code, "spec bench_wide").unwrap();
    for i in 0..n {
        writeln!(code, "data d{i}: number").unwrap();
    }
    for i in 0..n {
        writeln!(code, "rule p{i}: d{i} * 2").unwrap();
    }
    writeln!(code, "rule s0: p0").unwrap();
    for i in 1..n {
        writeln!(code, "rule s{i}: s{} + p{i}", i - 1).unwrap();
    }
    code
}

pub fn unless_source(n: usize) -> String {
    let mut code = String::with_capacity(n * 40);
    write!(code, "spec bench_unless\ndata x: number\nrule r: 0\n").unwrap();
    for i in 0..n {
        writeln!(code, "  unless x is {i} then {i}").unwrap();
    }
    code
}
