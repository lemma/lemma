//! The Lemma IR (`core/CORE.md`), in Rust that Charon and Aeneas translate to Lean. What
//! it satisfies is in `core/lean/Specification` (`plan-core.md`).
//!
//! `ir` is what a program is, `planning` makes a plan of a program, `evaluation` an answer of a
//! plan and a request, and `math` is numbers and dates, with the loops and vector helpers that
//! all use. Each uses only those below it: `ir` and `math` nothing else but `math`, `planning`
//! those two, and `evaluation` the other three.

pub mod evaluation;
pub mod ir;
pub mod math;
pub mod planning;
