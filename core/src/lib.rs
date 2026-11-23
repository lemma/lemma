//! The Lemma IR (`core/CORE.md`), in Rust that Charon and Aeneas translate to Lean. The laws
//! it satisfies are in `core/verified` (`plan-core.md`).

pub mod analyses;
pub mod answers;
pub mod approximate;
pub mod calendar;
pub mod enclosures;
pub mod evaluation;
pub mod key_sets;
pub mod naturals;
pub mod operators;
pub mod planning;
pub mod primitives;
pub mod programs;
pub mod rationals;
pub mod roots;
pub mod tables;
pub mod walks;
