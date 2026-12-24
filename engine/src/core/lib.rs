//! The Lemma IR (`engine/verification/lean/Specification/Ir`), in Rust that Charon and Aeneas translate to
//! Lean. What it satisfies is in `engine/verification/lean/Specification`.

// The extraction harness runs the same host-backed tests as the engine.
#[cfg(test)]
#[path = "../borrowed.rs"]
mod borrowed;

pub mod eval;
pub mod ir;
pub mod math;
pub mod plan;
pub mod primitives;
