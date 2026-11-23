//! Lemma core: the core IR defined in `CORE.md`, beside the current engine.
//!
//! The crate has no dependencies. Exact arithmetic (`rational`, `bigint`) is copied
//! from the engine and trimmed to what the core uses; dates (`date`) and the
//! correctly rounded approximate functions (`approx`, `CORE.md` 8.1) are its own.
//! Programs are built directly as core terms; elaboration from the surface
//! language follows in phase 4 of `plan-unified-graph-poc.md`.
//!
//! Implemented from `CORE.md` so far: definitions with parameters, defaults and
//! refinements; results; application with sealing; instance lists from request
//! rows, including structural self-recursion; implicit parameters with providers;
//! `?now`; numbers, ratios, measures with literal and dynamic scales, text, dates;
//! strict operators, `and` / `or`, `choose`, `veto`, `is_veto`; list literals,
//! `map`, folds, `filter`, `first`, `last`; the single cycle check and typing;
//! open keys, asked keys and the demanded set.
//!
//! Queries (`query.rs`): interface and interface diff, dependencies, implicit
//! parameter sets, request keys, the program as of an instant, and time segments.

mod approx;
mod bigint;
pub mod check;
pub mod date;
pub mod elaborate;
pub mod error;
pub mod eval;
pub mod formatting;
pub mod limits;
mod literal_keys;
pub mod literals;
pub mod parsing;
mod prim;
pub mod query;
pub mod rational;
pub mod term;
pub mod value;

#[cfg(test)]
mod corpus_tests;
#[cfg(test)]
mod elaborate_tests;
#[cfg(test)]
mod query_tests;
#[cfg(test)]
mod tests;
