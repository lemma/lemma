//! Core IR proof of concept: the core defined in `CORE.md`.
//!
//! Compiled only for tests with the `core-ir-poc` feature. This module does not
//! touch the surface language: programs are built directly as core terms.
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

mod check;
mod eval;
mod prim;
mod query;
mod term;
mod value;

#[cfg(test)]
mod query_tests;
#[cfg(test)]
mod tests;
