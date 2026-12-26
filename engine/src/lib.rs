//! Lemma's verified Core, execution runtime and compiler.
//!
//! - `compiler` (default) provides `Engine` for loading source and preparing reusable plans.
//! - `runtime` loads compiled artifacts and checks them against local limits.
//! - `core` provides direct access to the verified program representation and evaluator.
//!
//! Each feature includes the layers below it. Set `default-features = false` and enable
//! `runtime` to deploy without a parser, or `core` to use no external dependencies.

#![cfg_attr(coverage_nightly, feature(coverage_attribute))]

#[cfg(feature = "core")]
mod allocation;
#[cfg(all(feature = "core", not(test)))]
mod borrowed;

// The extraction harness uses this same module tree as its crate root.
#[cfg(feature = "core")]
#[cfg_attr(coverage_nightly, coverage(off))]
#[path = "core/lib.rs"]
mod verified;
#[cfg(feature = "core")]
pub(crate) use verified::{eval, ir, math, plan, primitives};

/// Program construction, planning, arithmetic, evaluation and dependency queries.
#[cfg(feature = "core")]
pub mod core {
    pub use crate::allocation::allocator;
    pub use crate::verified::{eval, ir::*, math, plan, primitives};
}

#[cfg(feature = "core")]
mod rational;
#[cfg(feature = "core")]
pub use core::math::rationals::Rational;
#[cfg(feature = "core")]
pub use rational::RationalError;

/// Checked loading and reusable execution of compiled artifacts.
#[cfg(feature = "runtime")]
pub mod runtime;

#[cfg(feature = "compiler")]
mod compiler;
#[cfg(feature = "compiler")]
pub use compiler::*;
