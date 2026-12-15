//! Lemma's verified Core, execution runtime and compiler.
//! Each Cargo feature includes the layers below it. The compiler is enabled by default.

// The extraction harness uses this same module tree as its crate root.
#[cfg(feature = "core")]
#[path = "core/lib.rs"]
mod verified;
#[cfg(feature = "core")]
pub(crate) use verified::{eval, ir, math, plan, primitives};

/// Program construction, planning, arithmetic, evaluation and dependency queries.
#[cfg(feature = "core")]
pub mod core {
    pub use crate::verified::{eval, ir::*, math, plan, primitives};
}

/// Checked loading and reusable execution of compiled artifacts.
#[cfg(feature = "runtime")]
pub mod runtime;

#[cfg(feature = "compiler")]
mod compiler;
#[cfg(feature = "compiler")]
pub use compiler::*;
