#[path = "../../../../../cli/src/deps.rs"]
pub mod deps;
#[path = "../../../../../cli/src/lsp/mod.rs"]
pub mod lsp;
pub use lsp::*;

#[cfg(target_arch = "wasm32")]
pub mod browser;
