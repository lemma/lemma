#![cfg(target_arch = "wasm32")]

mod browser;
#[path = "../../../../cli/src/catalog.rs"]
pub mod catalog;
#[path = "../../../../cli/src/deps.rs"]
pub mod deps;
#[path = "../../../../cli/src/diagnostics.rs"]
pub mod diagnostics;
mod engine;
#[path = "../../../../cli/src/evaluation.rs"]
pub mod evaluation;
#[path = "../../../../cli/src/lsp/mod.rs"]
pub mod lsp;
#[path = "../../../../cli/src/openapi.rs"]
pub mod openapi;
#[path = "../../../../cli/src/mcp/quality.rs"]
mod quality;
