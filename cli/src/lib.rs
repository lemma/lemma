//! Command dispatch and shared services for the Lemma CLI and its consumers.
mod commands;
mod data_json;
pub mod diagnostics;
mod error_formatter;
#[cfg(test)]
#[path = "../tests/support/fixture_transport.rs"]
mod fixture_transport;
mod interactive;
mod server;
mod unit_value_prompt;

pub mod catalog;
pub mod deps;
pub mod doc_fences;
pub mod documentation;
pub mod evaluation;
pub mod install;
pub mod lsp;
pub mod mcp;
pub mod openapi;
pub mod output;
pub mod workspace;

/// The default of `--max-request-bytes` for `lemma server` and `lemma mcp`: 10 MB.
pub(crate) const DEFAULT_MAX_REQUEST_BYTES: usize = 10 * 1024 * 1024;

pub(crate) use commands::ServerArgs;
pub use commands::{command, dispatch, run, select_plan, select_request};
/// Engine types used in CLI workspace, plan and evaluation APIs.
pub use lemma_engine as engine;
