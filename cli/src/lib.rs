//! Shared services for the Lemma CLI, language server and OpenAPI tools.
pub mod deps;

pub mod catalog;
pub mod doc_fences;
pub mod documentation;
pub mod evaluation;
pub mod install;
pub mod lsp;
pub mod openapi;
pub mod workspace;

pub mod mcp {
    use crate::documentation;
    pub mod catalog;
    pub mod error;
    pub mod quality;
    pub mod tools;
}
