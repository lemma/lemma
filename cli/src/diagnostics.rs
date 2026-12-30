//! Preserve the first occurrence of each problem across shared imports.
use lemma_engine::{Diagnostic, Error};

#[derive(Debug, Clone, PartialEq, Eq, serde::Serialize)]
pub struct Diagnostics<T = Diagnostic> {
    pub diagnostics: Vec<T>,
}

impl From<Error> for Diagnostics {
    fn from(error: Error) -> Self {
        Self {
            diagnostics: unique(error.diagnostics()),
        }
    }
}

pub fn unique(issues: Vec<Diagnostic>) -> Vec<Diagnostic> {
    indexmap::IndexSet::<Diagnostic>::from_iter(issues)
        .into_iter()
        .collect()
}

pub fn kind(issue: &Diagnostic) -> (String, serde_json::Value) {
    let mut kind = serde_json::to_value(&issue.kind).expect("BUG: diagnostic kind must serialize");
    let serde_json::Value::String(code) = kind
        .as_object_mut()
        .expect("BUG: tagged diagnostic")
        .remove("code")
        .expect("BUG: required code")
    else {
        unreachable!("BUG: diagnostic requires a code")
    };
    (code, kind)
}
