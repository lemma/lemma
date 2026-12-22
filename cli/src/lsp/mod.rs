//! Lemma LSP: library for native (stdio) and WASM (browser streams) builds.

pub mod completion;
pub mod definition;
pub mod diagnostics;
pub mod semantic_tokens;
pub mod server;
pub mod workspace;

#[cfg(test)]
mod textmate_drift;

#[cfg(test)]
mod zed_drift;

#[cfg(not(target_arch = "wasm32"))]
pub mod workspace_files;

#[cfg(not(target_arch = "wasm32"))]
pub mod stdio;

use lemma_engine::{
    parsing::{DateTimeValue, LemmaSpec},
    Engine, Error, SpecName,
};

fn lookup_name<'a>(repository: Option<&'a str>, name: &'a str) -> SpecName<'a> {
    match repository {
        Some(repo) => (repo, name).into(),
        None => name.into(),
    }
}

fn at(date: Option<&DateTimeValue>) -> DateTimeValue {
    date.cloned().unwrap_or_else(|| {
        chrono::Utc::now()
            .to_rfc3339_opts(chrono::SecondsFormat::Micros, true)
            .parse()
            .expect("BUG: UTC timestamp must parse")
    })
}

trait Lookup {
    fn spec_declaration(
        &self,
        repo: Option<&str>,
        name: &str,
        date: Option<&DateTimeValue>,
    ) -> Result<&LemmaSpec, Error>;
    fn selected_plan(
        &self,
        repo: Option<&str>,
        name: &str,
        date: Option<&DateTimeValue>,
    ) -> Result<crate::evaluation::Target, Error>;
}
impl Lookup for Engine {
    fn spec_declaration(
        &self,
        repo: Option<&str>,
        name: &str,
        date: Option<&DateTimeValue>,
    ) -> Result<&LemmaSpec, Error> {
        Ok(&self
            .declaration(lookup_name(repo, name), &at(date))?
            .declaration)
    }
    fn selected_plan(
        &self,
        repo: Option<&str>,
        name: &str,
        date: Option<&DateTimeValue>,
    ) -> Result<crate::evaluation::Target, Error> {
        crate::evaluation::Target::new(self, lookup_name(repo, name), &at(date).to_string())
    }
}
