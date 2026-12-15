//! Public repository and version listings, in the engine's selection order.
use lemma_engine::parsing::{DateTimeValue, SpecRef};
use lemma_engine::Engine;
use serde::Serialize;
use std::collections::BTreeMap;
use std::fmt::Write;

#[derive(Serialize)]
pub struct Repository<'a> {
    #[serde(skip_serializing_if = "Option::is_none")]
    pub repository: Option<&'a str>,
    pub specs: Vec<Version<'a>>,
}

#[derive(Serialize)]
pub struct Version<'a> {
    pub name: &'a str,
    #[serde(skip_serializing_if = "Option::is_none")]
    pub effective_from: Option<&'a DateTimeValue>,
    #[serde(skip_serializing_if = "Option::is_none")]
    pub effective_to: Option<&'a DateTimeValue>,
    #[serde(skip_serializing_if = "Vec::is_empty")]
    pub dependencies: Vec<Dependency<'a>>,
}

#[derive(Serialize)]
pub struct Dependency<'a> {
    #[serde(skip_serializing_if = "Option::is_none")]
    pub repository: Option<&'a str>,
    pub name: &'a str,
    #[serde(skip_serializing_if = "Option::is_none")]
    pub effective: Option<&'a DateTimeValue>,
}

impl<'a> From<&'a SpecRef> for Dependency<'a> {
    fn from(target: &'a SpecRef) -> Self {
        Self {
            repository: target.repository.as_ref().map(|repo| repo.name.as_str()),
            name: &target.name,
            effective: target.effective.as_ref(),
        }
    }
}

pub fn repositories(engine: &Engine, all: bool) -> Vec<Repository<'_>> {
    let mut groups = BTreeMap::<Option<&str>, Vec<Version>>::new();
    groups.insert(None, Vec::new());
    let local = engine
        .specs()
        .filter(|spec| all || spec.dependency.is_none());
    let standard = engine.specs_in("lemma").filter(|_| all);
    for spec in local.chain(standard) {
        let versions = groups.entry(spec.repository.as_deref()).or_default();
        let declaration = &spec.declaration;
        if let Some(previous) = versions.last_mut() {
            if previous.name == declaration.name {
                previous.effective_to = declaration.effective_from();
            }
        }
        versions.push(Version {
            name: &declaration.name,
            effective_from: declaration.effective_from(),
            effective_to: None,
            dependencies: declaration
                .data
                .iter()
                .filter_map(|data| data.value.uses_spec_ref().map(Dependency::from))
                .collect(),
        });
    }
    groups
        .into_iter()
        .map(|(repository, specs)| Repository { repository, specs })
        .collect()
}

pub fn listing(repositories: &[Repository], all: bool) -> String {
    let mut output = String::new();
    for group in repositories.iter().filter(|group| !group.specs.is_empty()) {
        if !output.is_empty() {
            output.push('\n');
        }
        let indent = if let Some(repo) = group.repository {
            writeln!(output, "{repo}").unwrap();
            "  "
        } else {
            ""
        };
        for version in &group.specs {
            write!(output, "{indent}{}", version.name).unwrap();
            if version.effective_from.is_some() || version.effective_to.is_some() {
                output.push(' ');
            }
            if let Some(start) = version.effective_from {
                write!(output, "{start}").unwrap();
            }
            if let Some(end) = version.effective_to {
                write!(output, "...{end}").unwrap();
            }
            output.push('\n');
            if !all {
                for target in &version.dependencies {
                    write!(output, "{indent}  ").unwrap();
                    if let Some(repo) = target.repository {
                        write!(output, "{repo} ").unwrap();
                    }
                    output.push_str(target.name);
                    if let Some(date) = target.effective {
                        write!(output, " {date}").unwrap();
                    }
                    output.push('\n');
                }
            }
        }
    }
    output
}

pub fn workspace_names(engine: &Engine) -> std::collections::BTreeSet<&str> {
    engine
        .specs()
        .filter(|spec| spec.repository.is_none())
        .map(|spec| spec.declaration.name.as_str())
        .collect()
}
