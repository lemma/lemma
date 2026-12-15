//! Recover independent diagnostics only after the actual selection failed.
use super::{resolve, Engine, Error, Selection, Span};
use crate::compiler::parsing::{ExpressionKind, LemmaRule};
use std::collections::{BTreeMap, BTreeSet};
use std::sync::Arc;

impl Engine {
    pub(super) fn independent_rules(&self, root: Selection<'_>, at: &Span, first: Error) -> Error {
        let Error::Source { .. } = first else {
            return first;
        };
        let mut errors = Vec::new();
        let mut error = first;
        let mut catalog = self.clone();
        let family = (root.repository.map(str::to_owned), root.name.to_owned());
        loop {
            let Error::Source { at: site, .. } = &error else {
                break;
            };
            let versions = Arc::make_mut(&mut catalog.specs)
                .get_mut(&family)
                .expect("BUG: validation selected a loaded family");
            let (_, spec) = versions
                .range_mut(..=Some(root.instant))
                .next_back()
                .expect("BUG: validation selected an effective declaration");
            let Some(rule) = spec.declaration.rules.iter().find(|rule| {
                let span = resolve::span(&rule.source_location);
                span.file == site.file && span.start <= site.start && span.end >= site.end
            }) else {
                if errors.is_empty() {
                    return error;
                }
                break;
            };
            // Only inspect rules that cannot read the failed declaration.
            // No invented value or type may reach downstream checking.
            let excluded = readers(&spec.declaration.rules, &rule.name);
            errors.push(error);
            let rules = &mut Arc::make_mut(spec).declaration.rules;
            rules.retain(|rule| !excluded.contains(&rule.name));
            if rules.is_empty() {
                break;
            }
            let Err(next) = catalog.plan_selected(root, at) else {
                break;
            };
            error = next;
        }
        Error::check_sources(errors).expect_err("BUG: diagnostic recovery starts with an error")
    }
}

fn readers(rules: &[LemmaRule], failed: &str) -> BTreeSet<String> {
    let mut users = BTreeMap::<_, Vec<_>>::new();
    for rule in rules {
        let expressions = std::iter::once(&rule.expression).chain(
            rule.unless_clauses
                .iter()
                .flat_map(|clause| [&clause.condition, &clause.result]),
        );
        for expression in expressions {
            for id in expression.table.ids() {
                if let ExpressionKind::Reference(reference) = expression.table.kind(id) {
                    let head = reference.segments.first().unwrap_or(&reference.name);
                    users
                        .entry(head.as_str())
                        .or_default()
                        .push(rule.name.as_str());
                }
            }
        }
    }
    let mut stack = vec![failed];
    let mut seen = BTreeSet::new();
    while let Some(name) = stack.pop() {
        if seen.insert(name.to_owned()) {
            stack.extend(users.remove(name).into_iter().flatten());
        }
    }
    seen
}
