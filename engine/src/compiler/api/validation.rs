//! Validate reachable selections and recover independent diagnostics after a failure.
use super::{resolve, Engine, Error, Selection, Span};
use crate::compiler::parsing::{ExpressionKind, LemmaRule};
use std::collections::{BTreeMap, BTreeSet};
use std::sync::Arc;

impl Engine {
    pub(super) fn validation_errors(&self) -> impl Iterator<Item = Error> + '_ {
        self.validation_selections()
            .filter_map(|(_, result)| result.err())
    }

    fn validation_selections(&self) -> impl Iterator<Item = (Selection<'_>, Result<(), Error>)> {
        self.specs
            .iter()
            .flat_map(move |(family @ (book, name), versions)| {
                let (start, spec) = versions.first_key_value().expect("BUG: empty spec family");
                let root = Selection {
                    book: book.as_deref(),
                    name,
                    instant: start.unwrap_or(0),
                };
                let at = &spec.location;
                // A successful family admission validates every declaration.
                // Isolate declarations only to recover independent diagnostics.
                let Err(error) = self.family_plan(family, at) else {
                    return vec![(root, Ok(()))];
                };
                if versions.len() == 1 {
                    return vec![(root, Err(self.independent_rules(root, at, error)))];
                }
                let mut diagnostics = Vec::new();
                for (&start, spec) in versions {
                    let selection = Selection {
                        instant: start.unwrap_or(0),
                        ..root
                    };
                    let result = self
                        .plan_in(selection, &spec.location, false)
                        .map(drop)
                        .map_err(|e| self.independent_rules(selection, &spec.location, e));
                    diagnostics.push((selection, result));
                }
                if diagnostics.iter().all(|(_, result)| result.is_ok()) {
                    return vec![(root, Err(error))];
                }
                diagnostics
            })
    }

    fn independent_rules(&self, root: Selection<'_>, at: &Span, first: Error) -> Error {
        let Error::Source(_) = first else {
            return first;
        };
        let mut errors = Vec::new();
        let mut error = first;
        let mut catalog = self.clone();
        let family = (root.book.map(str::to_owned), root.name.to_owned());
        loop {
            let Error::Source(issue) = &error else {
                break;
            };
            let site = issue.at();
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
            let Err(next) = catalog.plan_in(root, at, false) else {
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

#[cfg(test)]
mod tests {
    use super::Engine;

    #[test]
    fn validation_admits_each_valid_family_once() {
        let mut engine = Engine::new();
        engine
            .load(
                "spec tariff 2025
rule rate: 10%
spec tariff 2026
rule rate: 20%
spec line 2025
uses tariff
rule rate: tariff.rate
spec invoice 2025
uses line
rule rate: line.rate
spec invoice 2027
rule rate: 30%
spec frozen 2025
uses line 2025-06-01
rule rate: line.rate
spec filed_return 2025
data filed: date
uses line -> effective filed
rule rate: line.rate
spec basket 2025
uses line
data lines: line list
rule total: lines -> sum rate
spec unrelated 2025-07-01
rule quantity: 1",
            )
            .expect("tariff catalog");
        let visits = engine
            .validation_selections()
            .map(|(root, result)| {
                result.expect("valid selection");
                (root.name, root.instant)
            })
            .collect::<Vec<_>>();
        let starts = |family: &str| {
            visits
                .iter()
                .filter(|(name, _)| *name == family)
                .map(|&(_, instant)| instant)
                .collect::<Vec<_>>()
        };
        let tariffs = starts("tariff");
        assert_eq!(tariffs.len(), 1);
        assert_eq!(starts("line"), tariffs[..1]);
        assert_eq!(starts("basket"), tariffs[..1]);
        assert_eq!(starts("frozen"), tariffs[..1]);
        assert_eq!(starts("filed_return"), tariffs[..1]);
        let invoices = starts("invoice");
        assert_eq!(invoices, tariffs);
        assert_eq!(visits.len(), 7);
        let plan = engine.plan("invoice").unwrap();
        for (date, rate) in [("2025", "10%"), ("2026", "20%"), ("2027", "30%")] {
            assert_eq!(
                plan.evaluate(date, date, crate::data! {}).unwrap()["rate"].format(),
                Some(rate)
            );
        }
    }

    #[test]
    fn imported_row_template_uses_the_request_instant() {
        let mut engine = Engine::new();
        engine
            .load(
                "spec tariff 2025
rule rate: 10
spec tariff 2026
rule rate: 20
spec line 2025
uses tariff
data quantity: number
rule fee: quantity * tariff.rate
spec basket 2025
uses line
data lines: line list -> add quantity: 3
rule total: lines -> sum fee",
            )
            .unwrap();
        let plan = engine.plan("basket").unwrap();
        for (date, total) in [("2025", 30), ("2026", 60), ("2025", 30)] {
            let answer = plan.evaluate(date, date, crate::data! {}).unwrap();
            assert_eq!(answer["total"], total);
        }
    }

    #[test]
    fn pinned_catalog_rows_do_not_advance_the_callers_selection() {
        let mut engine = Engine::new();
        engine
            .load(
                "spec tariff 2025
data quantity: number
rule fee: quantity * 10
spec tariff 2026
data quantity: number
rule fee: quantity * 20
spec invoice 2025
uses tariff 2025-01-01
rule rows: tariff list -> add quantity: 3
rule total: rows -> sum fee",
            )
            .expect("tariff catalog");
        let mut invoices = engine
            .validation_selections()
            .filter(|(root, _)| root.name == "invoice");
        invoices
            .next()
            .expect("initial invoice")
            .1
            .expect("valid invoice");
        assert!(invoices.next().is_none());
        let plan = engine.plan("invoice").expect("pinned invoice");
        assert_eq!(
            plan.evaluate("2027", "2027", crate::data! {})
                .expect("calculated invoice")["total"],
            30
        );
    }

    #[test]
    fn validation_recovers_after_a_transitive_gap_and_checks_later_changes() {
        let mut engine = Engine::new();
        engine
            .load(
                "spec tariff 2025
rule rate: 10%
spec tariff 2026
rule levy: 20%
spec tariff 2027
rule rate: 30%
spec tariff 2028
rule credit: 40%
spec line 2025
uses tariff
rule rate: tariff.rate
spec invoice 2025
uses line
rule rate: line.rate
spec invoice 2026
uses line
rule rate: line.rate
spec invoice 2027
uses line
rule rate: line.rate
spec invoice 2028
uses line
rule rate: line.rate",
            )
            .expect("parse declarations");
        let valid = engine
            .validation_selections()
            .filter(|(root, _)| root.name == "invoice")
            .map(|(_, result)| result.is_ok())
            .collect::<Vec<_>>();
        assert_eq!(valid, [true, false, true, false]);
    }
}
