//! Run each local test declaration at its own effective boundary.
use super::{Data, Engine, Error, Spec, Value, Violation};

#[derive(Debug, serde::Serialize)]
pub struct TestResult {
    pub book: Option<String>,
    pub spec: String,
    pub effective_from: Option<String>,
    pub name: String,
    pub source: String,
    pub line: usize,
    pub column: usize,
    pub failure: Option<TestFailure>,
}

#[derive(Debug, serde::Serialize)]
pub struct TestFailure {
    /// Empty when the assertion evaluated to false.
    pub violations: Vec<Violation>,
    pub explanation: String,
}

impl Engine {
    /// Local test suites, in book, name and effective date order.
    pub fn test_specs(&self) -> impl Iterator<Item = &Spec> {
        self.declarations().filter(|s| s.declaration.test_suite)
    }

    /// Run all local suites or every version of one named suite across books.
    /// Each version starts with empty inputs. Its effective boundary supplies
    /// both selection and clock, with the start of the calendar for undated suites.
    pub fn run_tests(&self, suite: Option<&str>) -> Result<Vec<TestResult>, Error> {
        self.validate().map_err(Error::Multiple)?;
        let mut results = Vec::new();
        for (family, versions) in self.specs.iter() {
            if suite.is_some_and(|name| !family.1.eq_ignore_ascii_case(name)) {
                continue;
            }
            for spec in versions.values().filter(|s| s.declaration.test_suite) {
                let plan = self.family_plan(family, &spec.location)?;
                let effective_from = spec
                    .declaration
                    .effective_from
                    .as_ref()
                    .map(ToString::to_string);
                let at = effective_from.as_deref().unwrap_or("0001-01-01");
                let answer = plan.evaluate(at, at, Data::new())?;
                for rule in spec.declaration.rules.iter().filter(|rule| rule.assertion) {
                    let outcome = answer
                        .rule(&rule.name)
                        .expect("BUG: planned test has no output");
                    let failure = match outcome.value() {
                        Some(Value::Boolean(true)) => None,
                        Some(Value::Boolean(false)) | None => Some(TestFailure {
                            violations: outcome.violations(),
                            explanation: outcome.explain().to_string(),
                        }),
                        Some(_) => unreachable!("BUG: non-boolean test passed planning"),
                    };
                    results.push(TestResult {
                        book: spec.book.clone(),
                        spec: spec.declaration.name.clone(),
                        effective_from: effective_from.clone(),
                        name: rule.name.clone(),
                        source: spec.location.file.clone(),
                        line: rule.source_location.span.line,
                        column: rule.source_location.span.col,
                        failure,
                    });
                }
            }
        }
        Ok(results)
    }
}
