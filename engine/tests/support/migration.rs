//! Replay migrated sources with the same selection and clock as the direct checks.
use lemma_engine::core::eval::{cells::path_segments, query::machine::RequiredKeys};
use lemma_engine::runtime::{segments, ExecutionPlan, Input, Requirement, ResultValue};
use lemma_engine::{compile, ResourceLimits, Selection};

/// UTC microseconds since 0001-01-01 at the start of 2026.
pub const START_2026: u64 = 63_902_822_400_000_000;

pub fn saved_plan(source: &str, name: &str) -> ExecutionPlan {
    let bytes = compile(
        &format!("{name}.lemma"),
        source,
        Selection {
            repository: None,
            name,
            instant: START_2026,
        },
        &ResourceLimits::representation(),
    )
    .unwrap()
    .into_bytes()
    .unwrap();
    ExecutionPlan::from_bytes(&bytes, bytes.len()).unwrap()
}

/// Check the pending input before and after explanation. The mandatory keys are
/// a lower bound, so a conservative analysis can return no keys.
pub fn pending(plan: &ExecutionPlan, rule: &str, path: &str, excluded: &[&str]) -> bool {
    let label = plan.label(rule).unwrap();
    let parts = segments(path).unwrap();
    let key = plan.key(&parts).unwrap();
    let mut answer = plan.evaluate(Input::default()).unwrap();
    let Some(ResultValue::Violation(violations)) = answer.get(rule).unwrap() else {
        panic!("expected {rule} to require {path}")
    };
    assert_eq!(violations.len(), 1);
    assert_eq!(violations[0].path, path);
    assert_eq!(violations[0].requirement, Requirement::Present);
    let [before, after] = [false, true].map(|explain| {
        if explain {
            assert!(!answer.trace(label).unwrap().unwrap().is_empty());
        }
        let (needed, known) = answer.query(label).unwrap().unwrap();
        assert!(needed.spells(&key));
        assert!(!known.spells(&key));
        for other in excluded {
            let other = plan.key(&segments(other).unwrap()).unwrap();
            assert!(!needed.spells(&other));
            assert!(!known.spells(&other));
        }
        let RequiredKeys::Keys(keys) = answer.required(label).unwrap().unwrap() else {
            panic!("{rule} has a successful completion")
        };
        assert!(keys.len() <= 1);
        if let [required] = keys.as_slice() {
            assert_eq!(
                plan.caller_path(&path_segments(answer.heap(), *required))
                    .unwrap(),
                parts
            );
        }
        !keys.is_empty()
    });
    assert_eq!(before, after);
    before
}
