//! Single source of truth for branch and veto decision semantics.
//!
//! The tree evaluator consults [`condition_outcome`] for piecewise unless-arm
//! conditions and logical operands (`and` / `or`). One rule: a vetoed condition
//! propagates its veto; a `true` boolean is [`BranchOutcome::Taken`]; a `false`
//! boolean is [`BranchOutcome::NotTaken`]. Connectives interpret those outcomes
//! via their absorbing / identity literals; this module does not.

use crate::computation::OperationResult;
use crate::planning::semantics::ValueKind;

/// Outcome of inspecting a branch condition or a boolean operand.
#[derive(Debug, Clone)]
pub enum BranchOutcome {
    /// The boolean was `true`.
    Taken,
    /// The boolean was `false`.
    NotTaken,
    /// This result becomes the value of the enclosing computation (vetoes
    /// that propagate).
    Propagate(OperationResult),
}

/// Read the boolean out of a non-vetoed result. Planning guarantees boolean
/// operands in these positions; anything else is a compiler bug and crashes.
fn boolean_value(result: &OperationResult, context: &str) -> bool {
    match result {
        OperationResult::Value(literal) => match &literal.value {
            ValueKind::Boolean(boolean) => *boolean,
            other => panic!("BUG: {context} expected a boolean, got {other:?}"),
        },
        OperationResult::Veto(veto) => {
            panic!("BUG: {context} inspected for a boolean while vetoed: {veto}")
        }
    }
}

/// How a piecewise unless-arm condition or a logical operand decides.
///
/// A vetoed condition propagates its veto as the enclosing result. A `true`
/// boolean is [`BranchOutcome::Taken`]; a `false` boolean is
/// [`BranchOutcome::NotTaken`].
pub fn condition_outcome(condition: &OperationResult) -> BranchOutcome {
    if condition.vetoed() {
        return BranchOutcome::Propagate(condition.clone());
    }
    if boolean_value(condition, "branch condition") {
        BranchOutcome::Taken
    } else {
        BranchOutcome::NotTaken
    }
}

/// Where the Piecewise arm scan stopped. Arm 0 is the default; unless arms
/// `1..arm_count` are scanned from the highest index down, like the evaluator.
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub enum PiecewiseDecision {
    /// Arm `arm` wins: every condition above it was `NotTaken`.
    Taken { arm: usize },
    /// Every unless condition was `NotTaken`; the default body wins.
    Default,
    /// The scan stopped at `arm`: its condition is not a settled boolean
    /// (not evaluated yet, or vetoed). Conditions above it were `NotTaken`.
    Undecided { arm: usize },
}

/// Scan unless-arm conditions high to low. `outcome(arm)` reports the
/// condition's decision, or `None` when there is none to read.
pub fn piecewise_decision(
    arm_count: usize,
    mut outcome: impl FnMut(usize) -> Option<BranchOutcome>,
) -> PiecewiseDecision {
    assert!(arm_count > 0, "BUG: empty piecewise");
    for arm in (1..arm_count).rev() {
        match outcome(arm) {
            Some(BranchOutcome::Taken) => return PiecewiseDecision::Taken { arm },
            Some(BranchOutcome::NotTaken) => continue,
            Some(BranchOutcome::Propagate(_)) | None => {
                return PiecewiseDecision::Undecided { arm };
            }
        }
    }
    PiecewiseDecision::Default
}

/// An arm [`open_arms`] reaches: its condition is read, and its body when `body`.
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub struct OpenArm {
    pub arm: usize,
    pub body: bool,
}

/// The arms some completion of the missing data can still reach, scanned like the
/// evaluator: from the last `unless` to the default (arm 0). A false condition goes on, a
/// true one ends the scan with its body, a vetoed one ends it. A condition that misses
/// data, or has no outcome yet, leaves its body and the arms under it open.
pub fn open_arms(
    arm_count: usize,
    mut outcome: impl FnMut(usize) -> Option<BranchOutcome>,
) -> Vec<OpenArm> {
    assert!(arm_count > 0, "BUG: empty piecewise");
    let mut open = Vec::new();
    for arm in (1..arm_count).rev() {
        let (body, last) = match outcome(arm) {
            Some(BranchOutcome::Taken) => (true, true),
            Some(BranchOutcome::NotTaken) => (false, false),
            Some(BranchOutcome::Propagate(veto)) if !veto.is_missing_data() => (false, true),
            Some(BranchOutcome::Propagate(_)) | None => (true, false),
        };
        open.push(OpenArm { arm, body });
        if last {
            return open;
        }
    }
    open.push(OpenArm { arm: 0, body: true });
    open
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::computation::VetoType;

    fn outcome_from(
        list: &[Option<BranchOutcome>],
    ) -> impl FnMut(usize) -> Option<BranchOutcome> + '_ {
        move |arm| list[arm].clone()
    }

    #[test]
    fn piecewise_decision_default_when_all_not_taken() {
        let outcomes = [
            None,
            Some(BranchOutcome::NotTaken),
            Some(BranchOutcome::NotTaken),
        ];
        assert_eq!(
            piecewise_decision(3, outcome_from(&outcomes)),
            PiecewiseDecision::Default
        );
    }

    #[test]
    fn piecewise_decision_highest_taken_wins() {
        let outcomes = [None, Some(BranchOutcome::Taken), Some(BranchOutcome::Taken)];
        assert_eq!(
            piecewise_decision(3, outcome_from(&outcomes)),
            PiecewiseDecision::Taken { arm: 2 }
        );
    }

    #[test]
    fn piecewise_decision_stops_at_unfilled_condition() {
        let outcomes = [
            None,
            Some(BranchOutcome::Taken),
            None,
            Some(BranchOutcome::NotTaken),
        ];
        assert_eq!(
            piecewise_decision(4, outcome_from(&outcomes)),
            PiecewiseDecision::Undecided { arm: 2 }
        );
    }

    #[test]
    fn piecewise_decision_stops_at_vetoed_condition() {
        let veto = OperationResult::Veto(VetoType::computation("no"));
        let outcomes = [
            None,
            Some(BranchOutcome::Taken),
            Some(BranchOutcome::Propagate(veto)),
        ];
        assert_eq!(
            piecewise_decision(3, outcome_from(&outcomes)),
            PiecewiseDecision::Undecided { arm: 2 }
        );
    }
    use crate::planning::semantics::{DataPath, LiteralValue};

    fn boolean(value: bool) -> OperationResult {
        OperationResult::from_literal(LiteralValue::from_bool(value))
    }

    fn user_veto() -> OperationResult {
        OperationResult::Veto(VetoType::UserDefined {
            message: Some("blocked".to_string()),
        })
    }

    fn missing_data_veto() -> OperationResult {
        OperationResult::Veto(VetoType::missing_data(
            DataPath::new(vec![], "x".to_string()),
            None,
        ))
    }

    #[test]
    fn propagates_any_veto() {
        assert!(matches!(
            condition_outcome(&user_veto()),
            BranchOutcome::Propagate(_)
        ));
        assert!(matches!(
            condition_outcome(&missing_data_veto()),
            BranchOutcome::Propagate(_)
        ));
    }

    #[test]
    fn boolean_decides_when_not_vetoed() {
        assert!(matches!(
            condition_outcome(&boolean(true)),
            BranchOutcome::Taken
        ));
        assert!(matches!(
            condition_outcome(&boolean(false)),
            BranchOutcome::NotTaken
        ));
    }
}
