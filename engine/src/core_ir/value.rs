//! Values, outcomes and analyses (`CORE.md` sections 3 and 10).

use std::collections::{BTreeMap, BTreeSet};
use std::rc::Rc;

use crate::computation::rational::RationalInteger;
use crate::planning::semantics::SemanticDateTime;

use super::eval::{FrameId, InstanceId};
use super::term::{FamilyId, TermId};

/// A request key: the path of an open parameter (`CORE.md` 7.2).
pub(super) type Key = String;

#[derive(Debug, Clone, PartialEq, Eq)]
pub(super) enum VetoReason {
    Missing(BTreeSet<Key>),
    Computation(String),
    InvalidData { key: Key, message: String },
    User(Option<String>),
}

impl VetoReason {
    pub(super) fn is_missing(&self) -> bool {
        matches!(self, VetoReason::Missing(_))
    }
}

#[derive(Debug, Clone, PartialEq, Eq)]
pub(super) enum Outcome {
    Val(Value),
    Veto(VetoReason),
}

impl Outcome {
    pub(super) fn is_value(&self) -> bool {
        matches!(self, Outcome::Val(_))
    }

    pub(super) fn computation(message: impl Into<String>) -> Self {
        Outcome::Veto(VetoReason::Computation(message.into()))
    }
}

/// Where a unit's scale comes from (`CORE.md` 3.3).
#[derive(Debug, Clone, PartialEq, Eq)]
pub(super) enum ScaleSource {
    Literal(RationalInteger),
    Dynamic(Thunk),
}

#[derive(Debug, Clone, PartialEq, Eq)]
pub(super) struct Measure {
    /// Magnitude in the base unit of the family.
    pub(super) base: RationalInteger,
    pub(super) family: FamilyId,
    /// Index of the unit the value is expressed in.
    pub(super) unit: usize,
    /// Scale environment, by unit index. A unit absent here has no agreed scale.
    pub(super) scales: Rc<BTreeMap<usize, ScaleSource>>,
}

#[derive(Debug, Clone, PartialEq, Eq)]
pub(super) enum Value {
    Bool(bool),
    Number(RationalInteger),
    Ratio(RationalInteger),
    Measure(Measure),
    Text(String),
    Date(SemanticDateTime),
    List(Rc<Vec<Thunk>>),
    Instance(InstanceId),
}

/// A list element or an implicit binding: evaluated by need.
#[derive(Debug, Clone, PartialEq, Eq)]
pub(super) enum Thunk {
    Ready(Box<Outcome>),
    Eval { frame: FrameId, term: TermId },
}

/// The outcome of a term together with its open and asked keys (`CORE.md` 10.2, 10.3).
#[derive(Debug, Clone, PartialEq, Eq)]
pub(super) struct Analysis {
    pub(super) outcome: Outcome,
    pub(super) open: BTreeSet<Key>,
    pub(super) ask: BTreeSet<Key>,
}

impl Analysis {
    pub(super) fn new(outcome: Outcome, open: BTreeSet<Key>, ask: BTreeSet<Key>) -> Self {
        let ask = if outcome.is_value() {
            BTreeSet::new()
        } else {
            ask
        };
        assert!(
            ask.is_subset(&open),
            "BUG: asked keys {ask:?} must be a subset of open keys {open:?}"
        );
        Analysis { outcome, open, ask }
    }

    pub(super) fn settled_value(value: Value) -> Self {
        Analysis::new(Outcome::Val(value), BTreeSet::new(), BTreeSet::new())
    }

    pub(super) fn settled(&self) -> bool {
        self.open.is_empty()
    }

    pub(super) fn can_yield(&self) -> bool {
        self.outcome.is_value() || !self.ask.is_empty()
    }

    /// A settled veto whose reason is not missing data: no data changes it.
    pub(super) fn settled_definitive_veto(&self) -> bool {
        self.settled() && matches!(&self.outcome, Outcome::Veto(reason) if !reason.is_missing())
    }
}
