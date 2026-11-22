//! Values, outcomes and analyses (`CORE.md` sections 3 and 10).

use std::collections::BTreeSet;
use std::rc::Rc;

use crate::date::Date;
use crate::rational::RationalInteger;

use super::eval::{FrameId, InstanceId};
use super::term::{Dimension, FamilyId, TermId};

/// A request key: the path of an open parameter (`CORE.md` 7.2).
pub type Key = String;

#[derive(Debug, Clone, PartialEq, Eq)]
pub enum VetoReason {
    Missing(BTreeSet<Key>),
    Computation(String),
    InvalidData { key: Key, message: String },
    User(Option<String>),
}

impl VetoReason {
    pub fn is_missing(&self) -> bool {
        matches!(self, VetoReason::Missing(_))
    }
}

#[derive(Debug, Clone, PartialEq, Eq)]
pub enum Outcome {
    Val(Value),
    Veto(VetoReason),
}

impl Outcome {
    pub fn is_value(&self) -> bool {
        matches!(self, Outcome::Val(_))
    }

    pub fn computation(message: impl Into<String>) -> Self {
        Outcome::Veto(VetoReason::Computation(message.into()))
    }
}

/// `meas(q, F, u, w)` (`CORE.md` 3.1, 3.3).
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct Measure {
    /// Magnitude in the base unit of the family.
    pub base: RationalInteger,
    pub family: FamilyId,
    /// Index of the unit the value is expressed in.
    pub unit: usize,
    /// The instance of the family's owner whose scales size the value: none for a
    /// static family, and for a value of origin `several`.
    pub owner: Option<InstanceId>,
}

#[derive(Debug, Clone, PartialEq, Eq)]
pub enum Value {
    Bool(bool),
    Number(RationalInteger),
    Ratio(RationalInteger),
    Measure(Measure),
    /// `dimv(q, d)`: an intermediate of dimension `d` with no named family (`CORE.md` 4.2).
    Dim(RationalInteger, Dimension),
    Text(String),
    Date(Date),
    Time(crate::date::Time),
    /// A half-open range, lower end first.
    Range(Box<Value>, Box<Value>),
    List(Rc<Vec<Thunk>>),
    Instance(InstanceId),
}

/// A list element or an implicit binding: evaluated by need.
#[derive(Debug, Clone, PartialEq, Eq)]
pub enum Thunk {
    Ready(Box<Outcome>),
    Eval { frame: FrameId, term: TermId },
}

/// The outcome of a term together with its open and asked keys (`CORE.md` 10.2, 10.3).
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct Analysis {
    pub outcome: Outcome,
    pub open: BTreeSet<Key>,
    pub ask: BTreeSet<Key>,
}

impl Analysis {
    pub fn new(outcome: Outcome, open: BTreeSet<Key>, ask: BTreeSet<Key>) -> Self {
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

    pub fn settled_value(value: Value) -> Self {
        Analysis::new(Outcome::Val(value), BTreeSet::new(), BTreeSet::new())
    }

    pub fn settled(&self) -> bool {
        self.open.is_empty()
    }

    pub fn can_yield(&self) -> bool {
        self.outcome.is_value() || !self.ask.is_empty()
    }

    /// A settled veto whose reason is not missing data: no data changes it.
    pub fn settled_definitive_veto(&self) -> bool {
        self.settled() && matches!(&self.outcome, Outcome::Veto(reason) if !reason.is_missing())
    }
}
