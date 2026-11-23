//! The combinators of analyses (`CORE.md` 7.4, 10.2).

use crate::answers::{Analysis, Key, Outcome, Reason, Value};
use crate::key_sets::{one, union};

pub fn settled(value: Value) -> Analysis {
    Analysis {
        outcome: Outcome::Value(value),
        open: Vec::new(),
        asked: Vec::new(),
    }
}

pub fn fixed(reason: Reason) -> Analysis {
    Analysis {
        outcome: Outcome::Veto(reason),
        open: Vec::new(),
        asked: Vec::new(),
    }
}

/// The analysis of a parameter without a value (10.3).
pub fn unprovided(key: Key) -> Analysis {
    Analysis {
        outcome: Outcome::Veto(Reason::Missing(one(key))),
        open: one(key),
        asked: one(key),
    }
}

/// `mk`: the asked keys of a value are dropped.
pub fn analysis(outcome: Outcome, open: Vec<Key>, asked: Vec<Key>) -> Analysis {
    match outcome {
        Outcome::Value(value) => Analysis {
            outcome: Outcome::Value(value),
            open,
            asked: Vec::new(),
        },
        Outcome::Veto(reason) => Analysis {
            outcome: Outcome::Veto(reason),
            open,
            asked,
        },
    }
}

pub fn is_settled(a: &Analysis) -> bool {
    a.open.is_empty()
}

/// A veto with a reason other than `missing`.
pub fn is_hard(a: &Analysis) -> bool {
    match &a.outcome {
        Outcome::Value(_) => false,
        Outcome::Veto(reason) => match reason {
            Reason::Missing(_) => false,
            Reason::Computation(_) => true,
            Reason::User(_) => true,
        },
    }
}

pub fn is_definitive(a: &Analysis) -> bool {
    is_settled(a) && is_hard(a)
}

pub fn can_yield(a: &Analysis) -> bool {
    match &a.outcome {
        Outcome::Value(_) => true,
        Outcome::Veto(_) => !a.asked.is_empty(),
    }
}

/// The operands of a strict operator so far.
pub struct Strict {
    /// The first veto that is not `missing`.
    pub hard: Option<Reason>,
    /// Some operand is missing.
    pub missing: bool,
    pub keys: Vec<Key>,
    pub values: Vec<Value>,
    pub open: Vec<Key>,
    pub asked: Vec<Key>,
    /// Some operand is settled definitive.
    pub definitive: bool,
}

pub fn strict() -> Strict {
    Strict {
        hard: None,
        missing: false,
        keys: Vec::new(),
        values: Vec::new(),
        open: Vec::new(),
        asked: Vec::new(),
        definitive: false,
    }
}

fn keep_first(first: Option<Reason>, reason: Reason) -> Option<Reason> {
    match first {
        None => Some(reason),
        Some(earlier) => Some(earlier),
    }
}

fn strict_veto(mut s: Strict, a: &Analysis, reason: &Reason) -> Strict {
    s.asked = union(&s.asked, &a.asked);
    match reason {
        Reason::Missing(keys) => {
            s.missing = true;
            s.keys = union(&s.keys, keys);
        }
        Reason::Computation(_) => s.hard = keep_first(s.hard, reason.clone()),
        Reason::User(_) => s.hard = keep_first(s.hard, reason.clone()),
    }
    s
}

/// The next operand.
pub fn strict_add(mut s: Strict, a: &Analysis) -> Strict {
    s.open = union(&s.open, &a.open);
    if is_definitive(a) {
        s.definitive = true;
    }
    match &a.outcome {
        Outcome::Value(value) => {
            s.asked = union(&s.asked, &a.open);
            s.values.push(*value);
            s
        }
        Outcome::Veto(reason) => strict_veto(s, a, reason),
    }
}

/// 7.6: the outcome of a branch.
fn branch_outcome(c: &Analysis, b: &Analysis, d: &Analysis) -> Outcome {
    match &c.outcome {
        Outcome::Value(Value::Boolean(true)) => b.outcome.clone(),
        Outcome::Value(Value::Boolean(false)) => d.outcome.clone(),
        Outcome::Veto(reason) => Outcome::Veto(reason.clone()),
    }
}

/// The asked keys of a branch whose condition is not settled. A term that cannot yield has no
/// asked keys.
fn branch_asked(c: &Analysis, b: &Analysis, d: &Analysis) -> Vec<Key> {
    if can_yield(b) || can_yield(d) {
        union(&union(&c.open, &b.asked), &d.asked)
    } else {
        Vec::new()
    }
}

/// `branch` for a condition that is not settled.
pub fn branch(c: &Analysis, b: &Analysis, d: &Analysis) -> Analysis {
    analysis(
        branch_outcome(c, b, d),
        union(&union(&c.open, &b.open), &d.open),
        branch_asked(c, b, d),
    )
}
