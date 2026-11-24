//! The combinators of analyses (`CORE.md` 7.4, 10.2).

use crate::evaluation::answer::{Entry, Read};
use crate::evaluation::key_sets::{one, union};
use crate::evaluation::outcomes::boolean;
use crate::evaluation::values::{Analysis, Item, Message, Outcome, Place, Reason, Value};
use crate::ir::program::Predicate;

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
pub fn unprovided(key: Place) -> Analysis {
    Analysis {
        outcome: Outcome::Veto(Reason::Missing(one(key))),
        open: one(key),
        asked: one(key),
    }
}

/// `mk`: the asked keys of a value are dropped.
pub fn analysis(outcome: Outcome, open: Vec<Place>, asked: Vec<Place>) -> Analysis {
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
            Reason::InvalidData(_, _) => true,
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

pub fn is_boolean(outcome: &Outcome, b: bool) -> bool {
    match outcome {
        Outcome::Value(Value::Item(Item::Boolean(c))) => *c == b,
        Outcome::Value(_) => false,
        Outcome::Veto(_) => false,
    }
}

pub fn is_value(outcome: &Outcome) -> bool {
    match outcome {
        Outcome::Value(_) => true,
        Outcome::Veto(_) => false,
    }
}

/// The outcome is a value other than `true`.
pub fn is_untrue(outcome: &Outcome) -> bool {
    match outcome {
        Outcome::Value(Value::Item(Item::Boolean(b))) => !*b,
        Outcome::Value(_) => true,
        Outcome::Veto(_) => false,
    }
}

/// The operands of a strict operator so far.
pub struct Strict {
    /// The first veto that is not `missing`.
    pub hard: Option<Reason>,
    /// Some operand is missing.
    pub missing: bool,
    pub keys: Vec<Place>,
    pub values: Vec<Value>,
    pub open: Vec<Place>,
    pub asked: Vec<Place>,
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
        Reason::InvalidData(_, _) => s.hard = keep_first(s.hard, reason.clone()),
        Reason::User(_) => s.hard = keep_first(s.hard, reason.clone()),
    }
    s
}

/// The next operand.
pub fn strict_add(mut s: Strict, a: &Analysis) -> Strict {
    s.open = union(&s.open, &a.open);
    let definitive = is_definitive(a);
    s.definitive = s.definitive || definitive;
    match &a.outcome {
        Outcome::Value(value) => {
            s.asked = union(&s.asked, &a.open);
            s.values.push(value.clone());
            s
        }
        Outcome::Veto(reason) => strict_veto(s, a, reason),
    }
}

/// The operands read by a strict operator.
pub fn strict_all(entries: &[Entry], reads: &[Read]) -> Strict {
    let mut all = strict();
    let mut i = 0;
    while i < reads.len() {
        all = strict_add(all, &entries[reads[i].entry].analysis);
        i += 1;
    }
    all
}

/// The operands of a junction so far (7.5).
pub struct Junction {
    /// Some operand is the absorbing value.
    pub absorbed: bool,
    /// Some operand is the absorbing value, and settled.
    pub settled: bool,
    /// The first veto.
    pub veto: Option<Reason>,
    pub open: Vec<Place>,
}

fn junction() -> Junction {
    Junction {
        absorbed: false,
        settled: false,
        veto: None,
        open: Vec::new(),
    }
}

fn junction_veto(first: Option<Reason>, outcome: &Outcome) -> Option<Reason> {
    match outcome {
        Outcome::Value(_) => first,
        Outcome::Veto(reason) => keep_first(first, reason.clone()),
    }
}

/// The next operand.
fn junction_add(j: Junction, absorbing: bool, a: &Analysis) -> Junction {
    let absorbed = is_boolean(&a.outcome, absorbing);
    let settled = is_settled(a);
    Junction {
        absorbed: j.absorbed || absorbed,
        settled: j.settled || (absorbed && settled),
        veto: junction_veto(j.veto, &a.outcome),
        open: union(&j.open, &a.open),
    }
}

fn junction_all(absorbing: bool, entries: &[Entry], reads: &[Read]) -> Junction {
    let mut all = junction();
    let mut i = 0;
    while i < reads.len() {
        all = junction_add(all, absorbing, &entries[reads[i].entry].analysis);
        i += 1;
    }
    all
}

/// 7.5: the outcome of a junction.
fn junction_outcome(absorbing: bool, absorbed: bool, veto: Option<Reason>) -> Outcome {
    if absorbed {
        boolean(absorbing)
    } else {
        match veto {
            Some(reason) => Outcome::Veto(reason),
            None => boolean(!absorbing),
        }
    }
}

/// 10.2: `junction` of the operands read.
pub fn junction_analysis(absorbing: bool, entries: &[Entry], reads: &[Read]) -> Analysis {
    let all = junction_all(absorbing, entries, reads);
    let outcome = junction_outcome(absorbing, all.absorbed, all.veto);
    if all.settled {
        analysis(outcome, Vec::new(), Vec::new())
    } else {
        let asked = all.open.clone();
        analysis(outcome, all.open, asked)
    }
}

/// 10.2: `probe`.
pub fn probe(a: &Analysis) -> Analysis {
    Analysis {
        outcome: boolean(!is_value(&a.outcome)),
        open: a.open.clone(),
        asked: Vec::new(),
    }
}

/// 7.6: the outcome of a branch.
fn branch_outcome(c: &Analysis, b: &Analysis, d: &Analysis) -> Outcome {
    match &c.outcome {
        Outcome::Value(Value::Item(Item::Boolean(true))) => b.outcome.clone(),
        Outcome::Value(_) => d.outcome.clone(),
        Outcome::Veto(reason) => Outcome::Veto(reason.clone()),
    }
}

/// The asked keys of a branch whose condition is not settled. A term that cannot yield has no
/// asked keys.
fn branch_asked(c: &Analysis, b: &Analysis, d: &Analysis) -> Vec<Place> {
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

/// 10.2: `dependent` of an analysis whose outcome is a value, and what is computed from it.
pub fn dependent(a: &Analysis, b: &Analysis) -> Analysis {
    analysis(
        b.outcome.clone(),
        union(&a.open, &b.open),
        union(&a.open, &b.asked),
    )
}

/// 7.8 and 10.3: a check of a refinement. A condition that is false is the veto.
fn check(a: &Analysis, reason: &Reason) -> Analysis {
    if is_boolean(&a.outcome, false) {
        Analysis {
            outcome: Outcome::Veto(reason.clone()),
            open: a.open.clone(),
            asked: a.open.clone(),
        }
    } else {
        a.clone()
    }
}

/// The reason of a predicate that is false (7.8): of the value a request gives the place, or of
/// another.
fn refusal(place: Place, provided: bool, message: usize) -> Reason {
    if provided {
        Reason::InvalidData(place, message)
    } else {
        Reason::Computation(Message::Program(message))
    }
}

/// The checks of the predicates that are read.
pub fn check_all(
    entries: &[Entry],
    reads: &[Read],
    predicates: &[Predicate],
    place: Place,
    provided: bool,
) -> Strict {
    let mut all = strict();
    let mut i = 0;
    while i < reads.len() {
        let reason = refusal(place, provided, predicates[i].message);
        all = strict_add(all, &check(&entries[reads[i].entry].analysis, &reason));
        i += 1;
    }
    all
}
