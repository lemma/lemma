//! The combinators of outcomes (`CORE.md` 7.4, 10.2).

use crate::evaluation::answer::Entry;
use crate::evaluation::key_sets::{set_of, with_set};
use crate::evaluation::outcomes::{boolean, waits};
use crate::evaluation::values::{Item, Lack, Message, Need, Outcome, Place, Value};
use crate::ir::program::Predicate;

pub fn is_veto(outcome: &Outcome) -> bool {
    match outcome {
        Outcome::Value(_) => false,
        Outcome::Veto(_) => true,
        Outcome::Waits(_) => false,
    }
}

pub fn is_boolean(outcome: &Outcome, b: bool) -> bool {
    match outcome {
        Outcome::Value(Value::Item(Item::Boolean(c))) => *c == b,
        _ => false,
    }
}

fn keep_first(first: Option<Message>, message: Message) -> Option<Message> {
    match first {
        None => Some(message),
        Some(earlier) => Some(earlier),
    }
}

/// The operands of a strict operator so far.
pub struct Strict {
    /// The first veto.
    pub veto: Option<Message>,
    /// What the operands that wait, wait for, as ascending runs: none when no operand waits.
    pub runs: Vec<Vec<Need>>,
    pub values: Vec<Value>,
}

pub fn strict() -> Strict {
    Strict {
        veto: None,
        runs: Vec::new(),
        values: Vec::new(),
    }
}

/// The next operand.
pub fn strict_add(mut s: Strict, outcome: &Outcome) -> Strict {
    match outcome {
        Outcome::Value(value) => {
            s.values.push(value.clone());
            s
        }
        Outcome::Veto(message) => {
            s.veto = keep_first(s.veto, *message);
            s
        }
        Outcome::Waits(needs) => {
            s.runs = with_set(s.runs, needs);
            s
        }
    }
}

/// The operands read by a strict operator.
pub fn strict_all(entries: &[Entry], reads: &[usize]) -> Strict {
    let mut all = strict();
    let mut i = 0;
    while i < reads.len() {
        all = strict_add(all, &entries[reads[i]].outcome);
        i += 1;
    }
    all
}

/// The operands of a junction so far (7.5).
pub struct Junction {
    /// Some operand is the absorbing value.
    pub absorbed: bool,
    /// What the operands that wait, wait for, as ascending runs: none when no operand waits.
    pub runs: Vec<Vec<Need>>,
    /// The first veto.
    pub veto: Option<Message>,
}

fn junction() -> Junction {
    Junction {
        absorbed: false,
        runs: Vec::new(),
        veto: None,
    }
}

/// The next operand.
fn junction_add(mut j: Junction, absorbing: bool, outcome: &Outcome) -> Junction {
    match outcome {
        Outcome::Value(_) => {
            let absorbed = is_boolean(outcome, absorbing);
            j.absorbed = j.absorbed || absorbed;
            j
        }
        Outcome::Veto(message) => {
            j.veto = keep_first(j.veto, *message);
            j
        }
        Outcome::Waits(needs) => {
            j.runs = with_set(j.runs, needs);
            j
        }
    }
}

fn junction_all(absorbing: bool, entries: &[Entry], reads: &[usize]) -> Junction {
    let mut all = junction();
    let mut i = 0;
    while i < reads.len() {
        all = junction_add(all, absorbing, &entries[reads[i]].outcome);
        i += 1;
    }
    all
}

/// 7.5: what no operand absorbs, and none waits.
fn junction_outcome(absorbing: bool, veto: Option<Message>) -> Outcome {
    match veto {
        Some(message) => Outcome::Veto(message),
        None => boolean(!absorbing),
    }
}

/// 7.5, 10.2: `junction` of the operands read.
pub fn junction_of(absorbing: bool, entries: &[Entry], reads: &[usize]) -> Outcome {
    let all = junction_all(absorbing, entries, reads);
    if all.absorbed {
        boolean(absorbing)
    } else if all.runs.is_empty() {
        junction_outcome(absorbing, all.veto)
    } else {
        Outcome::Waits(set_of(all.runs))
    }
}

/// 7.7, 10.2: `probe`.
pub fn probe(outcome: &Outcome) -> Outcome {
    match outcome {
        Outcome::Value(_) => boolean(false),
        Outcome::Veto(_) => boolean(true),
        Outcome::Waits(needs) => Outcome::Waits(needs.clone()),
    }
}

/// 7.8: a check of a refinement, from the outcome of its condition.
fn check(outcome: &Outcome, refusal: Outcome) -> Outcome {
    if is_boolean(outcome, false) {
        refusal
    } else {
        outcome.clone()
    }
}

/// 7.8: a predicate that is false, of the value a request gives the place, or of another.
fn refusal(place: Place, provided: bool, message: usize) -> Outcome {
    if provided {
        waits(place, Lack::Refused(message))
    } else {
        Outcome::Veto(Message::Program(message))
    }
}

/// The checks of the predicates that are read.
pub fn check_all(
    entries: &[Entry],
    reads: &[usize],
    predicates: &[Predicate],
    place: Place,
    provided: bool,
) -> Strict {
    let mut all = strict();
    let mut i = 0;
    while i < reads.len() {
        let refused = refusal(place, provided, predicates[i].message);
        all = strict_add(all, &check(&entries[reads[i]].outcome, refused));
        i += 1;
    }
    all
}
