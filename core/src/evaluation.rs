//! Evaluation (`CORE.md` 7 and 10).
//!
//! A stack holds the places being evaluated. `scan` finds the next place a rule reads that
//! has no entry yet; when there is none, `conclude` gives the entry.

use crate::analyses::{
    analysis, branch, fixed, is_definitive, is_hard, is_settled, settled, strict, strict_add,
    unprovided, Strict,
};
use crate::answers::{Analysis, Answer, Entry, Key, Message, Outcome, Place, Read, Reason, Value};
use crate::planning::Plan;
use crate::programs::{Branch, Given, Operator, Request, Term, VetoKind};

/// A place being evaluated, and how many operands or branches are read already.
#[derive(Clone, Copy)]
struct Task {
    place: Place,
    cursor: usize,
}

struct Machine {
    entries: Vec<Entry>,
    /// The entry of every place, when it has one.
    slots: Vec<Option<usize>>,
    /// The places being evaluated are the first `depth` of these.
    stack: Vec<Task>,
    depth: usize,
}

/// What the rule of a place reads next.
#[derive(Clone, Copy)]
enum Scan {
    Need(Place, usize),
    Complete,
}

fn find(slots: &[Option<usize>], place: Place) -> Option<usize> {
    slots[place.term]
}

/// The entry of a place that has one.
fn entry_of(slots: &[Option<usize>], place: Place) -> usize {
    match find(slots, place) {
        Some(entry) => entry,
        None => panic!("BUG: a place is read before it is evaluated"),
    }
}

/// How a scan goes on after one operand or branch.
#[derive(Clone, Copy)]
enum Next {
    Need(Place),
    Continue,
    Stop,
}

fn scan_operand(machine: &Machine, place: Place) -> Next {
    match find(&machine.slots, place) {
        None => Next::Need(place),
        Some(entry) => {
            if is_definitive(&machine.entries[entry].analysis) {
                Next::Stop
            } else {
                Next::Continue
            }
        }
    }
}

fn scan_operands(machine: &Machine, frame: usize, operands: &[usize], cursor: usize) -> Scan {
    let mut next = Next::Continue;
    let mut j = cursor;
    while j < operands.len() && matches_continue(next) {
        next = scan_operand(
            machine,
            Place {
                frame,
                term: operands[j],
            },
        );
        if matches_continue(next) {
            j += 1;
        }
    }
    match next {
        Next::Need(place) => Scan::Need(place, j),
        Next::Continue => Scan::Complete,
        Next::Stop => Scan::Complete,
    }
}

fn matches_continue(next: Next) -> bool {
    match next {
        Next::Continue => true,
        Next::Need(_) => false,
        Next::Stop => false,
    }
}

fn need_body(machine: &Machine, body: Place, then: Next) -> Next {
    match find(&machine.slots, body) {
        None => Next::Need(body),
        Some(_) => then,
    }
}

fn scan_branch(machine: &Machine, condition: Place, body: Place) -> Next {
    match find(&machine.slots, condition) {
        None => Next::Need(condition),
        Some(entry) => {
            let c = &machine.entries[entry].analysis;
            if is_settled(c) {
                match &c.outcome {
                    Outcome::Value(Value::Boolean(true)) => need_body(machine, body, Next::Stop),
                    Outcome::Value(Value::Boolean(false)) => Next::Continue,
                    Outcome::Veto(_) => Next::Stop,
                }
            } else {
                need_body(machine, body, Next::Continue)
            }
        }
    }
}

/// The branch at a position, counted from the last.
fn branch_at(branches: &[Branch], j: usize) -> Branch {
    branches[branches.len() - 1 - j]
}

fn scan_choose(
    machine: &Machine,
    frame: usize,
    default: usize,
    branches: &[Branch],
    cursor: usize,
) -> Scan {
    let mut next = Next::Continue;
    let mut j = cursor;
    while j < branches.len() && matches_continue(next) {
        let b = branch_at(branches, j);
        next = scan_branch(
            machine,
            Place {
                frame,
                term: b.condition,
            },
            Place {
                frame,
                term: b.body,
            },
        );
        if matches_continue(next) {
            j += 1;
        }
    }
    match next {
        Next::Need(place) => Scan::Need(place, j),
        Next::Stop => Scan::Complete,
        Next::Continue => {
            let place = Place {
                frame,
                term: default,
            };
            match find(&machine.slots, place) {
                None => Scan::Need(place, j),
                Some(_) => Scan::Complete,
            }
        }
    }
}

/// The next place that the rule of a place reads and that has no entry.
fn scan(machine: &Machine, term: &Term, task: Task) -> Scan {
    match term {
        Term::Boolean(_) => Scan::Complete,
        Term::Parameter(_) => Scan::Complete,
        Term::Primitive(_, operands) => {
            scan_operands(machine, task.place.frame, operands, task.cursor)
        }
        Term::Choose(default, branches) => {
            scan_choose(machine, task.place.frame, *default, branches, task.cursor)
        }
        Term::Veto(_, _) => Scan::Complete,
    }
}

/// 7.8: a request value.
fn given(g: Given) -> Value {
    match g {
        Given::Boolean(b) => Value::Boolean(b),
    }
}

/// 7.8 and 10.3: an open parameter without a default term.
fn parameter(request: &Request, frame: usize, x: usize) -> Analysis {
    match request.values[x] {
        Some(g) => settled(given(g)),
        None => unprovided(Key {
            frame,
            parameter: x,
        }),
    }
}

/// 8: a primitive applied to values.
fn apply(operator: Operator, values: &[Value]) -> Outcome {
    match operator {
        Operator::Not => match values[0] {
            Value::Boolean(b) => Outcome::Value(Value::Boolean(!b)),
        },
    }
}

/// An analysis and the reads it is from.
struct Conclusion {
    analysis: Analysis,
    reads: Vec<Read>,
}

/// The operands of a strict operator.
struct Operands {
    strict: Strict,
    reads: Vec<Read>,
    /// Evaluation demands the next operand.
    demanded: bool,
}

fn add_operand(machine: &Machine, place: Place, mut operands: Operands) -> Operands {
    let entry = entry_of(&machine.slots, place);
    let a = &machine.entries[entry].analysis;
    operands.reads.push(Read {
        entry,
        demanded: operands.demanded,
    });
    if is_hard(a) {
        operands.demanded = false;
    }
    operands.strict = strict_add(operands.strict, a);
    operands
}

/// 7.4: reads the operands up to the first settled definitive one.
fn read_operands(machine: &Machine, frame: usize, terms: &[usize]) -> Operands {
    let mut operands = Operands {
        strict: strict(),
        reads: Vec::new(),
        demanded: true,
    };
    let mut j = 0;
    while j < terms.len() && !operands.strict.definitive {
        operands = add_operand(
            machine,
            Place {
                frame,
                term: terms[j],
            },
            operands,
        );
        j += 1;
    }
    operands
}

/// 10.2: the analysis of a strict operator with the outcome `f` gives its values, when it has
/// them.
fn strict_outcome(s: Strict, operator: Operator) -> Analysis {
    let asked = if s.definitive { Vec::new() } else { s.asked };
    let outcome = match s.hard {
        Some(reason) => Outcome::Veto(reason),
        None => {
            if s.missing {
                Outcome::Veto(Reason::Missing(s.keys))
            } else {
                apply(operator, &s.values)
            }
        }
    };
    analysis(outcome, s.open, asked)
}

/// 7.11, 10.3: a primitive.
fn conclude_primitive(
    machine: &Machine,
    frame: usize,
    operator: Operator,
    terms: &[usize],
) -> Conclusion {
    let operands = read_operands(machine, frame, terms);
    Conclusion {
        analysis: strict_outcome(operands.strict, operator),
        reads: operands.reads,
    }
}

/// A branch whose condition is not settled: the entries of the condition and the body.
#[derive(Clone, Copy)]
struct Unsettled {
    condition: usize,
    body: usize,
}

/// The branches of a choice so far.
struct Choosing {
    unsettled: Vec<Unsettled>,
    reads: Vec<Read>,
    /// Evaluation gets to the next branch.
    demanded: bool,
    /// What the scan ends in, once it has.
    end: Option<Analysis>,
}

fn read_entry(reads: &mut Vec<Read>, entry: usize, demanded: bool) {
    reads.push(Read { entry, demanded });
}

fn is_boolean(outcome: &Outcome, b: bool) -> bool {
    match outcome {
        Outcome::Value(Value::Boolean(c)) => *c == b,
        Outcome::Veto(_) => false,
    }
}

fn choose_settled(
    machine: &Machine,
    c: &Analysis,
    body: Place,
    mut choosing: Choosing,
) -> Choosing {
    match &c.outcome {
        Outcome::Value(Value::Boolean(true)) => {
            let entry = entry_of(&machine.slots, body);
            read_entry(&mut choosing.reads, entry, choosing.demanded);
            choosing.end = Some(machine.entries[entry].analysis.clone());
        }
        Outcome::Value(Value::Boolean(false)) => {}
        Outcome::Veto(reason) => choosing.end = Some(fixed(reason.clone())),
    }
    choosing
}

fn choose_branch(
    machine: &Machine,
    condition: Place,
    body: Place,
    mut choosing: Choosing,
) -> Choosing {
    let entry = entry_of(&machine.slots, condition);
    let c = &machine.entries[entry].analysis;
    read_entry(&mut choosing.reads, entry, choosing.demanded);
    if is_settled(c) {
        choose_settled(machine, c, body, choosing)
    } else {
        let body_entry = entry_of(&machine.slots, body);
        let yes = choosing.demanded && is_boolean(&c.outcome, true);
        let no = choosing.demanded && is_boolean(&c.outcome, false);
        read_entry(&mut choosing.reads, body_entry, yes);
        choosing.demanded = no;
        choosing.unsettled.push(Unsettled {
            condition: entry,
            body: body_entry,
        });
        choosing
    }
}

fn read_branches(machine: &Machine, frame: usize, branches: &[Branch]) -> Choosing {
    let mut choosing = Choosing {
        unsettled: Vec::new(),
        reads: Vec::new(),
        demanded: true,
        end: None,
    };
    let mut j = 0;
    while j < branches.len() && choosing.end.is_none() {
        let b = branch_at(branches, j);
        choosing = choose_branch(
            machine,
            Place {
                frame,
                term: b.condition,
            },
            Place {
                frame,
                term: b.body,
            },
            choosing,
        );
        j += 1;
    }
    choosing
}

/// 10.2: the branches that are not settled, from the innermost out.
fn fold_branches(machine: &Machine, unsettled: &[Unsettled], end: Analysis) -> Analysis {
    let mut result = end;
    let mut j = unsettled.len();
    while j > 0 {
        j -= 1;
        let u = unsettled[j];
        result = branch(
            &machine.entries[u.condition].analysis,
            &machine.entries[u.body].analysis,
            &result,
        );
    }
    result
}

/// 7.6, 10.3: a choice.
fn conclude_choose(
    machine: &Machine,
    frame: usize,
    default: usize,
    branches: &[Branch],
) -> Conclusion {
    let choosing = read_branches(machine, frame, branches);
    let mut reads = choosing.reads;
    let end = match choosing.end {
        Some(end) => end,
        None => {
            let entry = entry_of(
                &machine.slots,
                Place {
                    frame,
                    term: default,
                },
            );
            read_entry(&mut reads, entry, choosing.demanded);
            machine.entries[entry].analysis.clone()
        }
    };
    Conclusion {
        analysis: fold_branches(machine, &choosing.unsettled, end),
        reads,
    }
}

fn alone(analysis: Analysis) -> Conclusion {
    Conclusion {
        analysis,
        reads: Vec::new(),
    }
}

/// 7.7: a veto term.
fn veto(kind: VetoKind, message: usize) -> Analysis {
    match kind {
        VetoKind::User => fixed(Reason::User(message)),
        VetoKind::Computation => fixed(Reason::Computation(Message::Program(message))),
    }
}

/// The rule of a place whose reads all have entries (7, 10.3).
fn conclude(machine: &Machine, request: &Request, term: &Term, place: Place) -> Conclusion {
    match term {
        Term::Boolean(b) => alone(settled(Value::Boolean(*b))),
        Term::Parameter(x) => alone(parameter(request, place.frame, *x)),
        Term::Primitive(operator, operands) => {
            conclude_primitive(machine, place.frame, *operator, operands)
        }
        Term::Choose(default, branches) => {
            conclude_choose(machine, place.frame, *default, branches)
        }
        Term::Veto(kind, message) => alone(veto(*kind, *message)),
    }
}

/// Starts the evaluation of a place. The bound of the plan is the fuel.
fn begin(plan: &Plan, mut machine: Machine, place: Place) -> Machine {
    if machine.entries.len() + machine.depth >= plan.bound {
        panic!("BUG: evaluation is beyond the bound of the plan");
    }
    let task = Task { place, cursor: 0 };
    if machine.depth < machine.stack.len() {
        machine.stack[machine.depth] = task;
    } else {
        machine.stack.push(task);
    }
    machine.depth += 1;
    machine
}

/// Ends the evaluation of the last place begun.
fn finish(mut machine: Machine, place: Place, conclusion: Conclusion) -> Machine {
    machine.slots[place.term] = Some(machine.entries.len());
    machine.entries.push(Entry {
        place,
        analysis: conclusion.analysis,
        reads: conclusion.reads,
    });
    machine.depth -= 1;
    machine
}

/// Begins the next place, or ends the last.
fn advance(plan: &Plan, request: &Request, mut machine: Machine) -> Machine {
    let top = machine.depth - 1;
    let task = machine.stack[top];
    let term = &plan.program.terms[task.place.term];
    match scan(&machine, term, task) {
        Scan::Need(place, cursor) => {
            machine.stack[top] = Task {
                place: task.place,
                cursor,
            };
            begin(plan, machine, place)
        }
        Scan::Complete => {
            let conclusion = conclude(&machine, request, term, task.place);
            finish(machine, task.place, conclusion)
        }
    }
}

fn run(plan: &Plan, request: &Request, mut machine: Machine) -> Machine {
    while machine.depth > 0 {
        machine = advance(plan, request, machine);
    }
    machine
}

/// Evaluates a place that may have an entry already.
fn evaluate(plan: &Plan, request: &Request, machine: Machine, place: Place) -> Machine {
    match find(&machine.slots, place) {
        Some(_) => machine,
        None => run(plan, request, begin(plan, machine, place)),
    }
}

fn empty_slots(count: usize) -> Vec<Option<usize>> {
    let mut slots = Vec::new();
    let mut i = 0;
    while i < count {
        slots.push(None);
        i += 1;
    }
    slots
}

/// The answer and the machine it is made with.
struct Answering {
    machine: Machine,
    outlets: Vec<usize>,
}

fn answer_outlet(plan: &Plan, request: &Request, body: usize, answering: Answering) -> Answering {
    let place = Place {
        frame: 0,
        term: body,
    };
    let machine = evaluate(plan, request, answering.machine, place);
    let mut outlets = answering.outlets;
    outlets.push(entry_of(&machine.slots, place));
    Answering { machine, outlets }
}

/// The answer for the root places (7.1).
pub fn eval(plan: &Plan, request: &Request) -> Answer {
    let mut answering = Answering {
        machine: Machine {
            entries: Vec::new(),
            slots: empty_slots(plan.program.terms.len()),
            stack: Vec::new(),
            depth: 0,
        },
        outlets: Vec::new(),
    };
    let mut i = 0;
    while i < plan.program.outlets.len() {
        answering = answer_outlet(plan, request, plan.program.outlets[i].body, answering);
        i += 1;
    }
    Answer {
        entries: answering.machine.entries,
        outlets: answering.outlets,
    }
}
