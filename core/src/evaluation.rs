//! Evaluation (`CORE.md` 7 and 10).
//!
//! The rule of a place reads other places, one after another. When a place it reads has no
//! entry yet, the rule is suspended, and goes on where it was when that place has its entry.

use crate::analyses::{
    analysis, branch, fixed, is_hard, is_settled, settled, strict, strict_add, unprovided, Strict,
};
use crate::answers::{Analysis, Answer, Entry, Key, Message, Outcome, Place, Read, Reason, Value};
use crate::planning::Plan;
use crate::programs::{Branch, Given, Operator, Request, Term, VetoKind};

/// The entries so far.
struct Table {
    entries: Vec<Entry>,
    /// The entry of every place, when it has one.
    slots: Vec<Option<usize>>,
}

fn find(table: &Table, place: Place) -> Option<usize> {
    table.slots[place.term]
}

fn with_read(mut reads: Vec<Read>, entry: usize, demanded: bool) -> Vec<Read> {
    reads.push(Read { entry, demanded });
    reads
}

/// An analysis and the reads it is from.
struct Conclusion {
    analysis: Analysis,
    reads: Vec<Read>,
}

/// The operands of a strict operator so far (7.4).
struct Operands {
    strict: Strict,
    reads: Vec<Read>,
    /// Evaluation demands the next operand.
    demanded: bool,
}

/// A branch whose condition is not settled: the entries of the condition and the body.
#[derive(Clone, Copy)]
struct Unsettled {
    condition: usize,
    body: usize,
}

/// The branches of a choice so far (7.6).
struct Choosing {
    /// The number of branches read, from the last.
    branches: usize,
    unsettled: Vec<Unsettled>,
    reads: Vec<Read>,
    /// Evaluation gets to the next branch.
    demanded: bool,
    /// What the scan ends in, once it has.
    end: Option<Analysis>,
}

/// How far the rule of a place is.
enum State {
    Start,
    Strict(Operands),
    Choice(Choosing),
}

/// What a rule does next: it needs a place, or it ends.
enum Step {
    Need(Place, State),
    Done(Conclusion),
}

fn alone(analysis: Analysis) -> Step {
    Step::Done(Conclusion {
        analysis,
        reads: Vec::new(),
    })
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

fn no_operands() -> Operands {
    Operands {
        strict: strict(),
        reads: Vec::new(),
        demanded: true,
    }
}

fn add_operand(table: &Table, entry: usize, operands: Operands) -> Operands {
    let a = &table.entries[entry].analysis;
    let hard = is_hard(a);
    Operands {
        strict: strict_add(operands.strict, a),
        reads: with_read(operands.reads, entry, operands.demanded),
        demanded: operands.demanded && !hard,
    }
}

/// The next operand to read, up to the first settled definitive one.
fn has_operand(terms: &[usize], operands: &Operands) -> bool {
    operands.reads.len() < terms.len() && !operands.strict.definitive
}

/// 10.2: the outcome and the asked keys of a strict operator.
fn strict_outcome(
    hard: Option<Reason>,
    missing: bool,
    keys: Vec<Key>,
    operator: Operator,
    values: &[Value],
) -> Outcome {
    match hard {
        Some(reason) => Outcome::Veto(reason),
        None => {
            if missing {
                Outcome::Veto(Reason::Missing(keys))
            } else {
                apply(operator, values)
            }
        }
    }
}

fn strict_asked(definitive: bool, asked: Vec<Key>) -> Vec<Key> {
    if definitive {
        Vec::new()
    } else {
        asked
    }
}

fn strict_analysis(s: Strict, operator: Operator) -> Analysis {
    let outcome = strict_outcome(s.hard, s.missing, s.keys, operator, &s.values);
    analysis(outcome, s.open, strict_asked(s.definitive, s.asked))
}

/// The operands read, and the place read next when it has no entry.
struct Walk {
    operands: Operands,
    need: Option<Place>,
}

fn read_operand(table: &Table, place: Place, operands: Operands) -> Walk {
    match find(table, place) {
        None => Walk {
            operands,
            need: Some(place),
        },
        Some(entry) => Walk {
            operands: add_operand(table, entry, operands),
            need: None,
        },
    }
}

fn read_operands(table: &Table, frame: usize, terms: &[usize], operands: Operands) -> Walk {
    let mut walk = Walk {
        operands,
        need: None,
    };
    while walk.need.is_none() && has_operand(terms, &walk.operands) {
        let place = Place {
            frame,
            term: terms[walk.operands.reads.len()],
        };
        walk = read_operand(table, place, walk.operands);
    }
    walk
}

/// 7.11, 10.3: a primitive.
fn primitive(
    table: &Table,
    frame: usize,
    operator: Operator,
    terms: &[usize],
    operands: Operands,
) -> Step {
    let walk = read_operands(table, frame, terms, operands);
    match walk.need {
        Some(place) => Step::Need(place, State::Strict(walk.operands)),
        None => Step::Done(Conclusion {
            analysis: strict_analysis(walk.operands.strict, operator),
            reads: walk.operands.reads,
        }),
    }
}

fn no_branches() -> Choosing {
    Choosing {
        branches: 0,
        unsettled: Vec::new(),
        reads: Vec::new(),
        demanded: true,
        end: None,
    }
}

/// The branch at a position, counted from the last.
fn branch_at(branches: &[Branch], j: usize) -> Branch {
    branches[branches.len() - 1 - j]
}

fn is_boolean(outcome: &Outcome, b: bool) -> bool {
    match outcome {
        Outcome::Value(Value::Boolean(c)) => *c == b,
        Outcome::Veto(_) => false,
    }
}

/// The branches read, and the place read next when it has no entry.
struct Scanning {
    choosing: Choosing,
    need: Option<Place>,
}

fn scanned(choosing: Choosing) -> Scanning {
    Scanning {
        choosing,
        need: None,
    }
}

/// A branch whose condition is settled and true.
fn choose_body(table: &Table, condition: usize, body: Place, choosing: Choosing) -> Scanning {
    match find(table, body) {
        None => Scanning {
            choosing,
            need: Some(body),
        },
        Some(entry) => {
            let reads = with_read(choosing.reads, condition, choosing.demanded);
            scanned(Choosing {
                branches: choosing.branches + 1,
                unsettled: choosing.unsettled,
                reads: with_read(reads, entry, choosing.demanded),
                demanded: choosing.demanded,
                end: Some(table.entries[entry].analysis.clone()),
            })
        }
    }
}

/// A branch whose condition is settled, and not true.
fn choose_past(condition: usize, end: Option<Analysis>, choosing: Choosing) -> Scanning {
    scanned(Choosing {
        branches: choosing.branches + 1,
        unsettled: choosing.unsettled,
        reads: with_read(choosing.reads, condition, choosing.demanded),
        demanded: choosing.demanded,
        end,
    })
}

fn with_unsettled(mut all: Vec<Unsettled>, condition: usize, body: usize) -> Vec<Unsettled> {
    all.push(Unsettled { condition, body });
    all
}

/// A branch whose condition is not settled.
fn choose_unsettled(table: &Table, condition: usize, body: Place, choosing: Choosing) -> Scanning {
    match find(table, body) {
        None => Scanning {
            choosing,
            need: Some(body),
        },
        Some(entry) => {
            let outcome = &table.entries[condition].analysis.outcome;
            let yes = is_boolean(outcome, true);
            let no = is_boolean(outcome, false);
            let reads = with_read(choosing.reads, condition, choosing.demanded);
            scanned(Choosing {
                branches: choosing.branches + 1,
                unsettled: with_unsettled(choosing.unsettled, condition, entry),
                reads: with_read(reads, entry, choosing.demanded && yes),
                demanded: choosing.demanded && no,
                end: None,
            })
        }
    }
}

fn choose_settled(table: &Table, condition: usize, body: Place, choosing: Choosing) -> Scanning {
    match &table.entries[condition].analysis.outcome {
        Outcome::Value(Value::Boolean(true)) => choose_body(table, condition, body, choosing),
        Outcome::Value(Value::Boolean(false)) => choose_past(condition, None, choosing),
        Outcome::Veto(reason) => choose_past(condition, Some(fixed(reason.clone())), choosing),
    }
}

fn choose_branch(table: &Table, condition: Place, body: Place, choosing: Choosing) -> Scanning {
    match find(table, condition) {
        None => Scanning {
            choosing,
            need: Some(condition),
        },
        Some(entry) => {
            if is_settled(&table.entries[entry].analysis) {
                choose_settled(table, entry, body, choosing)
            } else {
                choose_unsettled(table, entry, body, choosing)
            }
        }
    }
}

/// The default, which is read after the first branch as a last branch is.
fn choose_default(table: &Table, default: Place, choosing: Choosing) -> Scanning {
    match find(table, default) {
        None => Scanning {
            choosing,
            need: Some(default),
        },
        Some(entry) => scanned(Choosing {
            branches: choosing.branches,
            unsettled: choosing.unsettled,
            reads: with_read(choosing.reads, entry, choosing.demanded),
            demanded: choosing.demanded,
            end: Some(table.entries[entry].analysis.clone()),
        }),
    }
}

fn choose_next(
    table: &Table,
    frame: usize,
    default: usize,
    branches: &[Branch],
    choosing: Choosing,
) -> Scanning {
    if choosing.branches < branches.len() {
        let b = branch_at(branches, choosing.branches);
        let condition = Place {
            frame,
            term: b.condition,
        };
        let body = Place {
            frame,
            term: b.body,
        };
        choose_branch(table, condition, body, choosing)
    } else {
        let place = Place {
            frame,
            term: default,
        };
        choose_default(table, place, choosing)
    }
}

fn read_branches(
    table: &Table,
    frame: usize,
    default: usize,
    branches: &[Branch],
    choosing: Choosing,
) -> Scanning {
    let mut scanning = scanned(choosing);
    while scanning.need.is_none() && scanning.choosing.end.is_none() {
        scanning = choose_next(table, frame, default, branches, scanning.choosing);
    }
    scanning
}

/// 10.2: the branches that are not settled, from the innermost out.
fn fold_branches(table: &Table, unsettled: &[Unsettled], end: Analysis) -> Analysis {
    let mut result = end;
    let mut j = unsettled.len();
    while j > 0 {
        j -= 1;
        let u = unsettled[j];
        result = branch(
            &table.entries[u.condition].analysis,
            &table.entries[u.body].analysis,
            &result,
        );
    }
    result
}

/// 7.6, 10.3: a choice.
fn choose(
    table: &Table,
    frame: usize,
    default: usize,
    branches: &[Branch],
    choosing: Choosing,
) -> Step {
    let scanning = read_branches(table, frame, default, branches, choosing);
    match scanning.need {
        Some(place) => Step::Need(place, State::Choice(scanning.choosing)),
        None => match scanning.choosing.end {
            Some(end) => Step::Done(Conclusion {
                analysis: fold_branches(table, &scanning.choosing.unsettled, end),
                reads: scanning.choosing.reads,
            }),
            None => panic!("BUG: a choice ends without an end"),
        },
    }
}

/// 7.7: a veto term.
fn veto(kind: VetoKind, message: usize) -> Analysis {
    match kind {
        VetoKind::User => fixed(Reason::User(message)),
        VetoKind::Computation => fixed(Reason::Computation(Message::Program(message))),
    }
}

/// The rule of a place (7, 10.3), from where it is.
fn step(request: &Request, table: &Table, term: &Term, frame: usize, state: State) -> Step {
    match term {
        Term::Boolean(b) => alone(settled(Value::Boolean(*b))),
        Term::Parameter(x) => alone(parameter(request, frame, *x)),
        Term::Primitive(operator, terms) => match state {
            State::Start => primitive(table, frame, *operator, terms, no_operands()),
            State::Strict(operands) => primitive(table, frame, *operator, terms, operands),
            State::Choice(_) => panic!("BUG: the state of a primitive is of a choice"),
        },
        Term::Choose(default, branches) => match state {
            State::Start => choose(table, frame, *default, branches, no_branches()),
            State::Choice(choosing) => choose(table, frame, *default, branches, choosing),
            State::Strict(_) => panic!("BUG: the state of a choice is of a strict operator"),
        },
        Term::Veto(kind, message) => alone(veto(*kind, *message)),
    }
}

/// A place being evaluated.
struct Task {
    place: Place,
    state: State,
}

fn start(place: Place) -> Task {
    Task {
        place,
        state: State::Start,
    }
}

struct Machine {
    table: Table,
    /// The suspended places are the first `depth` of these.
    suspended: Vec<Task>,
    depth: usize,
    current: Task,
    running: bool,
}

fn suspend(mut suspended: Vec<Task>, depth: usize, task: Task) -> Vec<Task> {
    if depth < suspended.len() {
        suspended[depth] = task;
    } else {
        suspended.push(task);
    }
    suspended
}

fn end(mut table: Table, place: Place, conclusion: Conclusion) -> Table {
    table.slots[place.term] = Some(table.entries.len());
    table.entries.push(Entry {
        place,
        analysis: conclusion.analysis,
        reads: conclusion.reads,
    });
    table
}

/// Suspends the current place and starts the next. The bound of the plan is the fuel.
fn descend(bound: usize, machine: Machine, task: Task, place: Place) -> Machine {
    if machine.table.entries.len() + machine.depth + 1 >= bound {
        panic!("BUG: evaluation is beyond the bound of the plan");
    }
    Machine {
        table: machine.table,
        suspended: suspend(machine.suspended, machine.depth, task),
        depth: machine.depth + 1,
        current: start(place),
        running: true,
    }
}

/// Ends the current place and goes on with the last one suspended.
fn ascend(mut machine: Machine, place: Place, conclusion: Conclusion) -> Machine {
    machine.table = end(machine.table, place, conclusion);
    if machine.depth == 0 {
        machine.running = false;
    } else {
        machine.depth -= 1;
        machine.current = core::mem::replace(&mut machine.suspended[machine.depth], start(place));
    }
    machine
}

fn advance(plan: &Plan, request: &Request, machine: Machine) -> Machine {
    let place = machine.current.place;
    let term = &plan.program.terms[place.term];
    let idle = start(place);
    let Machine {
        table,
        suspended,
        depth,
        current,
        running,
    } = machine;
    let next = step(request, &table, term, place.frame, current.state);
    let machine = Machine {
        table,
        suspended,
        depth,
        current: idle,
        running,
    };
    match next {
        Step::Need(needed, state) => descend(plan.bound, machine, Task { place, state }, needed),
        Step::Done(conclusion) => ascend(machine, place, conclusion),
    }
}

/// Evaluates a place that has no entry.
fn run(plan: &Plan, request: &Request, table: Table, place: Place) -> Table {
    let mut machine = Machine {
        table,
        suspended: Vec::new(),
        depth: 0,
        current: start(place),
        running: true,
    };
    while machine.running {
        machine = advance(plan, request, machine);
    }
    machine.table
}

/// A table with an entry of a place.
struct Evaluated {
    table: Table,
    entry: usize,
}

fn evaluate(plan: &Plan, request: &Request, table: Table, place: Place) -> Evaluated {
    match find(&table, place) {
        Some(entry) => Evaluated { table, entry },
        None => {
            let table = run(plan, request, table, place);
            Evaluated {
                entry: table.entries.len() - 1,
                table,
            }
        }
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

fn with_outlet(mut outlets: Vec<usize>, entry: usize) -> Vec<usize> {
    outlets.push(entry);
    outlets
}

/// An answer in the making.
struct Answering {
    table: Table,
    outlets: Vec<usize>,
}

fn answer_outlet(plan: &Plan, request: &Request, i: usize, answering: Answering) -> Answering {
    let place = Place {
        frame: 0,
        term: plan.program.outlets[i].body,
    };
    let evaluated = evaluate(plan, request, answering.table, place);
    Answering {
        table: evaluated.table,
        outlets: with_outlet(answering.outlets, evaluated.entry),
    }
}

/// The answer for the root places (7.1).
pub fn eval(plan: &Plan, request: &Request) -> Answer {
    let mut answering = Answering {
        table: Table {
            entries: Vec::new(),
            slots: empty_slots(plan.program.terms.len()),
        },
        outlets: Vec::new(),
    };
    let mut i = 0;
    while i < plan.program.outlets.len() {
        answering = answer_outlet(plan, request, i, answering);
        i += 1;
    }
    Answer {
        entries: answering.table.entries,
        outlets: answering.outlets,
    }
}
