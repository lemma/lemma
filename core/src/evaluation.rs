//! Evaluation (`CORE.md` 7 and 10).
//!
//! The rule of a place reads other places, one after another. When a place it reads has no
//! entry yet, the rule is suspended, and goes on where it was when that place has its entry.

use crate::analyses::{
    analysis, branch, fixed, is_boolean, is_settled, is_untrue, junction_analysis, probe, settled,
    strict_all, unprovided, Strict,
};
use crate::answers::{Analysis, Answer, Entry, Key, Message, Outcome, Place, Read, Reason, Value};
use crate::planning::Plan;
use crate::primitives::apply;
use crate::programs::{Branch, Given, Operator, Request, Term, VetoKind};
use crate::tables::{find, with_read, Conclusion, Table};
use crate::walks::{no_operands, walk_operands, Mode, Walk};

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
    Walk(Walk),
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
fn given(g: &Given) -> Value {
    match g {
        Given::Boolean(b) => Value::Boolean(*b),
        Given::Number(q) => Value::Number(q.clone()),
        Given::Ratio(q) => Value::Ratio(q.clone()),
    }
}

/// 7.8 and 10.3: an open parameter without a default term.
fn parameter(request: &Request, frame: usize, x: usize) -> Analysis {
    match &request.values[x] {
        Some(g) => settled(given(g)),
        None => unprovided(Key {
            frame,
            parameter: x,
        }),
    }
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

/// What a walk over the operands of a term concludes.
fn conclude(table: &Table, term: &Term, reads: &[Read]) -> Analysis {
    match term {
        Term::Primitive(operator, _) => {
            strict_analysis(strict_all(&table.entries, reads), *operator)
        }
        Term::Junction(absorbing, _) => junction_analysis(*absorbing, &table.entries, reads),
        _ => panic!("BUG: the term has no walk"),
    }
}

/// 7.4, 7.5, 10.3: a primitive or a junction.
fn operands(
    table: &Table,
    term: &Term,
    mode: Mode,
    frame: usize,
    terms: &[usize],
    walk: Walk,
) -> Step {
    let walked = walk_operands(table, mode, frame, terms, walk);
    match walked.need {
        Some(place) => Step::Need(place, State::Walk(walked.walk)),
        None => Step::Done(Conclusion {
            analysis: conclude(table, term, &walked.walk.reads),
            reads: walked.walk.reads,
        }),
    }
}

/// The walk a rule is in.
fn walk_of(state: State) -> Walk {
    match state {
        State::Start => no_operands(),
        State::Walk(walk) => walk,
        State::Choice(_) => panic!("BUG: the state of a walk is of a choice"),
    }
}

/// The choice a rule is in.
fn choice_of(state: State) -> Choosing {
    match state {
        State::Start => no_branches(),
        State::Choice(choosing) => choosing,
        State::Walk(_) => panic!("BUG: the state of a choice is of a walk"),
    }
}

/// 7.7, 10.3: a veto probe.
fn probing(table: &Table, place: Place) -> Step {
    match find(table, place) {
        None => Step::Need(place, State::Start),
        Some(entry) => Step::Done(Conclusion {
            analysis: probe(&table.entries[entry].analysis),
            reads: with_read(Vec::new(), entry, true),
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
            let no = is_untrue(outcome);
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
        Outcome::Value(_) => choose_past(condition, None, choosing),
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
        Term::Number(q) => alone(settled(Value::Number(q.clone()))),
        Term::Ratio(q) => alone(settled(Value::Ratio(q.clone()))),
        Term::Parameter(x) => alone(parameter(request, frame, *x)),
        Term::Primitive(_, terms) => {
            operands(table, term, Mode::Strict, frame, terms, walk_of(state))
        }
        Term::Junction(absorbing, terms) => {
            let mode = Mode::Junction(*absorbing);
            operands(table, term, mode, frame, terms, walk_of(state))
        }
        Term::Choose(default, branches) => {
            choose(table, frame, *default, branches, choice_of(state))
        }
        Term::Probe(e) => probing(table, Place { frame, term: *e }),
        Term::Veto(kind, message, _) => alone(veto(*kind, *message)),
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
