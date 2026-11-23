//! Evaluation (`CORE.md` 7 and 10).
//!
//! The rule of a place reads other places, one after another. When a place it reads has no
//! entry yet, the rule is suspended, and goes on where it was when that place has its entry.

use crate::analyses::{
    analysis, check_all, dependent, fixed, junction_analysis, probe, settled, strict_all,
    unprovided, Strict,
};
use crate::answers::{
    Analysis, Answer, Binding, Entry, Frame, Message, Origin, Outcome, Place, Read, Reason, Value,
};
use crate::checking::{definition_of, field_term, find_argument, find_field};
use crate::choices::{fold_branches, no_branches, read_branches, Choosing};
use crate::frames::{add_application, add_predicates, root_table};
use crate::planning::{Layout, Plan};
use crate::primitives::apply;
use crate::programs::{
    Application, Branch, Definition, Given, Operator, Parameter, Predicate, Program, Request, Term,
    VetoKind,
};
use crate::tables::{find, slot, with_read, Conclusion, Table};
use crate::walks::{no_operands, walk_operands, Mode, Walk};

/// The predicates of a parameter that are read so far, in their frame (7.8).
pub struct Refining {
    pub frame: usize,
    pub walk: Walk,
}

/// How far the rule of a place is.
pub enum State {
    Start,
    Walk(Walk),
    Choice(Choosing),
    Refining(Refining),
}

/// What a rule does next.
pub enum Step {
    /// It needs a place.
    Need(Place, State),
    /// It ends.
    Done(Conclusion),
    /// It ends in the instance of the application.
    Instance,
    /// It needs the frame, of a scope, for the predicates of a value.
    Refine(usize, Value),
}

fn alone(analysis: Analysis) -> Step {
    Step::Done(Conclusion {
        analysis,
        reads: Vec::new(),
    })
}

/// 10.2: the outcome and the asked keys of a strict operator.
fn strict_outcome(
    hard: Option<Reason>,
    missing: bool,
    keys: Vec<Place>,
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

fn strict_asked(definitive: bool, asked: Vec<Place>) -> Vec<Place> {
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
    layout: &Layout,
    table: &Table,
    term: &Term,
    mode: Mode,
    frame: usize,
    terms: &[usize],
    walk: Walk,
) -> Step {
    let walked = walk_operands(layout, table, mode, frame, terms, walk);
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
        _ => panic!("BUG: the state is not of a walk"),
    }
}

/// The choice a rule is in.
fn choice_of(state: State) -> Choosing {
    match state {
        State::Start => no_branches(),
        State::Choice(choosing) => choosing,
        _ => panic!("BUG: the state is not of a choice"),
    }
}

/// 7.6, 10.3: a choice.
fn choose(
    layout: &Layout,
    table: &Table,
    frame: usize,
    default: usize,
    branches: &[Branch],
    choosing: Choosing,
) -> Step {
    let scanning = read_branches(layout, table, frame, default, branches, choosing);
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

/// 7.7, 10.3: a veto probe.
fn probing(layout: &Layout, table: &Table, place: Place) -> Step {
    match find(layout, table, place) {
        None => Step::Need(place, State::Start),
        Some(entry) => Step::Done(Conclusion {
            analysis: probe(&table.entries[entry].analysis),
            reads: with_read(Vec::new(), entry, true),
        }),
    }
}

/// 10.3: the analysis of another place.
fn following(layout: &Layout, table: &Table, place: Place) -> Step {
    match find(layout, table, place) {
        None => Step::Need(place, State::Start),
        Some(entry) => Step::Done(Conclusion {
            analysis: table.entries[entry].analysis.clone(),
            reads: with_read(Vec::new(), entry, true),
        }),
    }
}

/// 7.7: a veto term.
fn veto(kind: VetoKind, message: usize) -> Analysis {
    match kind {
        VetoKind::User => fixed(Reason::User(message)),
        VetoKind::Computation => fixed(Reason::Computation(Message::Program(message))),
    }
}

/// The definition of the instance of a frame.
fn definition_at(program: &Program, table: &Table, frame: usize) -> usize {
    match definition_of(program.scopes[table.frames[frame].scope]) {
        None => panic!("BUG: a frame without a definition is read"),
        Some(d) => d,
    }
}

/// The place of a field of an instance (7.9).
fn field_place(program: &Program, table: &Table, instance: usize, l: usize) -> Place {
    let d = definition_at(program, table, instance);
    Place {
        frame: instance,
        term: field_term(&program.definitions[d], l),
    }
}

/// The place an implicit parameter is bound to (5.4, 7.2).
fn binding_place(program: &Program, frame: &Frame, g: usize) -> Place {
    match frame.implicits[g] {
        Binding::Root => Place {
            frame: 0,
            term: program.implicits[g].root,
        },
        Binding::Place(place) => place,
    }
}

fn binder_value(frame: &Frame) -> Value {
    match &frame.binder {
        None => panic!("BUG: a binder is read where nothing is bound"),
        Some(value) => value.clone(),
    }
}

/// The instance that a term has as its value.
fn instance_of(outcome: &Outcome) -> Option<usize> {
    match outcome {
        Outcome::Value(Value::Instance(instance)) => Some(*instance),
        _ => None,
    }
}

/// The place of the field with a label (7.9).
fn label_place(program: &Program, table: &Table, instance: usize, label: usize) -> Place {
    let d = definition_at(program, table, instance);
    match find_field(&program.definitions[d], label) {
        None => panic!("BUG: an instance has no field with the label"),
        Some(l) => field_place(program, table, instance, l),
    }
}

fn project_field(layout: &Layout, table: &Table, operand: usize, place: Place) -> Step {
    match find(layout, table, place) {
        None => Step::Need(place, State::Start),
        Some(entry) => Step::Done(Conclusion {
            analysis: dependent(
                &table.entries[operand].analysis,
                &table.entries[entry].analysis,
            ),
            reads: with_read(with_read(Vec::new(), operand, true), entry, true),
        }),
    }
}

fn project_instance(
    program: &Program,
    layout: &Layout,
    table: &Table,
    operand: usize,
    label: usize,
) -> Step {
    match instance_of(&table.entries[operand].analysis.outcome) {
        None => Step::Done(Conclusion {
            analysis: table.entries[operand].analysis.clone(),
            reads: with_read(Vec::new(), operand, true),
        }),
        Some(instance) => project_field(
            layout,
            table,
            operand,
            label_place(program, table, instance, label),
        ),
    }
}

/// 7.9, 10.3: a projection.
fn project(
    program: &Program,
    layout: &Layout,
    table: &Table,
    operand: Place,
    label: usize,
) -> Step {
    match find(layout, table, operand) {
        None => Step::Need(operand, State::Start),
        Some(entry) => project_instance(program, layout, table, entry, label),
    }
}

/// Where the value of a parameter is from (7.8).
enum Source {
    Term(Place),
    Given(Value),
    Missing,
}

/// 7.8: a request value.
fn given(g: &Given) -> Value {
    match g {
        Given::Boolean(b) => Value::Boolean(*b),
        Given::Number(q) => Value::Number(q.clone()),
        Given::Ratio(q) => Value::Ratio(q.clone()),
    }
}

/// The application that makes the instance of a frame.
fn application_at(program: &Program, e: usize) -> &Application {
    match &program.terms[e].term {
        Term::Apply(application) => application,
        _ => panic!("BUG: an instance is not made by an application"),
    }
}

/// A term in a frame, when there is one.
fn place_in(frame: usize, term: Option<usize>) -> Option<Place> {
    if let Some(term) = term {
        return Some(Place { frame, term });
    }
    None
}

/// The argument that binds a parameter of the instance of a frame.
fn argument(program: &Program, frame: &Frame, x: usize) -> Option<Place> {
    match frame.origin {
        Origin::Application(place) => place_in(
            place.frame,
            find_argument(&application_at(program, place.term).arguments, x),
        ),
        _ => None,
    }
}

fn given_value(value: &Option<Given>) -> Option<Value> {
    if let Some(value) = value {
        return Some(given(value));
    }
    None
}

/// The value a request gives a parameter of the instance of a frame.
fn provided(request: &Request, frame: &Frame, x: usize) -> Option<Value> {
    match frame.part {
        None => None,
        Some(n) => given_value(&request.parts[n].values[x]),
    }
}

fn unbound(request: &Request, frame: &Frame, default: Option<Place>, x: usize) -> Source {
    match provided(request, frame, x) {
        Some(value) => Source::Given(value),
        None => match default {
            Some(place) => Source::Term(place),
            None => Source::Missing,
        },
    }
}

/// 7.8: the cases.
fn source(
    program: &Program,
    request: &Request,
    frame: &Frame,
    default: Option<Place>,
    x: usize,
) -> Source {
    match argument(program, frame, x) {
        Some(place) => Source::Term(place),
        None => unbound(request, frame, default, x),
    }
}

/// A parameter before its predicates, with what it read, and whether a request gave its value.
struct Raw {
    analysis: Analysis,
    reads: Vec<Read>,
    provided: bool,
}

/// The outcome of checks, for a value that is refined (7.8).
fn refined_outcome(
    hard: Option<Reason>,
    missing: bool,
    keys: Vec<Place>,
    value: Outcome,
) -> Outcome {
    match hard {
        Some(reason) => Outcome::Veto(reason),
        None => {
            if missing {
                Outcome::Veto(Reason::Missing(keys))
            } else {
                value
            }
        }
    }
}

fn checks_analysis(s: Strict, value: Outcome) -> Analysis {
    let outcome = refined_outcome(s.hard, s.missing, s.keys, value);
    analysis(outcome, s.open, strict_asked(s.definitive, s.asked))
}

fn append_read(reads: Vec<Read>, more: &[Read], i: usize) -> Vec<Read> {
    with_read(reads, more[i].entry, more[i].demanded)
}

fn append_reads(reads: Vec<Read>, more: &[Read]) -> Vec<Read> {
    let mut all = reads;
    let mut i = 0;
    while i < more.len() {
        all = append_read(all, more, i);
        i += 1;
    }
    all
}

/// 7.8, 10.3: `refine`, when the predicates are read.
fn conclude_checks(
    table: &Table,
    predicates: &[Predicate],
    place: Place,
    raw: Raw,
    reads: &[Read],
) -> Conclusion {
    let checks = check_all(&table.entries, reads, predicates, place, raw.provided);
    let value = raw.analysis.outcome.clone();
    Conclusion {
        analysis: dependent(&raw.analysis, &checks_analysis(checks, value)),
        reads: append_reads(raw.reads, reads),
    }
}

fn conditions(predicates: &[Predicate]) -> Vec<usize> {
    let mut all = Vec::new();
    let mut i = 0;
    while i < predicates.len() {
        all.push(predicates[i].condition);
        i += 1;
    }
    all
}

fn check_predicates(
    layout: &Layout,
    table: &Table,
    predicates: &[Predicate],
    place: Place,
    raw: Raw,
    refining: Refining,
) -> Step {
    let walked = walk_operands(
        layout,
        table,
        Mode::Checks,
        refining.frame,
        &conditions(predicates),
        refining.walk,
    );
    match walked.need {
        Some(needed) => Step::Need(
            needed,
            State::Refining(Refining {
                frame: refining.frame,
                walk: walked.walk,
            }),
        ),
        None => Step::Done(conclude_checks(
            table,
            predicates,
            place,
            raw,
            &walked.walk.reads,
        )),
    }
}

/// 7.8: the refinement of a value.
fn refine_value(
    layout: &Layout,
    table: &Table,
    parameter: &Parameter,
    place: Place,
    raw: Raw,
    value: Value,
    state: State,
) -> Step {
    match state {
        State::Start => Step::Refine(parameter.scope, value),
        State::Refining(refining) => {
            check_predicates(layout, table, &parameter.predicates, place, raw, refining)
        }
        _ => panic!("BUG: the state is not of a parameter"),
    }
}

fn unrefined(raw: Raw) -> Step {
    Step::Done(Conclusion {
        analysis: raw.analysis,
        reads: raw.reads,
    })
}

fn refine_outcome(
    layout: &Layout,
    table: &Table,
    parameter: &Parameter,
    place: Place,
    raw: Raw,
    state: State,
) -> Step {
    match &raw.analysis.outcome {
        Outcome::Veto(_) => unrefined(raw),
        Outcome::Value(value) => {
            let value = value.clone();
            refine_value(layout, table, parameter, place, raw, value, state)
        }
    }
}

/// 7.8: refinement.
fn refine(
    layout: &Layout,
    table: &Table,
    parameter: &Parameter,
    place: Place,
    raw: Raw,
    state: State,
) -> Step {
    if parameter.predicates.is_empty() {
        unrefined(raw)
    } else {
        refine_outcome(layout, table, parameter, place, raw, state)
    }
}

fn refine_term(
    layout: &Layout,
    table: &Table,
    parameter: &Parameter,
    place: Place,
    source: Place,
    state: State,
) -> Step {
    match find(layout, table, source) {
        None => Step::Need(source, State::Start),
        Some(entry) => {
            let raw = Raw {
                analysis: table.entries[entry].analysis.clone(),
                reads: with_read(Vec::new(), entry, true),
                provided: false,
            };
            refine(layout, table, parameter, place, raw, state)
        }
    }
}

fn raw_alone(analysis: Analysis, provided: bool) -> Raw {
    Raw {
        analysis,
        reads: Vec::new(),
        provided,
    }
}

fn parameter_of(definitions: &[Definition], d: usize, x: usize) -> &Parameter {
    &definitions[d].parameters[x]
}

/// 7.8, 10.3: the place of a parameter.
fn parameter(
    plan: &Plan,
    request: &Request,
    table: &Table,
    place: Place,
    x: usize,
    state: State,
) -> Step {
    let program = &plan.program;
    let layout = &plan.layout;
    let frame = &table.frames[place.frame];
    let d = definition_at(program, table, place.frame);
    let parameter = parameter_of(&program.definitions, d, x);
    let default = place_in(place.frame, parameter.default);
    match source(program, request, frame, default, x) {
        Source::Term(term) => refine_term(layout, table, parameter, place, term, state),
        Source::Given(value) => refine(
            layout,
            table,
            parameter,
            place,
            raw_alone(settled(value), true),
            state,
        ),
        Source::Missing => refine(
            layout,
            table,
            parameter,
            place,
            raw_alone(unprovided(place), false),
            state,
        ),
    }
}

/// The rule of a place (7, 10.3), from where it is.
fn step(plan: &Plan, request: &Request, table: &Table, place: Place, state: State) -> Step {
    let program = &plan.program;
    let layout = &plan.layout;
    let frame = place.frame;
    let term = &program.terms[place.term].term;
    match term {
        Term::Boolean(b) => alone(settled(Value::Boolean(*b))),
        Term::Number(q) => alone(settled(Value::Number(q.clone()))),
        Term::Ratio(q) => alone(settled(Value::Ratio(q.clone()))),
        Term::Parameter(x) => parameter(plan, request, table, place, *x, state),
        Term::Read(l) => following(
            layout,
            table,
            field_place(program, table, table.frames[frame].instance, *l),
        ),
        Term::Binder => alone(settled(binder_value(&table.frames[frame]))),
        Term::Implicit(g) => following(
            layout,
            table,
            binding_place(program, &table.frames[frame], *g),
        ),
        Term::Project(a, label, _) => {
            project(program, layout, table, Place { frame, term: *a }, *label)
        }
        Term::Apply(_) => Step::Instance,
        Term::Primitive(_, terms) => operands(
            layout,
            table,
            term,
            Mode::Strict,
            frame,
            terms,
            walk_of(state),
        ),
        Term::Junction(absorbing, terms) => operands(
            layout,
            table,
            term,
            Mode::Junction(*absorbing),
            frame,
            terms,
            walk_of(state),
        ),
        Term::Choose(default, branches) => {
            choose(layout, table, frame, *default, branches, choice_of(state))
        }
        Term::Veto(kind, message) => alone(veto(*kind, *message)),
        Term::Probe(e) => probing(layout, table, Place { frame, term: *e }),
    }
}

/// A place being evaluated.
pub struct Task {
    pub place: Place,
    pub state: State,
}

fn start(place: Place) -> Task {
    Task {
        place,
        state: State::Start,
    }
}

pub struct Machine {
    pub table: Table,
    /// The suspended places are the first `depth` of these.
    pub suspended: Vec<Task>,
    pub depth: usize,
    pub current: Task,
    pub running: bool,
}

fn suspend(mut suspended: Vec<Task>, depth: usize, task: Task) -> Vec<Task> {
    if depth < suspended.len() {
        suspended[depth] = task;
    } else {
        suspended.push(task);
    }
    suspended
}

fn finish(layout: &Layout, mut table: Table, place: Place, conclusion: Conclusion) -> Table {
    let s = slot(layout, &table, place);
    table.slots[s] = Some(table.entries.len());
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
fn ascend(layout: &Layout, mut machine: Machine, place: Place, conclusion: Conclusion) -> Machine {
    machine.table = finish(layout, machine.table, place, conclusion);
    if machine.depth == 0 {
        machine.running = false;
    } else {
        machine.depth -= 1;
        machine.current = core::mem::replace(&mut machine.suspended[machine.depth], start(place));
    }
    machine
}

/// The analysis of an application: the instance whose frames are made last.
fn instance_conclusion(table: &Table) -> Conclusion {
    Conclusion {
        analysis: settled(Value::Instance(table.frames.len() - 1)),
        reads: Vec::new(),
    }
}

fn instantiate(plan: &Plan, request: &Request, mut machine: Machine, place: Place) -> Machine {
    let application = application_at(&plan.program, place.term);
    machine.table = add_application(plan, request, machine.table, place, application);
    let conclusion = instance_conclusion(&machine.table);
    ascend(&plan.layout, machine, place, conclusion)
}

fn check_value(
    plan: &Plan,
    mut machine: Machine,
    place: Place,
    scope: usize,
    value: Value,
) -> Machine {
    machine.table = add_predicates(plan, machine.table, place, scope, value);
    machine.current = Task {
        place,
        state: State::Refining(Refining {
            frame: machine.table.frames.len() - 1,
            walk: no_operands(),
        }),
    };
    machine
}

fn advance(plan: &Plan, request: &Request, machine: Machine) -> Machine {
    let place = machine.current.place;
    let idle = start(place);
    let Machine {
        table,
        suspended,
        depth,
        current,
        running,
    } = machine;
    let next = step(plan, request, &table, place, current.state);
    let machine = Machine {
        table,
        suspended,
        depth,
        current: idle,
        running,
    };
    match next {
        Step::Need(needed, state) => descend(plan.bound, machine, Task { place, state }, needed),
        Step::Done(conclusion) => ascend(&plan.layout, machine, place, conclusion),
        Step::Instance => instantiate(plan, request, machine, place),
        Step::Refine(scope, value) => check_value(plan, machine, place, scope, value),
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
    match find(&plan.layout, &table, place) {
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
        frame: 2,
        term: plan.program.definitions[plan.program.root].outlets[i].body,
    };
    let evaluated = evaluate(plan, request, answering.table, place);
    Answering {
        table: evaluated.table,
        outlets: with_outlet(answering.outlets, evaluated.entry),
    }
}

fn answer_outlets(plan: &Plan, request: &Request, table: Table) -> Answering {
    let mut answering = Answering {
        table,
        outlets: Vec::new(),
    };
    let mut i = 0;
    while i < plan.program.definitions[plan.program.root].outlets.len() {
        answering = answer_outlet(plan, request, i, answering);
        i += 1;
    }
    answering
}

/// The answer for the root places (7.1).
pub fn eval(plan: &Plan, request: &Request) -> Answer {
    let answering = answer_outlets(plan, request, root_table(plan));
    Answer {
        frames: answering.table.frames,
        entries: answering.table.entries,
        outlets: answering.outlets,
    }
}
