//! The machine: it evaluates a place, with a stack of its own (`CORE.md` 7.1).

use crate::evaluation::answer::{Entry, Frame};
use crate::evaluation::elements::elements_from;
use crate::evaluation::frames::{add_application, add_elements, add_predicates, add_rows};
use crate::evaluation::lists::row_elements;
use crate::evaluation::outcomes::item_outcome;
use crate::evaluation::request::{Given, Request};
use crate::evaluation::rules::step;
use crate::evaluation::steps::{
    application_at, definition_at, parameter_of, Refining, State, Step,
};
use crate::evaluation::table::{find, slot, Conclusion, Table};
use crate::evaluation::values::{Element, Item, Outcome, Place, Value};
use crate::evaluation::walks::no_operands;
use crate::ir::program::{Program, Term};
use crate::ir::types::row_definition;
use crate::planning::layout::Layout;
use crate::planning::Plan;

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

/// The places suspended, the last one first.
pub enum Stack {
    Empty,
    Suspended(Box<Task>, Box<Stack>),
}

/// A table, and the places that wait for the one that is evaluated.
pub struct Machine {
    pub table: Table,
    pub stack: Stack,
    /// The number of suspended places.
    pub depth: usize,
}

/// What evaluation is at: a place, or its end.
pub enum Run {
    Going(Machine, Box<Task>),
    Done(Table),
}

fn finish(layout: &Layout, mut table: Table, place: Place, conclusion: Conclusion) -> Table {
    let s = slot(layout, &table, place);
    table.slots[s] = Some(table.entries.len());
    table.entries.push(Entry {
        place,
        outcome: conclusion.outcome,
        reads: conclusion.reads,
    });
    table
}

/// Suspends a place and starts the one it needs. The bound of the plan is the fuel.
fn descend(bound: usize, machine: Machine, task: Task, place: Place) -> Run {
    if machine.table.entries.len() + machine.depth + 1 >= bound {
        panic!("BUG: evaluation is beyond the bound of the plan");
    }
    Run::Going(
        Machine {
            table: machine.table,
            stack: Stack::Suspended(Box::new(task), Box::new(machine.stack)),
            depth: machine.depth + 1,
        },
        Box::new(start(place)),
    )
}

/// Goes on with the last place suspended, if there is one.
fn resume(table: Table, stack: Stack, depth: usize) -> Run {
    match stack {
        Stack::Empty => Run::Done(table),
        Stack::Suspended(task, stack) => Run::Going(
            Machine {
                table,
                stack: *stack,
                depth: depth - 1,
            },
            task,
        ),
    }
}

/// Ends a place and goes on with the last one suspended.
fn ascend(layout: &Layout, machine: Machine, place: Place, conclusion: Conclusion) -> Run {
    let table = finish(layout, machine.table, place, conclusion);
    resume(table, machine.stack, machine.depth)
}

/// What an application has: the instance whose frames are made last.
fn instance_conclusion(table: &Table) -> Conclusion {
    Conclusion {
        outcome: item_outcome(Item::Instance(table.frames.len() - 1)),
        reads: Vec::new(),
    }
}

fn instantiate(plan: &Plan, request: &Request, mut machine: Machine, place: Place) -> Run {
    let application = application_at(&plan.program, place.term);
    machine.table = add_application(plan, request, machine.table, place, application);
    let conclusion = instance_conclusion(&machine.table);
    ascend(&plan.layout, machine, place, conclusion)
}

fn check_value(plan: &Plan, mut machine: Machine, place: Place, scope: usize, value: Value) -> Run {
    machine.table = add_predicates(plan, machine.table, place, scope, value);
    let refining = Refining {
        frame: machine.table.frames.len() - 1,
        walk: no_operands(),
    };
    let task = Task {
        place,
        state: State::Refining(refining),
    };
    Run::Going(machine, Box::new(task))
}

/// The definition of the rows of the request value of a parameter.
fn rows_definition(program: &Program, table: &Table, frame: usize, x: usize) -> usize {
    let d = definition_at(program, table, frame);
    match row_definition(&parameter_of(&program.definitions, d, x).declared) {
        None => panic!("BUG: a parameter without rows has rows"),
        Some(d) => d,
    }
}

/// The rows a request gives a parameter of the instance of a frame.
fn rows_of<'a>(request: &'a Request, frame: &Frame, x: usize) -> &'a Vec<usize> {
    match frame.part {
        None => panic!("BUG: an instance without a part has rows"),
        Some(n) => rows_in(&request.parts[n].values[x]),
    }
}

fn rows_in(value: &Option<Given>) -> &Vec<usize> {
    match value {
        Some(Given::Rows(rows)) => rows,
        _ => panic!("BUG: a request value is not of rows"),
    }
}

/// The parameter whose request value a place is.
fn given_parameter(program: &Program, e: usize) -> usize {
    match &program.terms[e].term {
        Term::Given(x) => *x,
        _ => panic!("BUG: rows are of no request value"),
    }
}

/// The list of the rows whose frames are made last.
fn rows_conclusion(first: usize, count: usize) -> Conclusion {
    Conclusion {
        outcome: Outcome::Value(Value::List(row_elements(first, count))),
        reads: Vec::new(),
    }
}

/// 7.8: the rows of the request value at a place.
fn read_rows(plan: &Plan, request: &Request, mut machine: Machine, place: Place) -> Run {
    let x = given_parameter(&plan.program, place.term);
    let d = rows_definition(&plan.program, &machine.table, place.frame, x);
    let rows = rows_of(request, &machine.table.frames[place.frame], x);
    let first = machine.table.frames.len();
    machine.table = add_rows(plan, machine.table, place, d, rows);
    ascend(
        &plan.layout,
        machine,
        place,
        rows_conclusion(first, rows.len()),
    )
}

fn begin_elements(
    plan: &Plan,
    mut machine: Machine,
    place: Place,
    scope: usize,
    elements: &[Element],
) -> Run {
    let first = machine.table.frames.len();
    machine.table = add_elements(plan, machine.table, place, scope, elements);
    let task = Task {
        place,
        state: State::Elements(elements_from(first)),
    };
    Run::Going(machine, Box::new(task))
}

fn advance(plan: &Plan, request: &Request, machine: Machine, task: Task) -> Run {
    let place = task.place;
    match step(plan, request, &machine.table, place, task.state) {
        Step::Need(needed, state) => descend(plan.bound, machine, Task { place, state }, needed),
        Step::Done(conclusion) => ascend(&plan.layout, machine, place, conclusion),
        Step::Instance => instantiate(plan, request, machine, place),
        Step::Rows => read_rows(plan, request, machine, place),
        Step::Refine(scope, value) => check_value(plan, machine, place, scope, value),
        Step::Elements(scope, elements) => begin_elements(plan, machine, place, scope, &elements),
    }
}

fn advance_run(plan: &Plan, request: &Request, run: Run) -> Run {
    match run {
        Run::Going(machine, task) => advance(plan, request, machine, *task),
        Run::Done(table) => Run::Done(table),
    }
}

fn is_going(run: &Run) -> bool {
    matches!(run, Run::Going(_, _))
}

fn table_of(run: Run) -> Table {
    match run {
        Run::Going(_, _) => panic!("BUG: evaluation is not done"),
        Run::Done(table) => table,
    }
}

/// Evaluates a place that has no entry.
fn run(plan: &Plan, request: &Request, table: Table, place: Place) -> Table {
    let machine = Machine {
        table,
        stack: Stack::Empty,
        depth: 0,
    };
    let mut run = Run::Going(machine, Box::new(start(place)));
    while is_going(&run) {
        run = advance_run(plan, request, run);
    }
    table_of(run)
}

/// A table with an entry of a place.
pub struct Evaluated {
    pub table: Table,
    pub entry: usize,
}

pub fn evaluate(plan: &Plan, request: &Request, table: Table, place: Place) -> Evaluated {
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
