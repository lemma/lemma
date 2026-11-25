//! The sweep (`CORE.md` 10.4): the results of the root and, recursively, the elements of the lists
//! and the fields of the instances that they hold.

use crate::evaluation::answer::Answer;
use crate::evaluation::frames::root_table;
use crate::evaluation::intake::Accepted;
use crate::evaluation::lists::copied;
use crate::evaluation::machine::evaluate;
use crate::evaluation::request::Request;
use crate::evaluation::steps::definition_at;
use crate::evaluation::table::Table;
use crate::evaluation::values::{Element, Item, Outcome, Place, Value};
use crate::ir::queries::{field_count, field_term};
use crate::planning::Plan;

/// The swept entries so far, in order, and which entries they are.
struct Sweeping {
    table: Table,
    swept: Vec<usize>,
    marks: Vec<bool>,
}

fn with_marks(marks: Vec<bool>, count: usize) -> Vec<bool> {
    let mut all = marks;
    while all.len() < count {
        all.push(false);
    }
    all
}

fn mark(mut sweeping: Sweeping, entry: usize) -> Sweeping {
    sweeping.marks = with_marks(sweeping.marks, sweeping.table.entries.len());
    if !sweeping.marks[entry] {
        sweeping.marks[entry] = true;
        sweeping.swept.push(entry);
    }
    sweeping
}

/// Sweeps a place.
fn sweep_place(plan: &Plan, request: &Request, sweeping: Sweeping, place: Place) -> Sweeping {
    let evaluated = evaluate(plan, request, sweeping.table, place);
    let sweeping = Sweeping {
        table: evaluated.table,
        swept: sweeping.swept,
        marks: sweeping.marks,
    };
    mark(sweeping, evaluated.entry)
}

fn sweep_outlet(plan: &Plan, request: &Request, sweeping: Sweeping, i: usize) -> Sweeping {
    let place = Place {
        frame: 2,
        term: plan.program.definitions[plan.program.root].outlets[i].body,
    };
    sweep_place(plan, request, sweeping, place)
}

/// Sweeps the results of the root.
fn sweep_outlets(plan: &Plan, request: &Request, sweeping: Sweeping) -> Sweeping {
    let mut all = sweeping;
    let mut i = 0;
    while i < plan.program.definitions[plan.program.root].outlets.len() {
        all = sweep_outlet(plan, request, all, i);
        i += 1;
    }
    all
}

fn sweep_field(
    plan: &Plan,
    request: &Request,
    sweeping: Sweeping,
    instance: usize,
    d: usize,
    l: usize,
) -> Sweeping {
    let place = Place {
        frame: instance,
        term: field_term(&plan.program.definitions[d], l),
    };
    sweep_place(plan, request, sweeping, place)
}

/// Sweeps the fields of an instance.
fn sweep_instance(plan: &Plan, request: &Request, sweeping: Sweeping, instance: usize) -> Sweeping {
    let d = definition_at(&plan.program, &sweeping.table, instance);
    let mut all = sweeping;
    let mut l = 0;
    while l < field_count(&plan.program.definitions[d]) {
        all = sweep_field(plan, request, all, instance, d, l);
        l += 1;
    }
    all
}

fn sweep_item(plan: &Plan, request: &Request, sweeping: Sweeping, item: &Item) -> Sweeping {
    match item {
        Item::Instance(instance) => sweep_instance(plan, request, sweeping, *instance),
        _ => sweeping,
    }
}

fn sweep_element(
    plan: &Plan,
    request: &Request,
    sweeping: Sweeping,
    elements: &[Element],
    j: usize,
) -> Sweeping {
    match &elements[j] {
        Element::Ready(item) => sweep_item(plan, request, sweeping, item),
        Element::Place(place) => sweep_place(plan, request, sweeping, *place),
    }
}

/// Sweeps the elements of a list.
fn sweep_elements(
    plan: &Plan,
    request: &Request,
    sweeping: Sweeping,
    elements: &[Element],
) -> Sweeping {
    let mut all = sweeping;
    let mut j = 0;
    while j < elements.len() {
        all = sweep_element(plan, request, all, elements, j);
        j += 1;
    }
    all
}

fn sweep_value(plan: &Plan, request: &Request, sweeping: Sweeping, value: &Value) -> Sweeping {
    match value {
        Value::Item(item) => sweep_item(plan, request, sweeping, item),
        Value::List(elements) => sweep_elements(plan, request, sweeping, &copied(elements)),
    }
}

fn sweep_outcome(
    plan: &Plan,
    request: &Request,
    sweeping: Sweeping,
    outcome: &Outcome,
) -> Sweeping {
    match outcome {
        Outcome::Value(value) => sweep_value(plan, request, sweeping, value),
        Outcome::Veto(_) => sweeping,
        Outcome::Waits(_) => sweeping,
    }
}

/// Sweeps what the value of a swept entry holds.
fn sweep_entry(plan: &Plan, request: &Request, sweeping: Sweeping, i: usize) -> Sweeping {
    let outcome = sweeping.table.entries[sweeping.swept[i]].outcome.clone();
    sweep_outcome(plan, request, sweeping, &outcome)
}

/// Sweeps what the values of the swept entries hold.
fn sweep_entries(plan: &Plan, request: &Request, sweeping: Sweeping) -> Sweeping {
    let mut all = sweeping;
    let mut i = 0;
    while i < all.swept.len() {
        all = sweep_entry(plan, request, all, i);
        i += 1;
    }
    all
}

fn sweep_all(plan: &Plan, request: &Request) -> Sweeping {
    let start = Sweeping {
        table: root_table(plan),
        swept: Vec::new(),
        marks: Vec::new(),
    };
    let outlets = sweep_outlets(plan, request, start);
    sweep_entries(plan, request, outlets)
}

/// The answer for the swept places (10.4): its results are the swept entries.
pub fn sweep(accepted: &Accepted) -> Answer {
    let all = sweep_all(accepted.plan, &accepted.request);
    Answer {
        frames: all.table.frames,
        entries: all.table.entries,
        outlets: all.swept,
    }
}
