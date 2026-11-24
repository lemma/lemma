//! The rules of measures (`CORE.md` 7.11).

use crate::evaluation::analyses::analysis;
use crate::evaluation::measures;
use crate::evaluation::measures::{scale_terms, unit_alone};
use crate::evaluation::steps::{
    alone, copied_head, definition_at, headed_walk, instance_of, operands, place_in, scales,
    walk_headed, walk_of, State, Step, Strictly, Units,
};
use crate::evaluation::table::{find, Table};
use crate::evaluation::values::{Item, Measure, Outcome, Place, Value};
use crate::evaluation::walks::{Mode, Operands};
use crate::ir::program::{Magnitude, Operator, Program, Quantity, Sizing, Term};
use crate::planning::layout::Layout;

/// A measure literal without an owner.
fn literal_quantity(program: &Program, q: &Quantity) -> Step {
    let none = Units {
        families: &program.families,
        family: q.family,
        units: &[],
    };
    alone(analysis(
        measures::literal(scales(none, &[]), q, None),
        Vec::new(),
        Vec::new(),
    ))
}

/// A measure literal of an owner.
fn quantity_of(
    program: &Program,
    layout: &Layout,
    table: &Table,
    q: &Quantity,
    head: usize,
    state: State,
) -> Step {
    match instance_of(&table.entries[head].analysis.outcome) {
        None => copied_head(table, head),
        Some(w) => {
            let units = unit_alone(&program.families[q.family], q.unit);
            let terms = scale_terms(
                &program.families[q.family],
                definition_at(program, table, w),
                &units,
            );
            let all = Units {
                families: &program.families,
                family: q.family,
                units: &units,
            };
            walk_headed(
                layout,
                table,
                head,
                Operands::Terms(w, &terms),
                Strictly::Literal(all, q, w),
                headed_walk(state),
            )
        }
    }
}

fn owned_quantity(
    program: &Program,
    layout: &Layout,
    table: &Table,
    q: &Quantity,
    owner: Place,
    state: State,
) -> Step {
    match find(layout, table, owner) {
        None => Step::Need(owner, state),
        Some(head) => quantity_of(program, layout, table, q, head, state),
    }
}

/// 7.11, 10.3: a measure literal.
pub fn quantity(
    program: &Program,
    layout: &Layout,
    table: &Table,
    frame: usize,
    q: &Quantity,
    state: State,
) -> Step {
    match place_in(frame, q.owner) {
        None => literal_quantity(program, q),
        Some(owner) => owned_quantity(program, layout, table, q, owner, state),
    }
}

fn magnitude_of(
    program: &Program,
    layout: &Layout,
    table: &Table,
    magnitude: Magnitude,
    head: usize,
    measure: &Measure,
    state: State,
) -> Step {
    let family = &program.families[magnitude.family];
    let units = unit_alone(family, magnitude.unit);
    let all = Units {
        families: &program.families,
        family: magnitude.family,
        units: &units,
    };
    let strictly = Strictly::Magnitude(all, &measure.magnitude, magnitude.unit);
    match measure.owner {
        None => walk_headed(
            layout,
            table,
            head,
            Operands::Nothing,
            strictly,
            headed_walk(state),
        ),
        Some(w) => {
            let terms = scale_terms(family, definition_at(program, table, w), &units);
            let operands = Operands::Terms(w, &terms);
            walk_headed(layout, table, head, operands, strictly, headed_walk(state))
        }
    }
}

/// 7.11, 10.3: the magnitude of a measure in a unit.
pub fn magnitude(
    program: &Program,
    layout: &Layout,
    table: &Table,
    magnitude: Magnitude,
    operand: Place,
    state: State,
) -> Step {
    match find(layout, table, operand) {
        None => Step::Need(operand, state),
        Some(head) => match &table.entries[head].analysis.outcome {
            Outcome::Value(Value::Item(Item::Measure(m))) => {
                magnitude_of(program, layout, table, magnitude, head, m, state)
            }
            _ => copied_head(table, head),
        },
    }
}

/// A primitive whose result is a measure that an owner sizes.
#[derive(Clone, Copy)]
pub struct Fresh<'a> {
    pub operator: Operator,
    pub operands: &'a [usize],
    pub sizing: Sizing,
}

fn fresh_of(
    layout: &Layout,
    table: &Table,
    fresh: Fresh,
    frame: usize,
    head: usize,
    state: State,
) -> Step {
    match instance_of(&table.entries[head].analysis.outcome) {
        None => copied_head(table, head),
        Some(w) => walk_headed(
            layout,
            table,
            head,
            Operands::Terms(frame, fresh.operands),
            Strictly::Sized(fresh.operator, fresh.sizing, Some(w)),
            headed_walk(state),
        ),
    }
}

fn owned_sized(
    layout: &Layout,
    table: &Table,
    fresh: Fresh,
    frame: usize,
    owner: Place,
    state: State,
) -> Step {
    match find(layout, table, owner) {
        None => Step::Need(owner, state),
        Some(head) => fresh_of(layout, table, fresh, frame, head, state),
    }
}

fn sizing_owner(sizing: Sizing) -> Option<usize> {
    match sizing {
        Sizing::Keep(_) => None,
        Sizing::Fresh(_, owner) => owner,
    }
}

/// 7.11, 10.3: a primitive whose result is a measure.
pub fn sized(
    layout: &Layout,
    table: &Table,
    term: &Term,
    fresh: Fresh,
    frame: usize,
    state: State,
) -> Step {
    match place_in(frame, sizing_owner(fresh.sizing)) {
        None => operands(
            layout,
            table,
            term,
            Mode::Strict,
            frame,
            fresh.operands,
            walk_of(state),
        ),
        Some(owner) => owned_sized(layout, table, fresh, frame, owner, state),
    }
}
