//! The rules of terms (`CORE.md` 7, 10.3).

use crate::evaluation::analyses::{fixed, probe, settled};
use crate::evaluation::answer::{Binding, Bound, Frame};
use crate::evaluation::choices::{fold_branches, no_branches, read_branches, Branches, Choosing};
use crate::evaluation::dates::{placed_date, placed_time};
use crate::evaluation::elements::{each_list, end};
use crate::evaluation::lists::literal;
use crate::evaluation::parameters::{given, parameter};
use crate::evaluation::quantities::{magnitude, quantity, sized, Fresh};
use crate::evaluation::request::Request;
use crate::evaluation::steps::{
    alone, definition_at, following, instance_of, operands, project_field, walk_of, State, Step,
};
use crate::evaluation::table::{find, with_read, Conclusion, Table};
use crate::evaluation::values::{Analysis, Item, Message, Place, Reason, Value};
use crate::evaluation::walks::Mode;
use crate::ir::program::{Branch, Program, Term, VetoKind};
use crate::ir::queries::{field_term, find_field};
use crate::math::calendar::offset_of;
use crate::planning::layout::Layout;
use crate::planning::Plan;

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
    let scanning = read_branches(
        layout,
        table,
        Branches::Terms(frame, default, branches),
        choosing,
    );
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

/// 7.7: a veto term.
fn veto(kind: VetoKind, message: usize) -> Analysis {
    match kind {
        VetoKind::User => fixed(Reason::User(message)),
        VetoKind::Computation => fixed(Reason::Computation(Message::Program(message))),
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

/// 7.9: a variable.
fn variable(layout: &Layout, table: &Table, bound: &Bound) -> Step {
    match bound {
        Bound::Ready(value) => alone(settled(value.clone())),
        Bound::Place(place) => following(layout, table, *place),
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

/// The rule of a place (7, 10.3), from where it is.
pub fn step(plan: &Plan, request: &Request, table: &Table, place: Place, state: State) -> Step {
    let program = &plan.program;
    let layout = &plan.layout;
    let frame = place.frame;
    let term = &program.terms[place.term].term;
    match term {
        Term::Boolean(b) => alone(settled(Value::Item(Item::Boolean(*b)))),
        Term::Number(q) => alone(settled(Value::Item(Item::Number(q.clone())))),
        Term::Ratio(q) => alone(settled(Value::Item(Item::Ratio(q.clone())))),
        Term::Parameter(x) => parameter(plan, request, table, place, *x, state),
        Term::Read(l) => following(
            layout,
            table,
            field_place(program, table, table.frames[frame].instance, *l),
        ),
        Term::Given(x) => given(plan, request, table, place, *x, state),
        Term::Binder(k) => variable(layout, table, &table.frames[frame].variables[*k]),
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
        Term::List(terms) => alone(settled(Value::List(literal(frame, terms)))),
        Term::Each(each) => each_list(
            layout,
            table,
            *each,
            Place {
                frame,
                term: each.list,
            },
            state,
        ),
        Term::Text(text) => alone(settled(Value::Item(Item::Text(text.clone())))),
        Term::Date(d) => alone(settled(Value::Item(Item::Date(placed_date(
            *d,
            offset_of(request.instant),
        ))))),
        Term::Time(t) => alone(settled(Value::Item(Item::Time(placed_time(
            *t,
            offset_of(request.instant),
        ))))),
        Term::Instant => alone(settled(Value::Item(Item::Date(request.instant)))),
        Term::Own => alone(settled(Value::Item(Item::Instance(
            table.frames[frame].instance,
        )))),
        Term::Quantity(q) => quantity(program, layout, table, frame, q, state),
        Term::Magnitude(m) => {
            let operand = Place {
                frame,
                term: m.measure,
            };
            magnitude(program, layout, table, *m, operand, state)
        }
        Term::Sized(operator, operands, sizing) => {
            let fresh = Fresh {
                operator: *operator,
                operands,
                sizing: *sizing,
            };
            sized(layout, table, term, fresh, frame, state)
        }
        Term::End(last, list) => end(layout, table, *last, Place { frame, term: *list }),
    }
}
