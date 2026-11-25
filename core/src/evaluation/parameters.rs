//! The rule of parameters and request values (`CORE.md` 7.8).

use crate::evaluation::analyses::{check_all, Strict};
use crate::evaluation::answer::{Frame, Origin};
use crate::evaluation::key_sets::set_of;
use crate::evaluation::measures::{given_units, scale_terms, Sized};
use crate::evaluation::outcomes::waits;
use crate::evaluation::request::{Given, Request};
use crate::evaluation::steps::{
    alone, append_reads, application_at, copied_head, definition_at, headed_walk, instance_of,
    no_units, parameter_of, place_in, read_said, walk_headed, Refining, Said, State, Step,
    Strictly, Units,
};
use crate::evaluation::table::{find, Conclusion, Table};
use crate::evaluation::values::{Lack, Outcome, Place, Value};
use crate::evaluation::walks::{walk_operands, Mode, Operands};
use crate::ir::program::{Argument, Family, Parameter, Predicate, Program};
use crate::ir::queries::find_argument;
use crate::ir::types::base_measure;
use crate::math::calendar::offset_of;
use crate::math::vectors::pushed;
use crate::planning::layout::Layout;
use crate::planning::Plan;

/// The argument that binds a parameter of the instance of a frame.
fn argument(program: &Program, frame: &Frame, own: usize, x: usize) -> Option<Place> {
    match frame.origin {
        Origin::Application(place) => argument_place(
            find_argument(&application_at(program, place.term).arguments, x),
            place.frame,
            own,
        ),
        _ => None,
    }
}

/// A literal argument is in the frame of the instance, another in that of the application.
fn argument_place(argument: Option<Argument>, caller: usize, own: usize) -> Option<Place> {
    match argument {
        None => None,
        Some(a) => {
            if a.literal {
                place_in(own, Some(a.term))
            } else {
                place_in(caller, Some(a.term))
            }
        }
    }
}

/// A request gives a parameter of the instance of a frame a value.
fn is_provided(request: &Request, frame: &Frame, x: usize) -> bool {
    match frame.part {
        None => false,
        Some(n) => request.parts[n].values[x].is_some(),
    }
}

/// Where the value of a parameter is from (7.8), and whether the request provides it.
struct Source {
    place: Place,
    provided: bool,
}

fn unbound(frame: usize, parameter: &Parameter, provided: bool) -> Source {
    let value = Place {
        frame,
        term: parameter.given,
    };
    if provided {
        Source {
            place: value,
            provided: true,
        }
    } else {
        Source {
            place: default_place(frame, parameter.default, value),
            provided: false,
        }
    }
}

fn default_place(frame: usize, default: Option<usize>, value: Place) -> Place {
    match default {
        None => value,
        Some(term) => Place { frame, term },
    }
}

/// 7.8: the cases.
fn source(
    program: &Program,
    request: &Request,
    table: &Table,
    place: Place,
    parameter: &Parameter,
    x: usize,
) -> Source {
    let frame = &table.frames[place.frame];
    match argument(program, frame, place.frame, x) {
        Some(term) => Source {
            place: term,
            provided: false,
        },
        None => unbound(place.frame, parameter, is_provided(request, frame, x)),
    }
}

/// The place of a parameter, which is its request key (5.3).
fn key_of(parameter: &Parameter, frame: usize) -> Place {
    Place {
        frame,
        term: parameter.term,
    }
}

/// 7.8: the place of a request value that is not given.
fn absent(parameter: &Parameter, frame: usize) -> Outcome {
    if parameter.declared.list.is_some() {
        Outcome::Value(Value::List(Vec::new()))
    } else {
        waits(key_of(parameter, frame), Lack::Missing)
    }
}

/// A request value that needs no scale of an owner.
fn read_value(said: Said, families: &[Family], sized: Sized) -> Step {
    match said.value {
        Given::Rows(_) => Step::Rows,
        _ => alone(read_said(
            said,
            no_units(families, sized.family),
            &[],
            sized,
        )),
    }
}

/// A request value of measures that an instance sizes.
fn read_sized(
    program: &Program,
    layout: &Layout,
    table: &Table,
    family: usize,
    head: usize,
    said: Said,
    state: State,
) -> Step {
    match instance_of(&table.entries[head].outcome) {
        None => copied_head(table, head),
        Some(w) => {
            let units = given_units(&program.families[family], said.value);
            let terms = scale_terms(
                &program.families[family],
                definition_at(program, table, w),
                &units,
            );
            let all = Units {
                families: &program.families,
                family,
                units: &units,
            };
            let sized = Sized {
                family,
                owner: Some(w),
            };
            walk_headed(
                layout,
                table,
                head,
                Operands::Terms(w, &terms),
                Strictly::Given(all, sized, said),
                headed_walk(state),
            )
        }
    }
}

fn read_owned(
    program: &Program,
    layout: &Layout,
    table: &Table,
    family: usize,
    owner: Place,
    said: Said,
    state: State,
) -> Step {
    match find(layout, table, owner) {
        None => Step::Need(owner, state),
        Some(head) => read_sized(program, layout, table, family, head, said, state),
    }
}

fn read_measure(
    plan: &Plan,
    table: &Table,
    family: usize,
    owner: Option<Place>,
    said: Said,
    state: State,
) -> Step {
    match owner {
        None => read_value(
            said,
            &plan.program.families,
            Sized {
                family,
                owner: None,
            },
        ),
        Some(owner) => read_owned(
            &plan.program,
            &plan.layout,
            table,
            family,
            owner,
            said,
            state,
        ),
    }
}

/// Values that are no measures are of no family.
fn unsized_value() -> Sized {
    Sized {
        family: 0,
        owner: None,
    }
}

fn read_given(
    plan: &Plan,
    table: &Table,
    parameter: &Parameter,
    frame: usize,
    said: Said,
    state: State,
) -> Step {
    match base_measure(&parameter.declared.base) {
        None => read_value(said, &plan.program.families, unsized_value()),
        Some(m) => read_measure(
            plan,
            table,
            m.family,
            place_in(frame, parameter.owner),
            said,
            state,
        ),
    }
}

/// 7.8: a request value, which is of the shape of its parameter or invalid.
fn read_marked(
    plan: &Plan,
    table: &Table,
    parameter: &Parameter,
    frame: usize,
    said: Said,
    state: State,
) -> Step {
    match said.value {
        Given::Invalid(_) => alone(waits(key_of(parameter, frame), Lack::Shape)),
        _ => read_given(plan, table, parameter, frame, said, state),
    }
}

fn read_provided(
    plan: &Plan,
    request: &Request,
    table: &Table,
    parameter: &Parameter,
    frame: usize,
    value: &Option<Given>,
    state: State,
) -> Step {
    match value {
        None => alone(absent(parameter, frame)),
        Some(value) => {
            let said = Said {
                value,
                offset: offset_of(request.instant),
            };
            read_marked(plan, table, parameter, frame, said, state)
        }
    }
}

/// 7.8, 10.3: the place of the request value of a parameter.
pub fn given(
    plan: &Plan,
    request: &Request,
    table: &Table,
    place: Place,
    x: usize,
    state: State,
) -> Step {
    let d = definition_at(&plan.program, table, place.frame);
    let parameter = parameter_of(&plan.program.definitions, d, x);
    match table.frames[place.frame].part {
        None => alone(absent(parameter, place.frame)),
        Some(n) => read_provided(
            plan,
            request,
            table,
            parameter,
            place.frame,
            &request.parts[n].values[x],
            state,
        ),
    }
}

/// A parameter before its predicates, with what it read, and whether a request gave its value.
struct Raw {
    outcome: Outcome,
    reads: Vec<usize>,
    provided: bool,
}

fn refined_unvetoed(s: Strict, value: Outcome) -> Outcome {
    if s.runs.is_empty() {
        value
    } else {
        Outcome::Waits(set_of(s.runs))
    }
}

/// The outcome of checks, for a value that is refined (7.8).
fn refined_outcome(s: Strict, value: Outcome) -> Outcome {
    match s.veto {
        Some(message) => Outcome::Veto(message),
        None => refined_unvetoed(s, value),
    }
}

/// 7.8, 10.3: `refine`, when the predicates are read.
fn conclude_checks(
    table: &Table,
    predicates: &[Predicate],
    place: Place,
    raw: Raw,
    reads: &[usize],
) -> Conclusion {
    let checks = check_all(&table.entries, reads, predicates, place, raw.provided);
    Conclusion {
        outcome: refined_outcome(checks, raw.outcome),
        reads: append_reads(raw.reads, reads),
    }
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
        Mode::Checks(raw.provided),
        Operands::Conditions(refining.frame, predicates),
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
        outcome: raw.outcome,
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
    match &raw.outcome {
        Outcome::Value(value) => {
            let value = value.clone();
            refine_value(layout, table, parameter, place, raw, value, state)
        }
        Outcome::Veto(_) => unrefined(raw),
        Outcome::Waits(_) => unrefined(raw),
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
    source: Source,
    state: State,
) -> Step {
    match find(layout, table, source.place) {
        None => Step::Need(source.place, State::Start),
        Some(entry) => {
            let raw = Raw {
                outcome: table.entries[entry].outcome.clone(),
                reads: pushed(Vec::new(), entry),
                provided: source.provided,
            };
            refine(layout, table, parameter, place, raw, state)
        }
    }
}

/// 7.8, 10.3: the place of a parameter.
pub fn parameter(
    plan: &Plan,
    request: &Request,
    table: &Table,
    place: Place,
    x: usize,
    state: State,
) -> Step {
    let program = &plan.program;
    let d = definition_at(program, table, place.frame);
    let parameter = parameter_of(&program.definitions, d, x);
    let source = source(program, request, table, place, parameter, x);
    refine_term(&plan.layout, table, parameter, place, source, state)
}
