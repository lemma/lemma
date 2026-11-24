//! Evaluation (`CORE.md` 7 and 10).
//!
//! The rule of a place reads other places, one after another. When a place it reads has no
//! entry yet, the rule is suspended, and goes on where it was when that place has its entry.

use crate::analyses::{
    analysis, check_all, dependent, fixed, junction_analysis, probe, settled, strict_all,
    unprovided, Strict,
};
use crate::answers::{
    Analysis, Answer, Binding, Bound, Element, Entry, Frame, Item, Measure, Message, Origin,
    Outcome, Place, Read, Reason, Value,
};
use crate::calendar::offset_of;
use crate::checking::{definition_of, field_term, find_argument, find_field};
use crate::choices::{fold_branches, no_branches, read_branches, Branches, Choosing};
use crate::dates::{placed_date, placed_time};
use crate::frames::{add_application, add_elements, add_predicates, add_rows, root_table};
use crate::indices;
use crate::lists::{copied, kept, literal, mapped, product, row_elements, sorted, sum};
use crate::measures::{
    self, apply_bases, apply_sized, bases, given_units, magnitude_in, scale_terms, sized_outcome,
    unit_alone, Reader, Scales, Sized,
};
use crate::planning::{Layout, Plan};
use crate::programs::{
    Amount, Application, Argument, Branch, Definition, Each, Family, Given, ListOperator,
    Magnitude, Operator, Parameter, Predicate, Program, Quantity, Request, Sizing, Term, Total,
    VetoKind,
};
use crate::rationals::Rational;
use crate::tables::{find, slot, with_read, Conclusion, Table};
use crate::types::{base_measure, row_definition};
use crate::walks::{no_operands, walk_operands, Mode, Operands, Walk};

/// The predicates of a parameter that are read so far, in their frame (7.8).
pub struct Refining {
    pub frame: usize,
    pub walk: Walk,
}

/// The frames of a list operator, the first of them, and how far it is in them (7.10).
pub struct Elements {
    pub first: usize,
    pub walk: Walk,
    pub choosing: Choosing,
}

/// How far the rule of a place is.
pub enum State {
    Start,
    Walk(Walk),
    Choice(Choosing),
    Refining(Refining),
    Elements(Elements),
    /// Operands that depend on a place that is read before them.
    Headed(Walk),
}

/// What a rule does next.
pub enum Step {
    /// It needs a place.
    Need(Place, State),
    /// It ends.
    Done(Conclusion),
    /// It ends in the instance of the application.
    Instance,
    /// It ends in the list of the rows of the request.
    Rows,
    /// It needs the frame, of a scope, for the predicates of a value.
    Refine(usize, Value),
    /// It needs the frames, of a scope, for the elements of a list.
    Elements(usize, Vec<Element>),
}

fn alone(analysis: Analysis) -> Step {
    Step::Done(Conclusion {
        analysis,
        reads: Vec::new(),
    })
}

/// The dynamic units of a family whose scales are read, in order.
#[derive(Clone, Copy)]
struct Units<'a> {
    families: &'a [Family],
    family: usize,
    units: &'a [usize],
}

fn no_units(families: &[Family], family: usize) -> Units<'_> {
    Units {
        families,
        family,
        units: &[],
    }
}

fn scales<'a>(units: Units<'a>, values: &'a [Value]) -> Scales<'a> {
    Scales {
        families: units.families,
        family: units.family,
        units: units.units,
        values,
    }
}

/// What a strict operator makes of the values of its operands.
#[derive(Clone, Copy)]
enum Strictly<'a> {
    Apply(Operator),
    Sized(Operator, Sizing, Option<usize>),
    Filter(&'a [Element]),
    Sort(bool, &'a [Element]),
    Sum(Total, Option<usize>),
    Product(Amount),
    Unique,
    Index,
    Literal(Units<'a>, &'a Quantity, usize),
    Magnitude(Units<'a>, &'a Rational, usize),
    Given(Units<'a>, Sized, Said<'a>),
}

/// 7.10: a sum.
fn sum_of(total: Total, owner: Option<usize>, values: &[Value]) -> Outcome {
    match total {
        Total::Amount(kind) => sum(kind, values),
        Total::Loose(family) => sum_sized(Sized { family, owner }, values),
        Total::Owned(family, _) => sum_sized(Sized { family, owner }, values),
    }
}

fn sum_sized(sized: Sized, values: &[Value]) -> Outcome {
    sized_outcome(sized, sum(Amount::Number, &bases(values)))
}

fn strict_value(strictly: Strictly, values: &[Value]) -> Outcome {
    match strictly {
        Strictly::Apply(operator) => apply_bases(operator, values),
        Strictly::Sized(operator, sizing, owner) => apply_sized(operator, sizing, owner, values),
        Strictly::Literal(units, quantity, owner) => {
            measures::literal(scales(units, values), quantity, Some(owner))
        }
        Strictly::Magnitude(units, q, unit) => magnitude_in(scales(units, values), q, unit),
        Strictly::Given(units, sized, said) => read_said(said, units, values, sized),
        Strictly::Filter(elements) => Outcome::Value(Value::List(kept(elements, values))),
        Strictly::Sort(descending, elements) => sorted(descending, elements, values),
        Strictly::Sum(total, owner) => sum_of(total, owner, values),
        Strictly::Product(kind) => product(kind, values),
        Strictly::Unique => indices::unique(values),
        Strictly::Index => indices::index(values),
    }
}

/// 10.2: the outcome and the asked keys of a strict operator.
fn strict_outcome(
    hard: Option<Reason>,
    missing: bool,
    keys: Vec<Place>,
    strictly: Strictly,
    values: &[Value],
) -> Outcome {
    match hard {
        Some(reason) => Outcome::Veto(reason),
        None => {
            if missing {
                Outcome::Veto(Reason::Missing(keys))
            } else {
                strict_value(strictly, values)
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

fn strict_analysis(s: Strict, strictly: Strictly) -> Analysis {
    let outcome = strict_outcome(s.hard, s.missing, s.keys, strictly, &s.values);
    analysis(outcome, s.open, strict_asked(s.definitive, s.asked))
}

/// What a walk over the operands of a term concludes.
fn conclude(table: &Table, term: &Term, reads: &[Read]) -> Analysis {
    match term {
        Term::Primitive(operator, _) => strict_analysis(
            strict_all(&table.entries, reads),
            Strictly::Apply(*operator),
        ),
        Term::Sized(operator, _, sizing) => strict_analysis(
            strict_all(&table.entries, reads),
            Strictly::Sized(*operator, *sizing, None),
        ),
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
    let walked = walk_operands(layout, table, mode, Operands::Terms(frame, terms), walk);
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
pub fn definition_at(program: &Program, table: &Table, frame: usize) -> usize {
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

/// 7.9: a variable.
fn variable(layout: &Layout, table: &Table, bound: &Bound) -> Step {
    match bound {
        Bound::Ready(value) => alone(settled(value.clone())),
        Bound::Place(place) => following(layout, table, *place),
    }
}

/// The instance that a term has as its value.
fn instance_of(outcome: &Outcome) -> Option<usize> {
    match outcome {
        Outcome::Value(Value::Item(Item::Instance(instance))) => Some(*instance),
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

/// 7.8: the analysis of a parameter without a request value.
fn absent(parameter: &Parameter, frame: usize) -> Analysis {
    if parameter.declared.list.is_some() {
        settled(Value::List(Vec::new()))
    } else {
        unprovided(Place {
            frame,
            term: parameter.term,
        })
    }
}

/// A request value, and the request's offset.
#[derive(Clone, Copy)]
struct Said<'a> {
    value: &'a Given,
    offset: i64,
}

fn read_said(said: Said, units: Units, values: &[Value], sized: Sized) -> Outcome {
    let reader = Reader {
        sized,
        offset: said.offset,
    };
    measures::given(scales(units, values), reader, said.value)
}

/// A request value that needs no scale of an owner.
fn read_value(said: Said, families: &[Family], sized: Sized) -> Step {
    match said.value {
        Given::Rows(_) => Step::Rows,
        _ => alone(analysis(
            read_said(said, no_units(families, sized.family), &[], sized),
            Vec::new(),
            Vec::new(),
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
    match instance_of(&table.entries[head].analysis.outcome) {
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
            read_given(plan, table, parameter, frame, said, state)
        }
    }
}

/// 7.8, 10.3: the place of the request value of a parameter.
fn given(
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
    source: Source,
    state: State,
) -> Step {
    match find(layout, table, source.place) {
        None => Step::Need(source.place, State::Start),
        Some(entry) => {
            let raw = Raw {
                analysis: table.entries[entry].analysis.clone(),
                reads: with_read(Vec::new(), entry, true),
                provided: source.provided,
            };
            refine(layout, table, parameter, place, raw, state)
        }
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
    let d = definition_at(program, table, place.frame);
    let parameter = parameter_of(&program.definitions, d, x);
    let source = source(program, request, table, place, parameter, x);
    refine_term(&plan.layout, table, parameter, place, source, state)
}

// Lists (7.10)

/// What a list operator concludes, after its list, from the analysis over the elements.
fn conclude_list(table: &Table, list: usize, rest: &Analysis, reads: &[Read]) -> Step {
    Step::Done(Conclusion {
        analysis: dependent(&table.entries[list].analysis, rest),
        reads: append_reads(with_read(Vec::new(), list, true), reads),
    })
}

/// The owner of a sum: the entry of its path, and the instance it is (7.10).
#[derive(Clone, Copy)]
struct Owner {
    head: Option<usize>,
    owner: Option<usize>,
}

/// What depends on the owner.
fn owned_rest(table: &Table, owner: Owner, rest: Analysis) -> Analysis {
    match owner.head {
        None => rest,
        Some(head) => dependent(&table.entries[head].analysis, &rest),
    }
}

fn owned_reads(owner: Owner, reads: &[Read]) -> Vec<Read> {
    match owner.head {
        None => append_reads(Vec::new(), reads),
        Some(head) => append_reads(with_read(Vec::new(), head, true), reads),
    }
}

/// What the walk over the elements concludes.
fn conclude_elements(
    table: &Table,
    operator: ListOperator,
    owner: Owner,
    elements: &[Element],
    reads: &[Read],
) -> Analysis {
    match operator {
        ListOperator::Filter => strict_analysis(
            strict_all(&table.entries, reads),
            Strictly::Filter(elements),
        ),
        ListOperator::Sort(descending) => strict_analysis(
            strict_all(&table.entries, reads),
            Strictly::Sort(descending, elements),
        ),
        ListOperator::Sum(total) => strict_analysis(
            strict_all(&table.entries, reads),
            Strictly::Sum(total, owner.owner),
        ),
        ListOperator::Product(kind) => {
            strict_analysis(strict_all(&table.entries, reads), Strictly::Product(kind))
        }
        ListOperator::Junction(absorbing) => junction_analysis(absorbing, &table.entries, reads),
        ListOperator::Unique => {
            strict_analysis(strict_all(&table.entries, reads), Strictly::Unique)
        }
        ListOperator::Index => strict_analysis(strict_all(&table.entries, reads), Strictly::Index),
        _ => panic!("BUG: the list operator has no walk"),
    }
}

fn mode_of(operator: ListOperator) -> Mode {
    match operator {
        ListOperator::Junction(absorbing) => Mode::Junction(absorbing),
        _ => Mode::Strict,
    }
}

fn walk_elements(
    layout: &Layout,
    table: &Table,
    each: Each,
    owner: Owner,
    list: usize,
    elements: &[Element],
    state: Elements,
) -> Step {
    let operands = Operands::Frames(state.first, elements.len(), each.body);
    let walked = walk_operands(layout, table, mode_of(each.operator), operands, state.walk);
    match walked.need {
        Some(place) => Step::Need(
            place,
            State::Elements(Elements {
                first: state.first,
                walk: walked.walk,
                choosing: state.choosing,
            }),
        ),
        None => conclude_list(
            table,
            list,
            &owned_rest(
                table,
                owner,
                conclude_elements(table, each.operator, owner, elements, &walked.walk.reads),
            ),
            &owned_reads(owner, &walked.walk.reads),
        ),
    }
}

/// 7.10: `find`.
fn find_element(
    layout: &Layout,
    table: &Table,
    y: usize,
    body: usize,
    list: usize,
    elements: &[Element],
    state: Elements,
) -> Step {
    let branches = Branches::Frames(state.first, elements.len(), body, y);
    let scanning = read_branches(layout, table, branches, state.choosing);
    match scanning.need {
        Some(place) => Step::Need(
            place,
            State::Elements(Elements {
                first: state.first,
                walk: state.walk,
                choosing: scanning.choosing,
            }),
        ),
        None => match scanning.choosing.end {
            Some(end) => conclude_list(
                table,
                list,
                &fold_branches(table, &scanning.choosing.unsettled, end),
                &scanning.choosing.reads,
            ),
            None => panic!("BUG: a choice ends without an end"),
        },
    }
}

/// A sum whose owner is read before its elements.
fn owned_elements(
    layout: &Layout,
    table: &Table,
    each: Each,
    place: Place,
    list: usize,
    elements: &[Element],
    state: Elements,
) -> Step {
    match find(layout, table, place) {
        None => Step::Need(place, State::Elements(state)),
        Some(head) => match instance_of(&table.entries[head].analysis.outcome) {
            None => conclude_list(
                table,
                list,
                &table.entries[head].analysis,
                &with_read(Vec::new(), head, true),
            ),
            Some(w) => {
                let owner = Owner {
                    head: Some(head),
                    owner: Some(w),
                };
                walk_elements(layout, table, each, owner, list, elements, state)
            }
        },
    }
}

/// The term of the owner of a sum.
fn total_owner(operator: ListOperator) -> Option<usize> {
    match operator {
        ListOperator::Sum(Total::Owned(_, e)) => Some(e),
        _ => None,
    }
}

fn walk_of_elements(
    layout: &Layout,
    table: &Table,
    each: Each,
    frame: usize,
    list: usize,
    elements: &[Element],
    state: Elements,
) -> Step {
    match place_in(frame, total_owner(each.operator)) {
        None => {
            let none = Owner {
                head: None,
                owner: None,
            };
            walk_elements(layout, table, each, none, list, elements, state)
        }
        Some(place) => owned_elements(layout, table, each, place, list, elements, state),
    }
}

/// A list operator whose frames are made.
fn each_element(
    layout: &Layout,
    table: &Table,
    each: Each,
    frame: usize,
    list: usize,
    elements: &[Element],
    state: Elements,
) -> Step {
    match each.operator {
        ListOperator::Map => conclude_list(
            table,
            list,
            &settled(Value::List(mapped(state.first, elements.len(), each.body))),
            &state.walk.reads,
        ),
        ListOperator::Find(y) => find_element(layout, table, y, each.body, list, elements, state),
        _ => walk_of_elements(layout, table, each, frame, list, elements, state),
    }
}

fn elements_from(first: usize) -> Elements {
    Elements {
        first,
        walk: no_operands(),
        choosing: no_branches(),
    }
}

/// A list operator that is begun: it needs frames, unless the list is empty.
fn each_begun(
    layout: &Layout,
    table: &Table,
    each: Each,
    frame: usize,
    list: usize,
    elements: &[Element],
) -> Step {
    if elements.is_empty() {
        each_element(layout, table, each, frame, list, elements, elements_from(0))
    } else {
        Step::Elements(each.scope, copied(elements))
    }
}

/// A list operator with the value of its list.
fn each_of(
    layout: &Layout,
    table: &Table,
    each: Each,
    frame: usize,
    list: usize,
    elements: &[Element],
    state: State,
) -> Step {
    match state {
        State::Start => each_begun(layout, table, each, frame, list, elements),
        State::Elements(state) => each_element(layout, table, each, frame, list, elements, state),
        _ => panic!("BUG: the state is not of a list operator"),
    }
}

/// 7.10, 10.3: a list operator.
fn each_list(layout: &Layout, table: &Table, each: Each, operand: Place, state: State) -> Step {
    match find(layout, table, operand) {
        None => Step::Need(operand, state),
        Some(list) => match &table.entries[list].analysis.outcome {
            Outcome::Value(Value::List(elements)) => {
                each_of(layout, table, each, operand.frame, list, elements, state)
            }
            _ => Step::Done(Conclusion {
                analysis: table.entries[list].analysis.clone(),
                reads: with_read(Vec::new(), list, true),
            }),
        },
    }
}

/// An element of a list, which is forced.
fn force(layout: &Layout, table: &Table, list: usize, element: &Element) -> Step {
    match element {
        Element::Ready(item) => conclude_list(
            table,
            list,
            &settled(Value::Item(item.clone())),
            &no_operands().reads,
        ),
        Element::Place(place) => project_field(layout, table, list, *place),
    }
}

fn force_end(
    layout: &Layout,
    table: &Table,
    last: bool,
    list: usize,
    elements: &[Element],
) -> Step {
    if elements.is_empty() {
        conclude_list(
            table,
            list,
            &fixed(Reason::Computation(Message::ListEmpty)),
            &no_operands().reads,
        )
    } else {
        force(
            layout,
            table,
            list,
            &elements[end_index(last, elements.len())],
        )
    }
}

fn end_index(last: bool, count: usize) -> usize {
    if last {
        count - 1
    } else {
        0
    }
}

/// 7.10, 10.3: `first` and `last`.
fn end(layout: &Layout, table: &Table, last: bool, operand: Place) -> Step {
    match find(layout, table, operand) {
        None => Step::Need(operand, State::Start),
        Some(list) => match &table.entries[list].analysis.outcome {
            Outcome::Value(Value::List(elements)) => force_end(layout, table, last, list, elements),
            _ => Step::Done(Conclusion {
                analysis: table.entries[list].analysis.clone(),
                reads: with_read(Vec::new(), list, true),
            }),
        },
    }
}

// Measures (7.11)

/// The analysis of a place that is read first, when it has no value to go on with.
fn copied_head(table: &Table, head: usize) -> Step {
    Step::Done(Conclusion {
        analysis: table.entries[head].analysis.clone(),
        reads: with_read(Vec::new(), head, true),
    })
}

/// The walk over operands that depend on a place.
fn headed_walk(state: State) -> Walk {
    match state {
        State::Start => no_operands(),
        State::Headed(walk) => walk,
        _ => panic!("BUG: the state is not of operands that depend on a place"),
    }
}

fn walk_headed(
    layout: &Layout,
    table: &Table,
    head: usize,
    operands: Operands,
    strictly: Strictly,
    walk: Walk,
) -> Step {
    let walked = walk_operands(layout, table, Mode::Strict, operands, walk);
    match walked.need {
        Some(place) => Step::Need(place, State::Headed(walked.walk)),
        None => conclude_list(
            table,
            head,
            &strict_analysis(strict_all(&table.entries, &walked.walk.reads), strictly),
            &walked.walk.reads,
        ),
    }
}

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
fn quantity(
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

/// The frame of an owner, and the terms of the scales of units in it.
struct OwnerTerms {
    frame: usize,
    terms: Vec<usize>,
}

fn owner_terms(
    program: &Program,
    table: &Table,
    family: usize,
    units: &[usize],
    owner: Option<usize>,
) -> OwnerTerms {
    match owner {
        None => OwnerTerms {
            frame: 0,
            terms: Vec::new(),
        },
        Some(w) => OwnerTerms {
            frame: w,
            terms: scale_terms(
                &program.families[family],
                definition_at(program, table, w),
                units,
            ),
        },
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
    let units = unit_alone(&program.families[magnitude.family], magnitude.unit);
    let owner = owner_terms(program, table, magnitude.family, &units, measure.owner);
    let all = Units {
        families: &program.families,
        family: magnitude.family,
        units: &units,
    };
    walk_headed(
        layout,
        table,
        head,
        Operands::Terms(owner.frame, &owner.terms),
        Strictly::Magnitude(all, &measure.magnitude, magnitude.unit),
        headed_walk(state),
    )
}

/// 7.11, 10.3: the magnitude of a measure in a unit.
fn magnitude(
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
struct Fresh<'a> {
    operator: Operator,
    operands: &'a [usize],
    sizing: Sizing,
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
fn sized(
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

/// The rule of a place (7, 10.3), from where it is.
fn step(plan: &Plan, request: &Request, table: &Table, place: Place, state: State) -> Step {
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
        analysis: settled(Value::Item(Item::Instance(table.frames.len() - 1))),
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
        analysis: settled(Value::List(row_elements(first, count))),
        reads: Vec::new(),
    }
}

/// 7.8: the rows of the request value at a place.
fn read_rows(plan: &Plan, request: &Request, mut machine: Machine, place: Place) -> Machine {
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
) -> Machine {
    let first = machine.table.frames.len();
    machine.table = add_elements(plan, machine.table, place, scope, elements);
    machine.current = Task {
        place,
        state: State::Elements(elements_from(first)),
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
        Step::Rows => read_rows(plan, request, machine, place),
        Step::Refine(scope, value) => check_value(plan, machine, place, scope, value),
        Step::Elements(scope, elements) => begin_elements(plan, machine, place, scope, &elements),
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
