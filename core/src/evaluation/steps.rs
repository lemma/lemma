//! How a rule goes on: what it reads, and what it concludes (`CORE.md` 7, 10.3).

use crate::evaluation::analyses::{analysis, dependent, junction_analysis, strict_all, Strict};
use crate::evaluation::answer::Read;
use crate::evaluation::choices::Choosing;
use crate::evaluation::folds::{product, sum};
use crate::evaluation::indices;
use crate::evaluation::lists::{kept, sorted};
use crate::evaluation::measures;
use crate::evaluation::measures::{
    apply_bases, apply_sized, bases, magnitude_in, sized_outcome, Reader, Scales, Sized,
};
use crate::evaluation::request::Given;
use crate::evaluation::table::{find, with_read, Conclusion, Table};
use crate::evaluation::values::{Analysis, Element, Item, Outcome, Place, Reason, Value};
use crate::evaluation::walks::{no_operands, walk_operands, Mode, Operands, Walk};
use crate::ir::program::{
    Amount, Application, Definition, Family, Operator, Parameter, Program, Quantity, Sizing, Term,
    Total,
};
use crate::ir::queries::definition_of;
use crate::math::rationals::Rational;
use crate::planning::layout::Layout;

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

pub fn alone(analysis: Analysis) -> Step {
    Step::Done(Conclusion {
        analysis,
        reads: Vec::new(),
    })
}

/// The dynamic units of a family whose scales are read, in order.
#[derive(Clone, Copy)]
pub struct Units<'a> {
    pub families: &'a [Family],
    pub family: usize,
    pub units: &'a [usize],
}

pub fn no_units(families: &[Family], family: usize) -> Units<'_> {
    Units {
        families,
        family,
        units: &[],
    }
}

pub fn scales<'a>(units: Units<'a>, values: &'a [Value]) -> Scales<'a> {
    Scales {
        families: units.families,
        family: units.family,
        units: units.units,
        values,
    }
}

/// What a strict operator makes of the values of its operands.
#[derive(Clone, Copy)]
pub enum Strictly<'a> {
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

pub fn strict_asked(definitive: bool, asked: Vec<Place>) -> Vec<Place> {
    if definitive {
        Vec::new()
    } else {
        asked
    }
}

pub fn strict_analysis(s: Strict, strictly: Strictly) -> Analysis {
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
pub fn operands(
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
pub fn walk_of(state: State) -> Walk {
    match state {
        State::Start => no_operands(),
        State::Walk(walk) => walk,
        _ => panic!("BUG: the state is not of a walk"),
    }
}

/// 10.3: the analysis of another place.
pub fn following(layout: &Layout, table: &Table, place: Place) -> Step {
    match find(layout, table, place) {
        None => Step::Need(place, State::Start),
        Some(entry) => Step::Done(Conclusion {
            analysis: table.entries[entry].analysis.clone(),
            reads: with_read(Vec::new(), entry, true),
        }),
    }
}

/// The definition of the instance of a frame.
pub fn definition_at(program: &Program, table: &Table, frame: usize) -> usize {
    match definition_of(program.scopes[table.frames[frame].scope]) {
        None => panic!("BUG: a frame without a definition is read"),
        Some(d) => d,
    }
}

/// The instance that a term has as its value.
pub fn instance_of(outcome: &Outcome) -> Option<usize> {
    match outcome {
        Outcome::Value(Value::Item(Item::Instance(instance))) => Some(*instance),
        _ => None,
    }
}

pub fn project_field(layout: &Layout, table: &Table, operand: usize, place: Place) -> Step {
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

/// The application that makes the instance of a frame.
pub fn application_at(program: &Program, e: usize) -> &Application {
    match &program.terms[e].term {
        Term::Apply(application) => application,
        _ => panic!("BUG: an instance is not made by an application"),
    }
}

/// A term in a frame, when there is one.
pub fn place_in(frame: usize, term: Option<usize>) -> Option<Place> {
    if let Some(term) = term {
        return Some(Place { frame, term });
    }
    None
}

/// A request value, and the request's offset.
#[derive(Clone, Copy)]
pub struct Said<'a> {
    pub value: &'a Given,
    pub offset: i64,
}

pub fn read_said(said: Said, units: Units, values: &[Value], sized: Sized) -> Outcome {
    let reader = Reader {
        sized,
        offset: said.offset,
    };
    measures::given(scales(units, values), reader, said.value)
}

fn append_read(reads: Vec<Read>, more: &[Read], i: usize) -> Vec<Read> {
    with_read(reads, more[i].entry, more[i].demanded)
}

pub fn append_reads(reads: Vec<Read>, more: &[Read]) -> Vec<Read> {
    let mut all = reads;
    let mut i = 0;
    while i < more.len() {
        all = append_read(all, more, i);
        i += 1;
    }
    all
}

pub fn parameter_of(definitions: &[Definition], d: usize, x: usize) -> &Parameter {
    &definitions[d].parameters[x]
}

/// What a list operator concludes, after its list, from the analysis over the elements.
pub fn conclude_list(table: &Table, list: usize, rest: &Analysis, reads: &[Read]) -> Step {
    Step::Done(Conclusion {
        analysis: dependent(&table.entries[list].analysis, rest),
        reads: append_reads(with_read(Vec::new(), list, true), reads),
    })
}

/// The analysis of a place that is read first, when it has no value to go on with.
pub fn copied_head(table: &Table, head: usize) -> Step {
    Step::Done(Conclusion {
        analysis: table.entries[head].analysis.clone(),
        reads: with_read(Vec::new(), head, true),
    })
}

/// The walk over operands that depend on a place.
pub fn headed_walk(state: State) -> Walk {
    match state {
        State::Start => no_operands(),
        State::Headed(walk) => walk,
        _ => panic!("BUG: the state is not of operands that depend on a place"),
    }
}

pub fn walk_headed(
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
