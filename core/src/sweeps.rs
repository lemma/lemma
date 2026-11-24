//! Change points (`CORE.md` 10.4).

use crate::answers::{Answer, Element, End, Entry, Item, Outcome, Place, Read, Value};
use crate::calendar::{is_valid_date, shift_micros, span_micros, Date};
use crate::checking::{field_count, field_term};
use crate::dates::compare_dates;
use crate::evaluation::{definition_at, evaluate};
use crate::frames::root_table;
use crate::lists::copied;
use crate::planning::Plan;
use crate::primitives::{is_greater, is_less};
use crate::programs::{Operator, Program, Request, Term};
use crate::tables::Table;

// The swept places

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
    }
}

/// Sweeps what the value of a swept entry holds.
fn sweep_entry(plan: &Plan, request: &Request, sweeping: Sweeping, i: usize) -> Sweeping {
    let outcome = sweeping.table.entries[sweeping.swept[i]]
        .analysis
        .outcome
        .clone();
    sweep_outcome(plan, request, sweeping, &outcome)
}

/// An answer for the swept places (10.4): its results are the swept entries.
fn sweep(plan: &Plan, request: &Request) -> Answer {
    let start = Sweeping {
        table: root_table(plan),
        swept: Vec::new(),
        marks: Vec::new(),
    };
    let mut all = sweep_outlets(plan, request, start);
    let mut i = 0;
    while i < all.swept.len() {
        all = sweep_entry(plan, request, all, i);
        i += 1;
    }
    Answer {
        frames: all.table.frames,
        entries: all.table.entries,
        outlets: all.swept,
    }
}

// How entries depend on the instant

/// How an entry depends on the request's instant: not at all, by being it, or by steps.
#[derive(Clone, Copy)]
pub enum Dependence {
    Independent,
    Clock,
    Steps,
}

fn is_clock(dependence: Dependence) -> bool {
    matches!(dependence, Dependence::Clock)
}

fn is_independent(dependence: Dependence) -> bool {
    matches!(dependence, Dependence::Independent)
}

fn read_dependence(dependences: &[Dependence], reads: &[Read], i: usize) -> Dependence {
    dependences[reads[i].entry]
}

/// Some entry that is read is the instant.
fn reads_clock(dependences: &[Dependence], reads: &[Read]) -> bool {
    let mut any = false;
    let mut i = 0;
    while i < reads.len() && !any {
        any = is_clock(read_dependence(dependences, reads, i));
        i += 1;
    }
    any
}

/// Some entry that is read depends on the instant.
fn reads_dependent(dependences: &[Dependence], reads: &[Read]) -> bool {
    let mut any = false;
    let mut i = 0;
    while i < reads.len() && !any {
        any = !is_independent(read_dependence(dependences, reads, i));
        i += 1;
    }
    any
}

/// The first of two entries that are read is the instant, and the second does not depend on it.
fn is_clock_first(dependences: &[Dependence], reads: &[Read]) -> bool {
    reads.len() == 2
        && is_clock(read_dependence(dependences, reads, 0))
        && is_independent(read_dependence(dependences, reads, 1))
}

fn is_clock_second(dependences: &[Dependence], reads: &[Read]) -> bool {
    reads.len() == 2
        && is_independent(read_dependence(dependences, reads, 0))
        && is_clock(read_dependence(dependences, reads, 1))
}

fn is_comparison(operator: Operator) -> bool {
    matches!(
        operator,
        Operator::Less | Operator::AtMost | Operator::Greater | Operator::AtLeast | Operator::Is
    )
}

fn is_member(operator: Operator) -> bool {
    matches!(operator, Operator::Member)
}

/// The entry is a boundary occurrence (10.4).
fn is_boundary(operator: Operator, dependences: &[Dependence], reads: &[Read]) -> bool {
    (is_comparison(operator)
        && (is_clock_first(dependences, reads) || is_clock_second(dependences, reads)))
        || (is_member(operator) && is_clock_first(dependences, reads))
}

/// The dependence of an entry that only depends by what it reads; none when it is unsegmented.
fn passed(dependences: &[Dependence], reads: &[Read]) -> Option<Dependence> {
    if reads_clock(dependences, reads) {
        None
    } else if reads_dependent(dependences, reads) {
        Some(Dependence::Steps)
    } else {
        Some(Dependence::Independent)
    }
}

fn implicit_dependence(dependences: &[Dependence], reads: &[Read]) -> Option<Dependence> {
    if reads_clock(dependences, reads) {
        Some(Dependence::Clock)
    } else {
        passed(dependences, reads)
    }
}

fn primitive_dependence(
    operator: Operator,
    dependences: &[Dependence],
    reads: &[Read],
) -> Option<Dependence> {
    if is_boundary(operator, dependences, reads) {
        Some(Dependence::Steps)
    } else {
        passed(dependences, reads)
    }
}

fn entry_dependence(
    program: &Program,
    entry: &Entry,
    dependences: &[Dependence],
) -> Option<Dependence> {
    match &program.terms[entry.place.term].term {
        Term::Instant => Some(Dependence::Clock),
        Term::Implicit(_) => implicit_dependence(dependences, &entry.reads),
        Term::Primitive(operator, _) => primitive_dependence(*operator, dependences, &entry.reads),
        _ => passed(dependences, &entry.reads),
    }
}

fn with_dependence(
    mut dependences: Vec<Dependence>,
    dependence: Option<Dependence>,
) -> Option<Vec<Dependence>> {
    match dependence {
        None => None,
        Some(dependence) => {
            dependences.push(dependence);
            Some(dependences)
        }
    }
}

fn next_dependence(
    program: &Program,
    entries: &[Entry],
    dependences: Option<Vec<Dependence>>,
    i: usize,
) -> Option<Vec<Dependence>> {
    match dependences {
        None => None,
        Some(all) => {
            let dependence = entry_dependence(program, &entries[i], &all);
            with_dependence(all, dependence)
        }
    }
}

/// How every entry depends on the instant; none when one is unsegmented.
fn entry_dependences(program: &Program, entries: &[Entry]) -> Option<Vec<Dependence>> {
    let mut all = Some(Vec::new());
    let mut i = 0;
    while i < entries.len() {
        all = next_dependence(program, entries, all, i);
        i += 1;
    }
    all
}

fn is_swept_clock(dependences: &[Dependence], swept: &[usize], i: usize) -> bool {
    is_clock(dependences[swept[i]])
}

/// Some swept entry is the instant.
fn sweeps_clock(dependences: &[Dependence], swept: &[usize]) -> bool {
    let mut any = false;
    let mut i = 0;
    while i < swept.len() && !any {
        any = is_swept_clock(dependences, swept, i);
        i += 1;
    }
    any
}

// Boundaries

/// The earlier of two dates, when there are any.
fn earlier(a: Option<Date>, b: Option<Date>) -> Option<Date> {
    match a {
        None => b,
        Some(a) => Some(earlier_than(a, b)),
    }
}

fn earlier_than(a: Date, b: Option<Date>) -> Date {
    match b {
        None => a,
        Some(b) => {
            if is_less(compare_dates(b, a)) {
                b
            } else {
                a
            }
        }
    }
}

/// The date, in the offset of the instant, when it is after the instant.
fn after(instant: Date, date: Date) -> Option<Date> {
    if is_greater(compare_dates(date, instant)) {
        shift_micros(instant, span_micros(instant, date))
    } else {
        None
    }
}

/// The instant that follows a date, in the offset of the instant, when the date is at or after the
/// instant.
fn past(instant: Date, date: Date) -> Option<Date> {
    if is_less(compare_dates(date, instant)) {
        None
    } else {
        following(shift_micros(instant, span_micros(instant, date)))
    }
}

fn following(date: Option<Date>) -> Option<Date> {
    match date {
        None => None,
        Some(date) => shift_micros(date, 1),
    }
}

/// The earliest boundary of a comparison with a date, the instant being its first operand or its
/// second.
fn comparison_boundary(operator: Operator, first: bool, instant: Date, date: Date) -> Option<Date> {
    match operator {
        Operator::Less => boundary_at(first, instant, date),
        Operator::AtLeast => boundary_at(first, instant, date),
        Operator::Greater => boundary_at(!first, instant, date),
        Operator::AtMost => boundary_at(!first, instant, date),
        _ => earlier(after(instant, date), past(instant, date)),
    }
}

/// The boundary is the date, or the instant that follows it.
fn boundary_at(itself: bool, instant: Date, date: Date) -> Option<Date> {
    if itself {
        after(instant, date)
    } else {
        past(instant, date)
    }
}

/// The earliest boundary of a comparison with an outcome.
fn outcome_boundary(
    operator: Operator,
    first: bool,
    instant: Date,
    outcome: &Outcome,
) -> Option<Date> {
    match outcome {
        Outcome::Value(Value::Item(Item::Date(date))) => {
            comparison_boundary(operator, first, instant, *date)
        }
        _ => None,
    }
}

fn range_boundary(instant: Date, lower: &End, upper: &End) -> Option<Date> {
    earlier(end_boundary(instant, lower), end_boundary(instant, upper))
}

fn end_boundary(instant: Date, end: &End) -> Option<Date> {
    match end {
        End::Date(date) => after(instant, *date),
        _ => None,
    }
}

/// The earliest boundary of a membership.
fn member_boundary(instant: Date, outcome: &Outcome) -> Option<Date> {
    match outcome {
        Outcome::Value(Value::Item(Item::Range(range))) => {
            range_boundary(instant, &range.lower, &range.upper)
        }
        _ => None,
    }
}

fn first_boundary(
    operator: Operator,
    instant: Date,
    entries: &[Entry],
    reads: &[Read],
) -> Option<Date> {
    let outcome = &entries[reads[1].entry].analysis.outcome;
    if is_member(operator) {
        member_boundary(instant, outcome)
    } else {
        outcome_boundary(operator, true, instant, outcome)
    }
}

/// The earliest boundary of a boundary occurrence (10.4) after the instant.
fn boundary(
    operator: Operator,
    instant: Date,
    entries: &[Entry],
    reads: &[Read],
    dependences: &[Dependence],
) -> Option<Date> {
    if is_clock_first(dependences, reads) {
        first_boundary(operator, instant, entries, reads)
    } else {
        outcome_boundary(
            operator,
            false,
            instant,
            &entries[reads[0].entry].analysis.outcome,
        )
    }
}

fn primitive_boundary(
    operator: Operator,
    instant: Date,
    entries: &[Entry],
    reads: &[Read],
    dependences: &[Dependence],
) -> Option<Date> {
    if is_boundary(operator, dependences, reads) {
        boundary(operator, instant, entries, reads, dependences)
    } else {
        None
    }
}

fn entry_boundary(
    program: &Program,
    instant: Date,
    entries: &[Entry],
    dependences: &[Dependence],
    i: usize,
) -> Option<Date> {
    match &program.terms[entries[i].place.term].term {
        Term::Primitive(operator, _) => {
            primitive_boundary(*operator, instant, entries, &entries[i].reads, dependences)
        }
        _ => None,
    }
}

/// The earliest boundary after the instant.
fn next_boundary(
    program: &Program,
    instant: Date,
    entries: &[Entry],
    dependences: &[Dependence],
) -> Option<Date> {
    let mut next = None;
    let mut i = 0;
    while i < entries.len() {
        next = earlier(
            next,
            entry_boundary(program, instant, entries, dependences, i),
        );
        i += 1;
    }
    next
}

// Segments

/// A part of a period in which nothing changes: where it starts, and the answer for it.
pub struct Segment {
    pub from: Date,
    pub answer: Answer,
}

/// Why a period has no segments.
#[derive(Clone, Copy)]
pub enum Refusal {
    /// Something depends on the instant, and not by steps.
    Unsegmented,
    /// There are more segments than the limit.
    TooMany,
    /// The end of the period is no date.
    Until,
}

/// The segments of a period so far, and where the next one starts.
struct Segments {
    request: Request,
    segments: Vec<Segment>,
    refusal: Option<Refusal>,
    running: bool,
}

pub enum ChangePoints {
    Segments(Vec<Segment>),
    Refused(Refusal),
}

fn refused(mut all: Segments, refusal: Refusal) -> Segments {
    all.refusal = Some(refusal);
    all.running = false;
    all
}

fn with_segment(mut all: Segments, answer: Answer, next: Option<Date>) -> Segments {
    all.segments.push(Segment {
        from: all.request.instant,
        answer,
    });
    match next {
        None => all.running = false,
        Some(next) => all.request.instant = next,
    }
    all
}

/// The boundary, when it is before the end of the period.
fn before(next: Option<Date>, until: Date) -> Option<Date> {
    if let Some(next) = next {
        return when_before(next, until);
    }
    None
}

fn when_before(next: Date, until: Date) -> Option<Date> {
    if is_less(compare_dates(next, until)) {
        Some(next)
    } else {
        None
    }
}

fn add_segment(
    plan: &Plan,
    until: Date,
    all: Segments,
    answer: Answer,
    dependences: &[Dependence],
) -> Segments {
    if sweeps_clock(dependences, &answer.outlets) {
        refused(all, Refusal::Unsegmented)
    } else {
        let next = next_boundary(
            &plan.program,
            all.request.instant,
            &answer.entries,
            dependences,
        );
        with_segment(all, answer, before(next, until))
    }
}

fn next_segment(plan: &Plan, until: Date, all: Segments) -> Segments {
    if all.segments.len() < plan.limits.segments {
        let answer = sweep(plan, &all.request);
        match entry_dependences(&plan.program, &answer.entries) {
            None => refused(all, Refusal::Unsegmented),
            Some(dependences) => add_segment(plan, until, all, answer, &dependences),
        }
    } else {
        refused(all, Refusal::TooMany)
    }
}

fn result(all: Segments) -> ChangePoints {
    match all.refusal {
        None => ChangePoints::Segments(all.segments),
        Some(refusal) => ChangePoints::Refused(refusal),
    }
}

fn segments_until(plan: &Plan, request: Request, until: Date) -> ChangePoints {
    let mut all = Segments {
        running: is_less(compare_dates(request.instant, until)),
        request,
        segments: Vec::new(),
        refusal: None,
    };
    while all.running {
        all = next_segment(plan, until, all);
    }
    result(all)
}

/// The segments of the period from the request's instant to a date (10.4).
pub fn change_points(plan: &Plan, request: Request, until: Date) -> ChangePoints {
    if is_valid_date(until) {
        segments_until(plan, request, until)
    } else {
        ChangePoints::Refused(Refusal::Until)
    }
}
