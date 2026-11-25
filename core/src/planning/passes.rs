//! The passes of the bound (`CORE.md` 6.6): what is counted of the elements of lists.

use crate::ir::program::{
    Application, Branch, Each, ListOperator, Node, Operator, Program, Scope, Term,
};
use crate::ir::queries::{field_term, find_field, variable_count};
use crate::ir::types::{instance_count, length};
use crate::math::loops::all;
use crate::math::vectors::pushed;

/// What is counted: the frames of every scope; and of every term, in the frames of its scope, the
/// lengths of the lists that are its values, and how often one instance is its value or an
/// element of it.
pub struct Counts {
    pub frames: Vec<Option<usize>>,
    pub lengths: Vec<Option<usize>>,
    pub uses: Vec<Option<usize>>,
}

/// The product of two numbers, when it is not too large for one.
fn product(a: Option<usize>, b: Option<usize>) -> Option<usize> {
    match b {
        None => beyond(a),
        Some(b) => times(a, b),
    }
}

/// A number times one that is too large.
fn beyond(a: Option<usize>) -> Option<usize> {
    match a {
        None => None,
        Some(a) => zero(a),
    }
}

fn zero(a: usize) -> Option<usize> {
    if a == 0 {
        Some(0)
    } else {
        None
    }
}

/// The least of two numbers.
fn least(a: Option<usize>, b: Option<usize>) -> Option<usize> {
    match a {
        None => b,
        Some(a) => least_of(a, b),
    }
}

fn least_of(a: usize, b: Option<usize>) -> Option<usize> {
    match b {
        None => Some(a),
        Some(b) => Some(a.min(b)),
    }
}

// Before the passes

fn frames_at(program: &Program, frames: &[Option<usize>], e: usize) -> Option<usize> {
    frames[program.terms[e].scope]
}

/// The most that the lengths of a term are, by its type.
fn length_limit(program: &Program, frames: &[Option<usize>], e: usize) -> Option<usize> {
    times(frames_at(program, frames, e), length(&program.terms[e].ty))
}

/// The most that the uses of a term are, by its type.
fn use_limit(program: &Program, frames: &[Option<usize>], e: usize) -> Option<usize> {
    times(
        frames_at(program, frames, e),
        instance_count(&program.terms[e].ty),
    )
}

fn length_limits(program: &Program, frames: &[Option<usize>]) -> Vec<Option<usize>> {
    let mut all = Vec::new();
    let mut e = 0;
    while e < program.terms.len() {
        all = pushed(all, length_limit(program, frames, e));
        e += 1;
    }
    all
}

fn use_limits(program: &Program, frames: &[Option<usize>]) -> Vec<Option<usize>> {
    let mut all = Vec::new();
    let mut e = 0;
    while e < program.terms.len() {
        all = pushed(all, use_limit(program, frames, e));
        e += 1;
    }
    all
}

fn first_counts(program: &Program, frames: Vec<Option<usize>>) -> Counts {
    let lengths = length_limits(program, &frames);
    let uses = use_limits(program, &frames);
    Counts {
        frames,
        lengths,
        uses,
    }
}

// The arguments

pub fn no_numbers(count: usize) -> Vec<Option<usize>> {
    let mut all = Vec::new();
    let mut i = 0;
    while i < count {
        all.push(Some(0));
        i += 1;
    }
    all
}

/// The own term of the parameter that an argument binds.
fn bound_term(program: &Program, application: &Application, i: usize) -> usize {
    let x = application.arguments[i].parameter;
    program.definitions[application.definition].parameters[x].term
}

fn with_more(mut all: Vec<Option<usize>>, i: usize, more: Option<usize>) -> Vec<Option<usize>> {
    let sum = plus(all[i], more);
    all[i] = sum;
    all
}

fn with_argument(
    program: &Program,
    application: &Application,
    numbers: &[Option<usize>],
    i: usize,
    sums: Vec<Option<usize>>,
) -> Vec<Option<usize>> {
    with_more(
        sums,
        bound_term(program, application, i),
        numbers[application.arguments[i].term],
    )
}

fn with_arguments(
    program: &Program,
    application: &Application,
    numbers: &[Option<usize>],
    sums: Vec<Option<usize>>,
) -> Vec<Option<usize>> {
    let mut all = sums;
    let mut i = 0;
    while i < application.arguments.len() {
        all = with_argument(program, application, numbers, i, all);
        i += 1;
    }
    all
}

fn with_arguments_of(
    program: &Program,
    numbers: &[Option<usize>],
    e: usize,
    sums: Vec<Option<usize>>,
) -> Vec<Option<usize>> {
    match &program.terms[e].term {
        Term::Apply(application) => with_arguments(program, application, numbers, sums),
        _ => sums,
    }
}

/// For the own term of every parameter, the sum of the numbers of the arguments that bind it.
fn argument_sums(program: &Program, numbers: &[Option<usize>]) -> Vec<Option<usize>> {
    let mut all = no_numbers(program.terms.len());
    let mut e = 0;
    while e < program.terms.len() {
        all = with_arguments_of(program, numbers, e, all);
        e += 1;
    }
    all
}

// The rules

/// What the rules of the lengths and of the uses read: the numbers of the terms before the pass,
/// their sums over the arguments of every parameter, and the uses of the terms.
#[derive(Clone, Copy)]
struct Flow<'a> {
    program: &'a Program,
    uses: &'a [Option<usize>],
    numbers: &'a [Option<usize>],
    sums: &'a [Option<usize>],
}

fn default_number(numbers: &[Option<usize>], default: Option<usize>) -> Option<usize> {
    match default {
        None => Some(0),
        Some(e) => numbers[e],
    }
}

/// A parameter before its predicates (7.8).
fn source_number(flow: Flow, d: usize, x: usize) -> Option<usize> {
    let parameter = &flow.program.definitions[d].parameters[x];
    plus(
        plus(
            flow.numbers[parameter.given],
            default_number(flow.numbers, parameter.default),
        ),
        flow.sums[parameter.term],
    )
}

fn parameter_number(flow: Flow, e: usize, d: usize, x: usize) -> Option<usize> {
    if d < flow.program.definitions.len() && x < flow.program.definitions[d].parameters.len() {
        source_number(flow, d, x)
    } else {
        flow.numbers[e]
    }
}

/// The place of a parameter.
fn own_number(flow: Flow, e: usize, x: usize) -> Option<usize> {
    match flow.program.scopes[flow.program.terms[e].scope] {
        Scope::Definition(d) => parameter_number(flow, e, d, x),
        _ => flow.numbers[e],
    }
}

/// A field of the instance of a frame, in a scope with one frame for every instance.
fn field_number(flow: Flow, d: usize, l: usize) -> Option<usize> {
    flow.numbers[field_term(&flow.program.definitions[d], l)]
}

fn read_number(flow: Flow, e: usize, l: usize) -> Option<usize> {
    match flow.program.scopes[flow.program.terms[e].scope] {
        Scope::Root => flow.numbers[e],
        Scope::Definition(d) => field_number(flow, d, l),
        Scope::Provider(d) => field_number(flow, d, l),
        Scope::Predicate(d, _) => field_number(flow, d, l),
        Scope::Body(_, _) => flow.numbers[e],
    }
}

/// The list of a list operator.
fn list_of(node: &Node) -> usize {
    match &node.term {
        Term::Each(each) => each.list,
        _ => panic!("BUG: a body is not of a list operator"),
    }
}

/// The variable of a body: the element of its list operator, or one from outside.
fn element_number(flow: Flow, e: usize, operator: usize, k: usize) -> Option<usize> {
    let node = &flow.program.terms[operator];
    if k == variable_count(flow.program, node.scope) {
        flow.numbers[list_of(node)]
    } else {
        flow.numbers[e]
    }
}

/// A read of a variable.
fn binder_number(flow: Flow, e: usize, k: usize) -> Option<usize> {
    match flow.program.scopes[flow.program.terms[e].scope] {
        Scope::Predicate(d, x) => parameter_number(flow, e, d, x),
        Scope::Body(operator, _) => element_number(flow, e, operator, k),
        _ => flow.numbers[e],
    }
}

/// The field with a label, of the instances of a definition.
fn labelled_number(flow: Flow, definitions: &[usize], label: usize, i: usize) -> Option<usize> {
    let definition = &flow.program.definitions[definitions[i]];
    match find_field(definition, label) {
        None => panic!("BUG: a definition has no field with the label"),
        Some(l) => flow.numbers[field_term(definition, l)],
    }
}

fn labelled_numbers(flow: Flow, definitions: &[usize], label: usize) -> Option<usize> {
    let mut all = Some(0);
    let mut i = 0;
    while i < definitions.len() {
        all = plus(all, labelled_number(flow, definitions, label, i));
        i += 1;
    }
    all
}

fn branch_number(numbers: &[Option<usize>], branches: &[Branch], i: usize) -> Option<usize> {
    numbers[branches[i].body]
}

fn branch_numbers(numbers: &[Option<usize>], default: usize, branches: &[Branch]) -> Option<usize> {
    let mut all = numbers[default];
    let mut i = 0;
    while i < branches.len() {
        all = plus(all, branch_number(numbers, branches, i));
        i += 1;
    }
    all
}

fn part_number(numbers: &[Option<usize>], terms: &[usize], i: usize) -> Option<usize> {
    numbers[terms[i]]
}

fn part_numbers(numbers: &[Option<usize>], terms: &[usize]) -> Option<usize> {
    let mut all = Some(0);
    let mut i = 0;
    while i < terms.len() {
        all = plus(all, part_number(numbers, terms, i));
        i += 1;
    }
    all
}

/// A primitive: `++` and `top` have lists.
fn primitive_number(flow: Flow, e: usize, operator: Operator, terms: &[usize]) -> Option<usize> {
    match operator {
        Operator::Append => part_numbers(flow.numbers, terms),
        Operator::Top => part_numbers(flow.numbers, terms),
        _ => flow.numbers[e],
    }
}

/// A list operator that keeps elements of its list, or gives one.
fn kept_number(flow: Flow, e: usize, each: Each) -> Option<usize> {
    match each.operator {
        ListOperator::Filter => flow.numbers[each.list],
        ListOperator::Sort(_) => flow.numbers[each.list],
        ListOperator::Find(y) => flow.numbers[y],
        _ => flow.numbers[e],
    }
}

/// The rules that are those of the lengths and of the uses. A term without one keeps its number.
fn flow_number(flow: Flow, e: usize) -> Option<usize> {
    match &flow.program.terms[e].term {
        Term::Parameter(x) => own_number(flow, e, *x),
        Term::Read(l) => read_number(flow, e, *l),
        Term::Binder(k) => binder_number(flow, e, *k),
        Term::Project(a, label, definitions) => {
            product(flow.uses[*a], labelled_numbers(flow, definitions, *label))
        }
        Term::Primitive(operator, terms) => primitive_number(flow, e, *operator, terms),
        Term::Choose(default, branches) => branch_numbers(flow.numbers, *default, branches),
        Term::Veto(_) => Some(0),
        Term::Each(each) => kept_number(flow, e, *each),
        Term::End(_, list) => flow.numbers[*list],
        _ => flow.numbers[e],
    }
}

fn length_rule(flow: Flow, limit: usize, frames: &[Option<usize>], e: usize) -> Option<usize> {
    match &flow.program.terms[e].term {
        Term::Given(_) => Some(limit),
        Term::List(terms) => times(frames_at(flow.program, frames, e), terms.len()),
        Term::Each(each) => each_length(flow, e, *each),
        _ => flow_number(flow, e),
    }
}

fn each_length(flow: Flow, e: usize, each: Each) -> Option<usize> {
    match each.operator {
        ListOperator::Map => flow.numbers[each.list],
        _ => kept_number(flow, e, each),
    }
}

fn use_rule(flow: Flow, e: usize) -> Option<usize> {
    match &flow.program.terms[e].term {
        Term::Given(_) => Some(1),
        Term::Apply(_) => Some(1),
        Term::List(terms) => part_numbers(flow.numbers, terms),
        Term::Each(each) => each_use(flow, e, *each),
        _ => flow_number(flow, e),
    }
}

fn each_use(flow: Flow, e: usize, each: Each) -> Option<usize> {
    match each.operator {
        ListOperator::Map => flow.numbers[each.body],
        _ => kept_number(flow, e, each),
    }
}

// The passes

/// The least of a number, its limit by the type, and what its rule gives.
fn lowered(number: Option<usize>, limit: Option<usize>, rule: Option<usize>) -> Option<usize> {
    least(number, least(limit, rule))
}

fn next_frames_of(program: &Program, counts: &Counts, s: usize) -> Option<usize> {
    match program.scopes[s] {
        Scope::Body(e, _) => least(counts.frames[s], counts.lengths[list_of(&program.terms[e])]),
        _ => counts.frames[s],
    }
}

fn next_frames(program: &Program, counts: &Counts) -> Vec<Option<usize>> {
    let mut all = Vec::new();
    let mut s = 0;
    while s < program.scopes.len() {
        all = pushed(all, next_frames_of(program, counts, s));
        s += 1;
    }
    all
}

fn next_length(flow: Flow, limit: usize, counts: &Counts, e: usize) -> Option<usize> {
    lowered(
        counts.lengths[e],
        length_limit(flow.program, &counts.frames, e),
        length_rule(flow, limit, &counts.frames, e),
    )
}

fn next_lengths_by(flow: Flow, limit: usize, counts: &Counts) -> Vec<Option<usize>> {
    let mut all = Vec::new();
    let mut e = 0;
    while e < flow.program.terms.len() {
        all = pushed(all, next_length(flow, limit, counts, e));
        e += 1;
    }
    all
}

fn next_lengths(program: &Program, limit: usize, counts: &Counts) -> Vec<Option<usize>> {
    let sums = argument_sums(program, &counts.lengths);
    let flow = Flow {
        program,
        uses: &counts.uses,
        numbers: &counts.lengths,
        sums: &sums,
    };
    next_lengths_by(flow, limit, counts)
}

fn next_use(flow: Flow, counts: &Counts, e: usize) -> Option<usize> {
    lowered(
        counts.uses[e],
        use_limit(flow.program, &counts.frames, e),
        use_rule(flow, e),
    )
}

fn next_uses_by(flow: Flow, counts: &Counts) -> Vec<Option<usize>> {
    let mut all = Vec::new();
    let mut e = 0;
    while e < flow.program.terms.len() {
        all = pushed(all, next_use(flow, counts, e));
        e += 1;
    }
    all
}

fn next_uses(program: &Program, counts: &Counts) -> Vec<Option<usize>> {
    let sums = argument_sums(program, &counts.uses);
    let flow = Flow {
        program,
        uses: &counts.uses,
        numbers: &counts.uses,
        sums: &sums,
    };
    next_uses_by(flow, counts)
}

/// A pass: every number from those before it.
fn pass(program: &Program, limit: usize, counts: &Counts) -> Counts {
    Counts {
        frames: next_frames(program, counts),
        lengths: next_lengths(program, limit, counts),
        uses: next_uses(program, counts),
    }
}

fn same_number(a: Option<usize>, b: Option<usize>) -> bool {
    match a {
        None => b.is_none(),
        Some(a) => is_number(b, a),
    }
}

fn is_number(a: Option<usize>, b: usize) -> bool {
    match a {
        None => false,
        Some(a) => a == b,
    }
}

fn same_at(a: &[Option<usize>], b: &[Option<usize>], i: usize) -> bool {
    same_number(a[i], b[i])
}

fn same_numbers(a: &[Option<usize>], b: &[Option<usize>]) -> bool {
    all(a.len(), |i| same_at(a, b, i))
}

fn same_counts(a: &Counts, b: &Counts) -> bool {
    same_numbers(&a.frames, &b.frames)
        && same_numbers(&a.lengths, &b.lengths)
        && same_numbers(&a.uses, &b.uses)
}

/// The greatest number of passes (6.6).
pub const PASSES: usize = 1024;

/// The counts so far, and whether the last pass changed them.
struct Passing {
    counts: Counts,
    changed: bool,
}

fn pass_next(program: &Program, limit: usize, passing: Passing) -> Passing {
    let next = pass(program, limit, &passing.counts);
    let changed = !same_counts(&passing.counts, &next);
    Passing {
        counts: next,
        changed,
    }
}

/// The frames of every scope after the passes, from those before. A pass that changes nothing is
/// the last.
pub fn passed(program: &Program, limit: usize, frames: Vec<Option<usize>>) -> Vec<Option<usize>> {
    let mut passing = Passing {
        counts: first_counts(program, frames),
        changed: true,
    };
    let mut i = 0;
    while i < PASSES && passing.changed {
        passing = pass_next(program, limit, passing);
        i += 1;
    }
    passing.counts.frames
}

/// A number, when it is not too large for one.
pub fn plus(a: Option<usize>, b: Option<usize>) -> Option<usize> {
    match a {
        None => None,
        Some(a) => match b {
            None => None,
            Some(b) => a.checked_add(b),
        },
    }
}

pub fn times(a: Option<usize>, b: usize) -> Option<usize> {
    if b == 0 {
        Some(0)
    } else {
        match a {
            None => None,
            Some(a) => a.checked_mul(b),
        }
    }
}
