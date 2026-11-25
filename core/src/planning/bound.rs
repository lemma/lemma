//! The bound on the steps (`CORE.md` 6.6).

use crate::ir::program::{Node, Parameter, Program, Scope, Term};
use crate::ir::types::{length, row_definition};
use crate::math::loops::any;
use crate::math::vectors::pushed;
use crate::planning::layout::Layout;
use crate::planning::passes::{no_numbers, passed, plus, times};

fn with_instances(
    mut instances: Vec<Option<usize>>,
    d: usize,
    more: Option<usize>,
) -> Vec<Option<usize>> {
    let sum = plus(instances[d], more);
    instances[d] = sum;
    instances
}

/// The definition an application term is of.
fn callee(node: &Node) -> usize {
    match &node.term {
        Term::Apply(application) => application.definition,
        _ => panic!("BUG: an application in a list is not one"),
    }
}

/// Every application of the list makes as many instances as its frames.
fn count_applications(
    program: &Program,
    applications: &[usize],
    frames: Option<usize>,
    instances: Vec<Option<usize>>,
) -> Vec<Option<usize>> {
    let mut all = instances;
    let mut i = 0;
    while i < applications.len() {
        all = with_instances(all, callee(&program.terms[applications[i]]), frames);
        i += 1;
    }
    all
}

fn count_definition(
    program: &Program,
    instances: Vec<Option<usize>>,
    d: usize,
) -> Vec<Option<usize>> {
    let frames = instances[d];
    count_applications(
        program,
        &program.definitions[d].applications,
        frames,
        instances,
    )
}

fn is_row_parameter(parameters: &[Parameter], d: usize, x: usize) -> bool {
    is_row_definition(row_definition(&parameters[x].declared), d)
}

fn is_row_definition(definition: Option<usize>, d: usize) -> bool {
    match definition {
        None => false,
        Some(other) => other == d,
    }
}

/// Some parameter of the list has rows of the definition.
fn has_rows_in(parameters: &[Parameter], d: usize) -> bool {
    any(parameters.len(), |x| is_row_parameter(parameters, d, x))
}

fn has_rows_of(program: &Program, d: usize, c: usize) -> bool {
    has_rows_in(&program.definitions[c].parameters, d)
}

/// Some parameter of the program has rows of the definition.
fn has_rows(program: &Program, d: usize) -> bool {
    any(program.definitions.len(), |c| has_rows_of(program, d, c))
}

fn rows_of(program: &Program, rows: usize, d: usize) -> usize {
    if has_rows(program, d) {
        rows
    } else {
        0
    }
}

/// The instances that are rows of the request.
fn count_rows(program: &Program, rows: usize, instances: Vec<Option<usize>>) -> Vec<Option<usize>> {
    let mut all = instances;
    let mut d = 0;
    while d < program.definitions.len() {
        all = with_instances(all, d, Some(rows_of(program, rows, d)));
        d += 1;
    }
    all
}

/// The greatest number of instances of every definition.
fn count_instances(program: &Program, rows: usize) -> Vec<Option<usize>> {
    let root = with_instances(no_numbers(program.definitions.len()), program.root, Some(1));
    let with_rows = count_rows(program, rows, root);
    let mut all = count_applications(program, &program.applications, Some(1), with_rows);
    let mut d = program.definitions.len();
    while d > 0 {
        d -= 1;
        all = count_definition(program, all, d);
    }
    all
}

/// The greatest number of instances of a definition. One that is not of the program has none.
fn instances_of(instances: &[Option<usize>], d: usize) -> Option<usize> {
    if d < instances.len() {
        instances[d]
    } else {
        Some(0)
    }
}

/// The frames of the body of a list operator.
fn body_frames(program: &Program, frames: &[Option<usize>], e: usize) -> Option<usize> {
    times(
        instances_of(frames, program.terms[e].scope),
        list_length(program, &program.terms[e]),
    )
}

/// The greatest length of the list of a list operator.
fn list_length(program: &Program, node: &Node) -> usize {
    match &node.term {
        Term::Each(each) => length(&program.terms[each.list].ty),
        _ => panic!("BUG: a body is not of a list operator"),
    }
}

/// The greatest number of frames of a scope.
fn frames_of(
    program: &Program,
    instances: &[Option<usize>],
    frames: &[Option<usize>],
    scope: Scope,
) -> Option<usize> {
    match scope {
        Scope::Root => Some(1),
        Scope::Definition(d) => instances_of(instances, d),
        Scope::Provider(d) => instances_of(instances, d),
        Scope::Predicate(d, _) => instances_of(instances, d),
        Scope::Body(e, _) => body_frames(program, frames, e),
    }
}

/// The greatest number of frames of every scope, before the passes.
fn count_frames(program: &Program, instances: &[Option<usize>]) -> Vec<Option<usize>> {
    let mut all = Vec::new();
    let mut scope = 0;
    while scope < program.scopes.len() {
        let more = frames_of(program, instances, &all, program.scopes[scope]);
        all = pushed(all, more);
        scope += 1;
    }
    all
}

fn scope_bound(layout: &Layout, frames: &[Option<usize>], scope: usize) -> Option<usize> {
    times(frames[scope], layout.sizes[scope] + 1)
}

/// 6.6: the bound, when it is not too large for a number.
pub fn bound(program: &Program, rows: usize, layout: &Layout) -> Option<usize> {
    let instances = count_instances(program, rows);
    let frames = passed(program, rows, count_frames(program, &instances));
    let mut all = Some(0);
    let mut scope = 0;
    while scope < frames.len() {
        all = plus(all, scope_bound(layout, &frames, scope));
        scope += 1;
    }
    all
}
