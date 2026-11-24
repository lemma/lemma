//! A tree of the IR, written down as a program (`CORE.md` 5).
//!
//! What has no room is left out, and makes the program larger than planning accepts (6.6).

use crate::ir::program;
use crate::ir::program::{Branch, Node, Operator, Program, Scope, Ty, Variable};
use crate::ir::tree::{Definition, Form, Outlet, Parameter, Predicate, Term};
use crate::vectors::pushed;

/// More than the size of any program that planning accepts (6.6).
const ROOM: usize = 1_048_577;

/// The scope of the terms of the definition.
const SCOPE: usize = 1;

/// The scope of the terms of its providers.
const PROVIDERS: usize = 2;

/// The terms written so far, and where the last of them is.
struct Written {
    terms: Vec<Node>,
    place: usize,
}

/// The terms written so far, and where those of a scope are that are part of no other yet: the
/// places up to a height, the last one on top.
struct Pending {
    scope: usize,
    terms: Vec<Node>,
    places: Vec<usize>,
    height: usize,
}

/// The terms written so far, and where the default of a parameter is.
struct WrittenDefault {
    terms: Vec<Node>,
    place: Option<usize>,
}

/// The vector with one more element, while there is room.
fn added<T>(vector: Vec<T>, element: T) -> Vec<T> {
    if vector.len() < ROOM {
        pushed(vector, element)
    } else {
        vector
    }
}

fn push(terms: Vec<Node>, scope: usize, ty: &Ty, term: program::Term) -> Written {
    let place = terms.len();
    let node = Node {
        scope,
        ty: ty.clone(),
        term,
    };
    Written {
        terms: added(terms, node),
        place,
    }
}

/// The places with one at a height, and none above it.
fn put(mut places: Vec<usize>, height: usize, place: usize) -> Vec<usize> {
    if height < places.len() {
        places[height] = place;
        places
    } else {
        pushed(places, place)
    }
}

/// The places from one height up to another.
fn between(places: &[usize], low: usize, high: usize) -> Vec<usize> {
    let mut between = Vec::new();
    let mut i = low;
    while i < high {
        between = pushed(between, places[i]);
        i += 1;
    }
    between
}

/// So many branches, from a height: a condition and a body each.
fn branches(places: &[usize], low: usize, count: usize) -> Vec<Branch> {
    let mut branches = Vec::new();
    let mut i = 0;
    while i < count {
        let branch = Branch {
            condition: places[low + 2 * i],
            body: places[low + 2 * i + 1],
        };
        branches = pushed(branches, branch);
        i += 1;
    }
    branches
}

/// Writes a term that takes the place of what is pending from a height.
fn put_term(pending: Pending, height: usize, ty: &Ty, term: program::Term) -> Option<Pending> {
    let written = push(pending.terms, pending.scope, ty, term);
    Some(Pending {
        scope: pending.scope,
        terms: written.terms,
        places: put(pending.places, height, written.place),
        height: height + 1,
    })
}

fn put_primitive(pending: Pending, ty: &Ty, operator: Operator, count: usize) -> Option<Pending> {
    if count <= pending.height {
        let height = pending.height - count;
        let operands = between(&pending.places, height, pending.height);
        put_term(
            pending,
            height,
            ty,
            program::Term::Primitive(operator, operands),
        )
    } else {
        None
    }
}

fn put_junction(pending: Pending, ty: &Ty, absorbing: bool, count: usize) -> Option<Pending> {
    if count <= pending.height {
        let height = pending.height - count;
        let operands = between(&pending.places, height, pending.height);
        put_term(
            pending,
            height,
            ty,
            program::Term::Junction(absorbing, operands),
        )
    } else {
        None
    }
}

fn put_choose(pending: Pending, ty: &Ty, count: usize) -> Option<Pending> {
    if pending.height > 0 && count <= (pending.height - 1) / 2 {
        let height = pending.height - 1 - 2 * count;
        let default = pending.places[height];
        let branches = branches(&pending.places, height + 1, count);
        put_term(
            pending,
            height,
            ty,
            program::Term::Choose(default, branches),
        )
    } else {
        None
    }
}

fn put_probe(pending: Pending, ty: &Ty) -> Option<Pending> {
    if pending.height > 0 {
        let height = pending.height - 1;
        let operand = pending.places[height];
        put_term(pending, height, ty, program::Term::Probe(operand))
    } else {
        None
    }
}

fn put_leaf(pending: Pending, ty: &Ty, term: program::Term) -> Option<Pending> {
    let height = pending.height;
    put_term(pending, height, ty, term)
}

/// Writes the next term of a tree; nothing when parts of it are missing.
fn put_next(pending: Pending, term: &Term) -> Option<Pending> {
    match &term.form {
        Form::Boolean(b) => put_leaf(pending, &term.ty, program::Term::Boolean(*b)),
        Form::Number(q) => put_leaf(pending, &term.ty, program::Term::Number(q.clone())),
        Form::Read(l) => put_leaf(pending, &term.ty, program::Term::Read(*l)),
        Form::Binder(k) => put_leaf(pending, &term.ty, program::Term::Binder(*k)),
        Form::Primitive(operator, count) => put_primitive(pending, &term.ty, *operator, *count),
        Form::Junction(absorbing, count) => put_junction(pending, &term.ty, *absorbing, *count),
        Form::Choose(count) => put_choose(pending, &term.ty, *count),
        Form::Veto(kind, message) => {
            put_leaf(pending, &term.ty, program::Term::Veto(*kind, *message))
        }
        Form::Probe => put_probe(pending, &term.ty),
    }
}

fn then_put(pending: Option<Pending>, term: &Term) -> Option<Pending> {
    match pending {
        None => None,
        Some(pending) => put_next(pending, term),
    }
}

/// Writes terms one after another.
fn put_all(terms: Vec<Node>, scope: usize, tree: &[Term]) -> Option<Pending> {
    let mut pending = Some(Pending {
        scope,
        terms,
        places: Vec::new(),
        height: 0,
    });
    let mut i = 0;
    while i < tree.len() {
        pending = then_put(pending, &tree[i]);
        i += 1;
    }
    pending
}

/// Writes a tree of a scope; nothing when the terms are not one.
fn write(terms: Vec<Node>, scope: usize, tree: &[Term]) -> Option<Written> {
    match put_all(terms, scope, tree) {
        None => None,
        Some(pending) => only(pending),
    }
}

/// What is pending, when that is one.
fn only(pending: Pending) -> Option<Written> {
    if pending.height == 1 {
        Some(Written {
            terms: pending.terms,
            place: pending.places[0],
        })
    } else {
        None
    }
}

fn write_default(terms: Vec<Node>, default: &Option<Vec<Term>>) -> Option<WrittenDefault> {
    match default {
        None => Some(WrittenDefault { terms, place: None }),
        Some(tree) => match write(terms, SCOPE, tree) {
            None => None,
            Some(written) => Some(WrittenDefault {
                terms: written.terms,
                place: Some(written.place),
            }),
        },
    }
}

/// The terms written so far, and the predicates of a parameter.
struct WrittenPredicates {
    terms: Vec<Node>,
    predicates: Vec<program::Predicate>,
}

fn write_predicate(
    written: WrittenPredicates,
    scope: usize,
    predicate: &Predicate,
) -> Option<WrittenPredicates> {
    match write(written.terms, scope, &predicate.condition) {
        None => None,
        Some(condition) => {
            let one = program::Predicate {
                condition: condition.place,
                message: predicate.message,
            };
            Some(WrittenPredicates {
                terms: condition.terms,
                predicates: pushed(written.predicates, one),
            })
        }
    }
}

fn then_predicate(
    written: Option<WrittenPredicates>,
    scope: usize,
    predicate: &Predicate,
) -> Option<WrittenPredicates> {
    match written {
        None => None,
        Some(written) => write_predicate(written, scope, predicate),
    }
}

fn write_predicates(
    terms: Vec<Node>,
    scope: usize,
    predicates: &[Predicate],
) -> Option<WrittenPredicates> {
    let mut written = Some(WrittenPredicates {
        terms,
        predicates: Vec::new(),
    });
    let mut i = 0;
    while i < predicates.len() {
        written = then_predicate(written, scope, &predicates[i]);
        i += 1;
    }
    written
}

/// What is written of a definition so far.
struct Writing {
    terms: Vec<Node>,
    scopes: Vec<Scope>,
    variables: Vec<Vec<Variable>>,
    parameters: Vec<program::Parameter>,
    outlets: Vec<program::Outlet>,
}

fn variables_of(declared: &Ty) -> Vec<Variable> {
    let variable = Variable {
        declared: declared.clone(),
    };
    pushed(Vec::new(), variable)
}

/// The terms written so far, with the default and the predicates of a parameter.
struct WrittenRules {
    terms: Vec<Node>,
    default: Option<usize>,
    predicates: Vec<program::Predicate>,
}

/// Writes the default of a parameter, then its predicates.
fn write_rules(terms: Vec<Node>, scope: usize, parameter: &Parameter) -> Option<WrittenRules> {
    match write_default(terms, &parameter.default) {
        None => None,
        Some(default) => match write_predicates(default.terms, scope, &parameter.predicates) {
            None => None,
            Some(predicates) => Some(WrittenRules {
                default: default.place,
                terms: predicates.terms,
                predicates: predicates.predicates,
            }),
        },
    }
}

/// A parameter has a term of its own, one of its request value, and a scope for its predicates.
fn write_parameter(writing: Writing, parameter: &Parameter) -> Option<Writing> {
    let x = writing.parameters.len();
    let scope = writing.scopes.len();
    let declared = &parameter.declared;
    let own = push(writing.terms, SCOPE, declared, program::Term::Parameter(x));
    let given = push(own.terms, SCOPE, declared, program::Term::Given(x));
    match write_rules(given.terms, scope, parameter) {
        None => None,
        Some(rules) => {
            let written = program::Parameter {
                label: parameter.label,
                declared: declared.clone(),
                term: own.place,
                given: given.place,
                owner: None,
                default: rules.default,
                predicates: rules.predicates,
                scope,
            };
            Some(Writing {
                terms: rules.terms,
                scopes: added(writing.scopes, Scope::Predicate(0, x)),
                variables: added(writing.variables, variables_of(declared)),
                parameters: pushed(writing.parameters, written),
                outlets: writing.outlets,
            })
        }
    }
}

fn then_parameter(writing: Option<Writing>, parameter: &Parameter) -> Option<Writing> {
    match writing {
        None => None,
        Some(writing) => write_parameter(writing, parameter),
    }
}

fn write_parameters(writing: Writing, parameters: &[Parameter]) -> Option<Writing> {
    let mut writing = Some(writing);
    let mut x = 0;
    while x < parameters.len() {
        writing = then_parameter(writing, &parameters[x]);
        x += 1;
    }
    writing
}

fn write_outlet(writing: Writing, outlet: &Outlet) -> Option<Writing> {
    match write(writing.terms, SCOPE, &outlet.body) {
        None => None,
        Some(body) => {
            let written = program::Outlet {
                label: outlet.label,
                declared: outlet.declared.clone(),
                body: body.place,
            };
            Some(Writing {
                terms: body.terms,
                scopes: writing.scopes,
                variables: writing.variables,
                parameters: writing.parameters,
                outlets: pushed(writing.outlets, written),
            })
        }
    }
}

fn then_outlet(writing: Option<Writing>, outlet: &Outlet) -> Option<Writing> {
    match writing {
        None => None,
        Some(writing) => write_outlet(writing, outlet),
    }
}

fn write_outlets(writing: Option<Writing>, outlets: &[Outlet]) -> Option<Writing> {
    let mut writing = writing;
    let mut i = 0;
    while i < outlets.len() {
        writing = then_outlet(writing, &outlets[i]);
        i += 1;
    }
    writing
}

/// The scopes of the root, of the definition, and of its providers.
fn first_scopes() -> Vec<Scope> {
    let scopes = pushed(Vec::new(), Scope::Root);
    let scopes = pushed(scopes, Scope::Definition(0));
    pushed(scopes, Scope::Provider(0))
}

fn first_variables() -> Vec<Vec<Variable>> {
    let variables = pushed(Vec::new(), Vec::new());
    let variables = pushed(variables, Vec::new());
    pushed(variables, Vec::new())
}

/// The program of one definition.
fn written(writing: Writing) -> Option<Program> {
    let definition = program::Definition {
        scope: SCOPE,
        provider_scope: PROVIDERS,
        parameters: writing.parameters,
        outlets: writing.outlets,
        providers: Vec::new(),
        applications: Vec::new(),
    };
    Some(Program {
        definitions: pushed(Vec::new(), definition),
        families: Vec::new(),
        implicits: Vec::new(),
        scopes: writing.scopes,
        variables: writing.variables,
        terms: writing.terms,
        root: 0,
        applications: Vec::new(),
    })
}

/// The program that a definition is written as; nothing when a default or a body is not one tree.
pub fn number(definition: &Definition) -> Option<Program> {
    let writing = Writing {
        terms: Vec::new(),
        scopes: first_scopes(),
        variables: first_variables(),
        parameters: Vec::new(),
        outlets: Vec::new(),
    };
    let writing = write_parameters(writing, &definition.parameters);
    match write_outlets(writing, &definition.outlets) {
        None => None,
        Some(writing) => written(writing),
    }
}
