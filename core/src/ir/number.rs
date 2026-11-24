//! A tree of the IR, written down as a program (`CORE.md` 5).
//!
//! What has no room is left out, and makes the program larger than planning accepts (6.6).

use crate::ir::program;
use crate::ir::program::{Argument, Branch, Node, Operator, Scope, Ty, Variable};
use crate::ir::tree::{
    Application, Definition, Form, Implicit, Outlet, Parameter, Predicate, Program, Provider, Term,
};
use crate::vectors::pushed;

/// More than the size of any program that planning accepts (6.6).
const ROOM: usize = 1_048_577;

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

fn put_project(pending: Pending, ty: &Ty, label: usize, definitions: &[usize]) -> Option<Pending> {
    if pending.height > 0 {
        let height = pending.height - 1;
        let operand = pending.places[height];
        let definitions = between(definitions, 0, definitions.len());
        put_term(
            pending,
            height,
            ty,
            program::Term::Project(operand, label, definitions),
        )
    } else {
        None
    }
}

/// The places from a height as the arguments that bind these parameters.
fn arguments(places: &[usize], low: usize, parameters: &[usize]) -> Vec<Argument> {
    let mut arguments = Vec::new();
    let mut i = 0;
    while i < parameters.len() {
        let argument = Argument {
            parameter: parameters[i],
            term: places[low + i],
            literal: false,
        };
        arguments = pushed(arguments, argument);
        i += 1;
    }
    arguments
}

/// The places from a height as the providers that bind these implicit parameters.
fn providers(places: &[usize], low: usize, implicits: &[usize]) -> Vec<program::Provider> {
    let mut providers = Vec::new();
    let mut i = 0;
    while i < implicits.len() {
        let provider = program::Provider {
            implicit: implicits[i],
            term: places[low + i],
        };
        providers = pushed(providers, provider);
        i += 1;
    }
    providers
}

/// The height of the parts of an application: its arguments, then its providers.
fn apply_height(height: usize, application: &Application) -> Option<usize> {
    if application.parameters.len() <= height
        && application.implicits.len() <= height - application.parameters.len()
    {
        Some(height - application.parameters.len() - application.implicits.len())
    } else {
        None
    }
}

fn put_apply(pending: Pending, ty: &Ty, application: &Application) -> Option<Pending> {
    match apply_height(pending.height, application) {
        None => None,
        Some(height) => {
            let middle = height + application.parameters.len();
            let written = program::Application {
                definition: application.definition,
                name: application.name,
                arguments: arguments(&pending.places, height, &application.parameters),
                providers: providers(&pending.places, middle, &application.implicits),
            };
            put_term(pending, height, ty, program::Term::Apply(written))
        }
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
        Form::Own => put_leaf(pending, &term.ty, program::Term::Own),
        Form::Implicit(g) => put_leaf(pending, &term.ty, program::Term::Implicit(*g)),
        Form::Project(label, definitions) => put_project(pending, &term.ty, *label, definitions),
        Form::Apply(application) => put_apply(pending, &term.ty, application),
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

fn write_default(
    terms: Vec<Node>,
    scope: usize,
    default: &Option<Vec<Term>>,
) -> Option<WrittenDefault> {
    match default {
        None => Some(WrittenDefault { terms, place: None }),
        Some(tree) => match write(terms, scope, tree) {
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

/// The terms written so far, and the providers of a definition.
struct WrittenProviders {
    terms: Vec<Node>,
    providers: Vec<program::Provider>,
}

fn write_provider(
    written: WrittenProviders,
    scope: usize,
    provider: &Provider,
) -> Option<WrittenProviders> {
    match write(written.terms, scope, &provider.term) {
        None => None,
        Some(term) => {
            let one = program::Provider {
                implicit: provider.implicit,
                term: term.place,
            };
            Some(WrittenProviders {
                terms: term.terms,
                providers: pushed(written.providers, one),
            })
        }
    }
}

fn then_provider(
    written: Option<WrittenProviders>,
    scope: usize,
    provider: &Provider,
) -> Option<WrittenProviders> {
    match written {
        None => None,
        Some(written) => write_provider(written, scope, provider),
    }
}

fn write_providers(
    terms: Vec<Node>,
    scope: usize,
    providers: &[Provider],
) -> Option<WrittenProviders> {
    let mut written = Some(WrittenProviders {
        terms,
        providers: Vec::new(),
    });
    let mut i = 0;
    while i < providers.len() {
        written = then_provider(written, scope, &providers[i]);
        i += 1;
    }
    written
}

/// The terms written so far, and the implicit parameters of a program.
struct WrittenImplicits {
    terms: Vec<Node>,
    implicits: Vec<program::Implicit>,
}

/// The scope of the root binding terms.
const ROOT: usize = 0;

fn write_implicit(written: WrittenImplicits, implicit: &Implicit) -> Option<WrittenImplicits> {
    match write(written.terms, ROOT, &implicit.root) {
        None => None,
        Some(root) => {
            let one = program::Implicit {
                declared: implicit.declared.clone(),
                fixed: implicit.fixed,
                root: root.place,
            };
            Some(WrittenImplicits {
                terms: root.terms,
                implicits: pushed(written.implicits, one),
            })
        }
    }
}

fn then_implicit(
    written: Option<WrittenImplicits>,
    implicit: &Implicit,
) -> Option<WrittenImplicits> {
    match written {
        None => None,
        Some(written) => write_implicit(written, implicit),
    }
}

fn write_implicits(implicits: &[Implicit]) -> Option<WrittenImplicits> {
    let mut written = Some(WrittenImplicits {
        terms: Vec::new(),
        implicits: Vec::new(),
    });
    let mut i = 0;
    while i < implicits.len() {
        written = then_implicit(written, &implicits[i]);
        i += 1;
    }
    written
}

/// What is written of a program so far, and of the parameters and the results of its last
/// definition.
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

/// Writes the default of a parameter in the scope of its definition, then its predicates in their
/// own.
fn write_rules(
    terms: Vec<Node>,
    scope: usize,
    own: usize,
    parameter: &Parameter,
) -> Option<WrittenRules> {
    match write_default(terms, scope, &parameter.default) {
        None => None,
        Some(default) => match write_predicates(default.terms, own, &parameter.predicates) {
            None => None,
            Some(predicates) => Some(WrittenRules {
                default: default.place,
                terms: predicates.terms,
                predicates: predicates.predicates,
            }),
        },
    }
}

/// Where the terms of a definition are: which one it is, and their scope.
#[derive(Clone, Copy)]
struct Site {
    definition: usize,
    scope: usize,
}

/// A parameter has a term of its own, one of its request value, and a scope for its predicates.
fn write_parameter(writing: Writing, site: Site, parameter: &Parameter) -> Option<Writing> {
    let x = writing.parameters.len();
    let scope = writing.scopes.len();
    let declared = &parameter.declared;
    let own = push(
        writing.terms,
        site.scope,
        declared,
        program::Term::Parameter(x),
    );
    let given = push(own.terms, site.scope, declared, program::Term::Given(x));
    match write_rules(given.terms, site.scope, scope, parameter) {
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
                scopes: added(writing.scopes, Scope::Predicate(site.definition, x)),
                variables: added(writing.variables, variables_of(declared)),
                parameters: pushed(writing.parameters, written),
                outlets: writing.outlets,
            })
        }
    }
}

fn then_parameter(writing: Option<Writing>, site: Site, parameter: &Parameter) -> Option<Writing> {
    match writing {
        None => None,
        Some(writing) => write_parameter(writing, site, parameter),
    }
}

fn write_parameters(writing: Writing, site: Site, parameters: &[Parameter]) -> Option<Writing> {
    let mut writing = Some(writing);
    let mut x = 0;
    while x < parameters.len() {
        writing = then_parameter(writing, site, &parameters[x]);
        x += 1;
    }
    writing
}

fn write_outlet(writing: Writing, site: Site, outlet: &Outlet) -> Option<Writing> {
    match write(writing.terms, site.scope, &outlet.body) {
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

fn then_outlet(writing: Option<Writing>, site: Site, outlet: &Outlet) -> Option<Writing> {
    match writing {
        None => None,
        Some(writing) => write_outlet(writing, site, outlet),
    }
}

fn write_outlets(writing: Option<Writing>, site: Site, outlets: &[Outlet]) -> Option<Writing> {
    let mut writing = writing;
    let mut i = 0;
    while i < outlets.len() {
        writing = then_outlet(writing, site, &outlets[i]);
        i += 1;
    }
    writing
}

fn is_apply(node: &Node) -> bool {
    matches!(&node.term, program::Term::Apply(_))
}

/// The terms from one on that are applications.
fn applications_from(terms: &[Node], first: usize) -> Vec<usize> {
    let mut applications = Vec::new();
    let mut e = first;
    while e < terms.len() {
        if is_apply(&terms[e]) {
            applications = pushed(applications, e);
        }
        e += 1;
    }
    applications
}

/// What is written of a program so far.
struct Numbering {
    terms: Vec<Node>,
    scopes: Vec<Scope>,
    variables: Vec<Vec<Variable>>,
    definitions: Vec<program::Definition>,
}

/// What is written, with a definition more, whose terms are those from one on.
fn with_definition(
    definitions: Vec<program::Definition>,
    site: Site,
    first: usize,
    writing: Writing,
    definition: &Definition,
) -> Option<Numbering> {
    match write_providers(writing.terms, site.scope + 1, &definition.providers) {
        None => None,
        Some(written) => {
            let definition = program::Definition {
                scope: site.scope,
                provider_scope: site.scope + 1,
                parameters: writing.parameters,
                outlets: writing.outlets,
                providers: written.providers,
                applications: applications_from(&written.terms, first),
            };
            Some(Numbering {
                terms: written.terms,
                scopes: writing.scopes,
                variables: writing.variables,
                definitions: pushed(definitions, definition),
            })
        }
    }
}

/// A definition has a scope, and one for its providers.
fn write_definition(numbering: Numbering, definition: &Definition) -> Option<Numbering> {
    let first = numbering.terms.len();
    let site = Site {
        definition: numbering.definitions.len(),
        scope: numbering.scopes.len(),
    };
    let scopes = added(numbering.scopes, Scope::Definition(site.definition));
    let scopes = added(scopes, Scope::Provider(site.definition));
    let variables = added(numbering.variables, Vec::new());
    let variables = added(variables, Vec::new());
    let writing = Writing {
        terms: numbering.terms,
        scopes,
        variables,
        parameters: Vec::new(),
        outlets: Vec::new(),
    };
    let writing = write_parameters(writing, site, &definition.parameters);
    match write_outlets(writing, site, &definition.outlets) {
        None => None,
        Some(writing) => with_definition(numbering.definitions, site, first, writing, definition),
    }
}

fn then_definition(numbering: Option<Numbering>, definition: &Definition) -> Option<Numbering> {
    match numbering {
        None => None,
        Some(numbering) => write_definition(numbering, definition),
    }
}

fn write_definitions(numbering: Numbering, definitions: &[Definition]) -> Option<Numbering> {
    let mut numbering = Some(numbering);
    let mut d = 0;
    while d < definitions.len() {
        numbering = then_definition(numbering, &definitions[d]);
        d += 1;
    }
    numbering
}

fn written(
    numbering: Numbering,
    implicits: Vec<program::Implicit>,
    applications: Vec<usize>,
    root: usize,
) -> Option<program::Program> {
    Some(program::Program {
        definitions: numbering.definitions,
        families: Vec::new(),
        implicits,
        scopes: numbering.scopes,
        variables: numbering.variables,
        terms: numbering.terms,
        root,
        applications,
    })
}

/// Writes the definitions of a program after its implicit parameters.
fn number_after(first: WrittenImplicits, program: &Program) -> Option<program::Program> {
    let applications = applications_from(&first.terms, 0);
    let numbering = Numbering {
        terms: first.terms,
        scopes: pushed(Vec::new(), Scope::Root),
        variables: pushed(Vec::new(), Vec::new()),
        definitions: Vec::new(),
    };
    match write_definitions(numbering, &program.definitions) {
        None => None,
        Some(numbering) => written(numbering, first.implicits, applications, program.root),
    }
}

/// The program that a tree is written as; nothing when a root binding, a default, a condition of a
/// predicate, a body or a provider is not one tree.
pub fn number(program: &Program) -> Option<program::Program> {
    match write_implicits(&program.implicits) {
        None => None,
        Some(first) => number_after(first, program),
    }
}
