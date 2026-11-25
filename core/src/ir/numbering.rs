//! A tree of the IR, written down as a program (`CORE.md` 5).
//!
//! What has no room is left out, and makes the program larger than planning accepts (6.6).

use crate::ir::program;
use crate::ir::program::{
    Branch, Declarer, Each, Magnitude, Node, Operator, Scope, Sizing, Total, Ty, Variable,
};
use crate::ir::tree::{
    Application, Argument, Body, DefinedScale, Definition, Family, Form, Fresh, Implicit,
    ListOperator, Literal, Outlet, Parameter, Predicate, Program, Provider, Quantity, Scale, Sum,
    Term,
};
use crate::ir::types::base_measure;
use crate::vectors::{all, pushed};

/// More than the size of any program that planning accepts (6.6).
const ROOM: usize = 1_048_577;

/// The terms written so far, and where the last of them is.
struct Written {
    terms: Vec<Node>,
    place: usize,
}

/// Where a body of a list operator is: its last term, its scope, and which variable is the element.
#[derive(Clone, Copy)]
struct Placed {
    place: usize,
    scope: usize,
    element: usize,
}

/// What terms refer to: the bodies of their definition, and where the literal arguments of the
/// definitions before it are.
#[derive(Clone, Copy)]
struct Known<'a> {
    bodies: &'a [Placed],
    literals: &'a [Vec<usize>],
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

/// Where a literal argument of a definition is.
fn literal_at(literals: &[Vec<usize>], definition: usize, k: usize) -> Option<usize> {
    if definition < literals.len() && k < literals[definition].len() {
        Some(literals[definition][k])
    } else {
        None
    }
}

/// The arguments so far, and the height of the next part.
struct Bound {
    arguments: Vec<program::Argument>,
    next: usize,
}

fn bind_part(bound: Bound, places: &[usize], parameter: usize) -> Bound {
    let argument = program::Argument {
        parameter,
        term: places[bound.next],
        literal: false,
    };
    Bound {
        arguments: pushed(bound.arguments, argument),
        next: bound.next + 1,
    }
}

fn bind_literal(bound: Bound, parameter: usize, place: Option<usize>) -> Option<Bound> {
    match place {
        None => None,
        Some(term) => {
            let argument = program::Argument {
                parameter,
                term,
                literal: true,
            };
            Some(Bound {
                arguments: pushed(bound.arguments, argument),
                next: bound.next,
            })
        }
    }
}

fn bind(
    bound: Bound,
    places: &[usize],
    literals: &[Vec<usize>],
    definition: usize,
    argument: &Argument,
) -> Option<Bound> {
    match argument.literal {
        None => Some(bind_part(bound, places, argument.parameter)),
        Some(k) => {
            let place = literal_at(literals, definition, k);
            bind_literal(bound, argument.parameter, place)
        }
    }
}

fn then_bind(
    bound: Option<Bound>,
    places: &[usize],
    literals: &[Vec<usize>],
    definition: usize,
    argument: &Argument,
) -> Option<Bound> {
    match bound {
        None => None,
        Some(bound) => bind(bound, places, literals, definition, argument),
    }
}

/// The arguments of an application, whose parts are the places from a height; nothing when a literal
/// argument does not exist.
fn arguments(
    places: &[usize],
    low: usize,
    literals: &[Vec<usize>],
    application: &Application,
) -> Option<Bound> {
    let mut bound = Some(Bound {
        arguments: Vec::new(),
        next: low,
    });
    let mut i = 0;
    while i < application.arguments.len() {
        let argument = &application.arguments[i];
        bound = then_bind(bound, places, literals, application.definition, argument);
        i += 1;
    }
    bound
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

fn is_part(argument: &Argument) -> bool {
    argument.literal.is_none()
}

/// The number of the arguments that are parts of their application.
fn parts_in(arguments: &[Argument]) -> usize {
    let mut count = 0;
    let mut i = 0;
    while i < arguments.len() {
        if is_part(&arguments[i]) {
            count += 1;
        }
        i += 1;
    }
    count
}

/// The height of the parts of an application: its arguments, then its providers.
fn apply_height(height: usize, application: &Application) -> Option<usize> {
    let parts = parts_in(&application.arguments);
    if parts <= height && application.implicits.len() <= height - parts {
        Some(height - parts - application.implicits.len())
    } else {
        None
    }
}

fn put_bound(
    pending: Pending,
    ty: &Ty,
    application: &Application,
    height: usize,
    bound: Option<Bound>,
) -> Option<Pending> {
    match bound {
        None => None,
        Some(bound) => {
            let written = program::Application {
                definition: application.definition,
                name: application.name,
                arguments: bound.arguments,
                providers: providers(&pending.places, bound.next, &application.implicits),
            };
            put_term(pending, height, ty, program::Term::Apply(written))
        }
    }
}

fn put_apply(
    pending: Pending,
    literals: &[Vec<usize>],
    ty: &Ty,
    application: &Application,
) -> Option<Pending> {
    match apply_height(pending.height, application) {
        None => None,
        Some(height) => {
            let bound = arguments(&pending.places, height, literals, application);
            put_bound(pending, ty, application, height, bound)
        }
    }
}

fn put_list(pending: Pending, ty: &Ty, count: usize) -> Option<Pending> {
    if count <= pending.height {
        let height = pending.height - count;
        let elements = between(&pending.places, height, pending.height);
        put_term(pending, height, ty, program::Term::List(elements))
    } else {
        None
    }
}

fn put_end(pending: Pending, ty: &Ty, last: bool) -> Option<Pending> {
    if pending.height > 0 {
        let height = pending.height - 1;
        let list = pending.places[height];
        put_term(pending, height, ty, program::Term::End(last, list))
    } else {
        None
    }
}

/// An operator that has no term but its list and its body.
fn plain(operator: ListOperator, found: usize) -> program::ListOperator {
    match operator {
        ListOperator::Map => program::ListOperator::Map,
        ListOperator::Filter => program::ListOperator::Filter,
        ListOperator::Sort(descending) => program::ListOperator::Sort(descending),
        ListOperator::Find => program::ListOperator::Find(found),
        ListOperator::Junction(absorbing) => program::ListOperator::Junction(absorbing),
        ListOperator::Sum(amount) => program::ListOperator::Sum(Total::Amount(amount)),
        ListOperator::Product(amount) => program::ListOperator::Product(amount),
        ListOperator::Unique => program::ListOperator::Unique,
        ListOperator::Index => program::ListOperator::Index,
    }
}

/// The term that is the element that `find` gives; for no other operator is one written.
fn write_found(terms: Vec<Node>, operator: ListOperator, ty: &Ty, body: Placed) -> Written {
    match operator {
        ListOperator::Find => push(terms, body.scope, ty, program::Term::Binder(body.element)),
        _ => Written {
            terms,
            place: body.place,
        },
    }
}

fn put_operator(
    pending: Pending,
    ty: &Ty,
    operator: ListOperator,
    body: Placed,
) -> Option<Pending> {
    let height = pending.height - 1;
    let list = pending.places[height];
    let found = write_found(pending.terms, operator, ty, body);
    let each = Each {
        operator: plain(operator, found.place),
        list,
        body: body.place,
        scope: body.scope,
    };
    let pending = Pending {
        scope: pending.scope,
        terms: found.terms,
        places: pending.places,
        height: pending.height,
    };
    put_term(pending, height, ty, program::Term::Each(each))
}

fn put_each(
    pending: Pending,
    bodies: &[Placed],
    ty: &Ty,
    operator: ListOperator,
    body: usize,
) -> Option<Pending> {
    if pending.height > 0 && body < bodies.len() {
        put_operator(pending, ty, operator, bodies[body])
    } else {
        None
    }
}

fn quantity(quantity: &Quantity, owner: Option<usize>) -> program::Term {
    program::Term::Quantity(program::Quantity {
        number: quantity.number.clone(),
        family: quantity.family,
        unit: quantity.unit,
        owner,
    })
}

fn put_quantity(pending: Pending, ty: &Ty, literal: &Quantity) -> Option<Pending> {
    if !literal.owned {
        let height = pending.height;
        put_term(pending, height, ty, quantity(literal, None))
    } else if pending.height > 0 {
        let height = pending.height - 1;
        let owner = pending.places[height];
        put_term(pending, height, ty, quantity(literal, Some(owner)))
    } else {
        None
    }
}

fn put_magnitude(pending: Pending, ty: &Ty, family: usize, unit: usize) -> Option<Pending> {
    if pending.height > 0 {
        let height = pending.height - 1;
        let magnitude = Magnitude {
            measure: pending.places[height],
            family,
            unit,
        };
        put_term(pending, height, ty, program::Term::Magnitude(magnitude))
    } else {
        None
    }
}

fn put_keep(
    pending: Pending,
    ty: &Ty,
    operator: Operator,
    count: usize,
    operand: usize,
) -> Option<Pending> {
    if count <= pending.height {
        let height = pending.height - count;
        let operands = between(&pending.places, height, pending.height);
        let term = program::Term::Sized(operator, operands, Sizing::Keep(operand));
        put_term(pending, height, ty, term)
    } else {
        None
    }
}

fn put_fresh(pending: Pending, ty: &Ty, fresh: Fresh) -> Option<Pending> {
    if fresh.operands <= pending.height {
        let height = pending.height - fresh.operands;
        let operands = between(&pending.places, height, pending.height);
        put_made(pending, ty, fresh, height, operands)
    } else {
        None
    }
}

fn put_made(
    pending: Pending,
    ty: &Ty,
    fresh: Fresh,
    height: usize,
    operands: Vec<usize>,
) -> Option<Pending> {
    if !fresh.owned {
        let sizing = Sizing::Fresh(fresh.family, None);
        let term = program::Term::Sized(fresh.operator, operands, sizing);
        put_term(pending, height, ty, term)
    } else if height > 0 {
        let owner = pending.places[height - 1];
        let sizing = Sizing::Fresh(fresh.family, Some(owner));
        let term = program::Term::Sized(fresh.operator, operands, sizing);
        put_term(pending, height - 1, ty, term)
    } else {
        None
    }
}

fn put_total(
    pending: Pending,
    ty: &Ty,
    height: usize,
    total: Total,
    body: Placed,
) -> Option<Pending> {
    let each = Each {
        operator: program::ListOperator::Sum(total),
        list: pending.places[height],
        body: body.place,
        scope: body.scope,
    };
    put_term(pending, height, ty, program::Term::Each(each))
}

fn put_placed_sum(pending: Pending, ty: &Ty, sum: Sum, body: Placed) -> Option<Pending> {
    if !sum.owned {
        if pending.height > 0 {
            let height = pending.height - 1;
            put_total(pending, ty, height, Total::Loose(sum.family), body)
        } else {
            None
        }
    } else if pending.height > 1 {
        let height = pending.height - 2;
        let owner = pending.places[height + 1];
        put_total(pending, ty, height, Total::Owned(sum.family, owner), body)
    } else {
        None
    }
}

fn put_sum(pending: Pending, bodies: &[Placed], ty: &Ty, sum: Sum) -> Option<Pending> {
    if sum.body < bodies.len() {
        put_placed_sum(pending, ty, sum, bodies[sum.body])
    } else {
        None
    }
}

fn put_leaf(pending: Pending, ty: &Ty, term: program::Term) -> Option<Pending> {
    let height = pending.height;
    put_term(pending, height, ty, term)
}

/// Writes the next term of a tree; nothing when parts of it are missing.
fn put_next(pending: Pending, known: Known, term: &Term) -> Option<Pending> {
    match &term.form {
        Form::Boolean(b) => put_leaf(pending, &term.ty, program::Term::Boolean(*b)),
        Form::Number(q) => put_leaf(pending, &term.ty, program::Term::Number(q.clone())),
        Form::Ratio(q) => put_leaf(pending, &term.ty, program::Term::Ratio(q.clone())),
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
        Form::Apply(application) => put_apply(pending, known.literals, &term.ty, application),
        Form::Quantity(literal) => put_quantity(pending, &term.ty, literal),
        Form::Magnitude(family, unit) => put_magnitude(pending, &term.ty, *family, *unit),
        Form::Keep(operator, count, operand) => {
            put_keep(pending, &term.ty, *operator, *count, *operand)
        }
        Form::Fresh(fresh) => put_fresh(pending, &term.ty, *fresh),
        Form::Sum(sum) => put_sum(pending, known.bodies, &term.ty, *sum),
        Form::List(count) => put_list(pending, &term.ty, *count),
        Form::End(last) => put_end(pending, &term.ty, *last),
        Form::Each(operator, body) => put_each(pending, known.bodies, &term.ty, *operator, *body),
        Form::Text(points) => put_leaf(pending, &term.ty, program::Term::Text(points.clone())),
        Form::Date(date) => put_leaf(pending, &term.ty, program::Term::Date(*date)),
        Form::Time(time) => put_leaf(pending, &term.ty, program::Term::Time(*time)),
        Form::Instant => put_leaf(pending, &term.ty, program::Term::Instant),
    }
}

fn then_put(pending: Option<Pending>, known: Known, term: &Term) -> Option<Pending> {
    match pending {
        None => None,
        Some(pending) => put_next(pending, known, term),
    }
}

/// Writes terms one after another.
fn put_all(terms: Vec<Node>, scope: usize, known: Known, tree: &[Term]) -> Option<Pending> {
    let mut pending = Some(Pending {
        scope,
        terms,
        places: Vec::new(),
        height: 0,
    });
    let mut i = 0;
    while i < tree.len() {
        pending = then_put(pending, known, &tree[i]);
        i += 1;
    }
    pending
}

/// Writes a tree of a scope; nothing when the terms are not one.
fn write(terms: Vec<Node>, scope: usize, known: Known, tree: &[Term]) -> Option<Written> {
    match put_all(terms, scope, known, tree) {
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
    known: Known,
    default: &Option<Vec<Term>>,
) -> Option<WrittenDefault> {
    match default {
        None => Some(WrittenDefault { terms, place: None }),
        Some(tree) => match write(terms, scope, known, tree) {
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
    known: Known,
    predicate: &Predicate,
) -> Option<WrittenPredicates> {
    match write(written.terms, scope, known, &predicate.condition) {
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
    known: Known,
    predicate: &Predicate,
) -> Option<WrittenPredicates> {
    match written {
        None => None,
        Some(written) => write_predicate(written, scope, known, predicate),
    }
}

fn write_predicates(
    terms: Vec<Node>,
    scope: usize,
    known: Known,
    predicates: &[Predicate],
) -> Option<WrittenPredicates> {
    let mut written = Some(WrittenPredicates {
        terms,
        predicates: Vec::new(),
    });
    let mut i = 0;
    while i < predicates.len() {
        written = then_predicate(written, scope, known, &predicates[i]);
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
    known: Known,
    provider: &Provider,
) -> Option<WrittenProviders> {
    match write(written.terms, scope, known, &provider.term) {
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
    known: Known,
    provider: &Provider,
) -> Option<WrittenProviders> {
    match written {
        None => None,
        Some(written) => write_provider(written, scope, known, provider),
    }
}

fn write_providers(
    terms: Vec<Node>,
    scope: usize,
    known: Known,
    providers: &[Provider],
) -> Option<WrittenProviders> {
    let mut written = Some(WrittenProviders {
        terms,
        providers: Vec::new(),
    });
    let mut i = 0;
    while i < providers.len() {
        written = then_provider(written, scope, known, &providers[i]);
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

fn write_implicit(
    written: WrittenImplicits,
    known: Known,
    implicit: &Implicit,
) -> Option<WrittenImplicits> {
    match write(written.terms, ROOT, known, &implicit.root) {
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
    known: Known,
    implicit: &Implicit,
) -> Option<WrittenImplicits> {
    match written {
        None => None,
        Some(written) => write_implicit(written, known, implicit),
    }
}

fn write_implicits(
    terms: Vec<Node>,
    literals: &[Vec<usize>],
    implicits: &[Implicit],
) -> Option<WrittenImplicits> {
    let known = Known {
        bodies: &[],
        literals,
    };
    let mut written = Some(WrittenImplicits {
        terms,
        implicits: Vec::new(),
    });
    let mut i = 0;
    while i < implicits.len() {
        written = then_implicit(written, known, &implicits[i]);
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
    owner: Option<usize>,
    predicates: Vec<program::Predicate>,
}

/// Where the terms of a definition are: which one it is, their scope, and what they refer to.
#[derive(Clone, Copy)]
struct Site<'a> {
    definition: usize,
    scope: usize,
    known: Known<'a>,
}

/// Writes the default of a parameter in the scope of its definition, then its predicates in their
/// own.
fn write_rules(
    terms: Vec<Node>,
    site: Site,
    own: usize,
    parameter: &Parameter,
) -> Option<WrittenRules> {
    match write_default(terms, site.scope, site.known, &parameter.default) {
        None => None,
        Some(default) => write_owner(default, site, own, parameter),
    }
}

/// Writes the owner of the type of a parameter, and then its predicates.
fn write_owner(
    default: WrittenDefault,
    site: Site,
    own: usize,
    parameter: &Parameter,
) -> Option<WrittenRules> {
    match write_default(default.terms, site.scope, site.known, &parameter.owner) {
        None => None,
        Some(owner) => {
            match write_predicates(owner.terms, own, site.known, &parameter.predicates) {
                None => None,
                Some(predicates) => Some(WrittenRules {
                    default: default.place,
                    owner: owner.place,
                    terms: predicates.terms,
                    predicates: predicates.predicates,
                }),
            }
        }
    }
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
    match write_rules(given.terms, site, scope, parameter) {
        None => None,
        Some(rules) => {
            let written = program::Parameter {
                label: parameter.label,
                declared: declared.clone(),
                term: own.place,
                given: given.place,
                owner: rules.owner,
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
    match write(writing.terms, site.scope, site.known, &outlet.body) {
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
    scales: Vec<GivenScale>,
    literals: Vec<Vec<usize>>,
}

/// The scale that a definition gives a unit of a family, by a term.
#[derive(Clone, Copy)]
struct GivenScale {
    definition: usize,
    family: usize,
    unit: usize,
    place: usize,
}

/// The terms written so far, and the scales that definitions give.
struct WrittenScales {
    terms: Vec<Node>,
    scales: Vec<GivenScale>,
}

fn write_scale(written: WrittenScales, site: Site, scale: &DefinedScale) -> Option<WrittenScales> {
    match write(written.terms, site.scope, site.known, &scale.term) {
        None => None,
        Some(term) => {
            let one = GivenScale {
                definition: site.definition,
                family: scale.family,
                unit: scale.unit,
                place: term.place,
            };
            Some(WrittenScales {
                terms: term.terms,
                scales: added(written.scales, one),
            })
        }
    }
}

fn then_scale(
    written: Option<WrittenScales>,
    site: Site,
    scale: &DefinedScale,
) -> Option<WrittenScales> {
    match written {
        None => None,
        Some(written) => write_scale(written, site, scale),
    }
}

fn write_scales(
    written: WrittenScales,
    site: Site,
    scales: &[DefinedScale],
) -> Option<WrittenScales> {
    let mut written = Some(written);
    let mut i = 0;
    while i < scales.len() {
        written = then_scale(written, site, &scales[i]);
        i += 1;
    }
    written
}

/// The terms written so far, and where the literal arguments of a definition are.
struct WrittenLiterals {
    terms: Vec<Node>,
    places: Vec<usize>,
}

fn write_literal(
    written: WrittenLiterals,
    site: Site,
    literal: &Literal,
) -> Option<WrittenLiterals> {
    match write(written.terms, site.scope, site.known, &literal.terms) {
        None => None,
        Some(term) => Some(WrittenLiterals {
            terms: term.terms,
            places: pushed(written.places, term.place),
        }),
    }
}

fn then_literal(
    written: Option<WrittenLiterals>,
    site: Site,
    literal: &Literal,
) -> Option<WrittenLiterals> {
    match written {
        None => None,
        Some(written) => write_literal(written, site, literal),
    }
}

fn write_literals(terms: Vec<Node>, site: Site, literals: &[Literal]) -> Option<WrittenLiterals> {
    let mut written = Some(WrittenLiterals {
        terms,
        places: Vec::new(),
    });
    let mut i = 0;
    while i < literals.len() {
        written = then_literal(written, site, &literals[i]);
        i += 1;
    }
    written
}

/// The sum of two numbers, or what is more than there is room for.
fn capped(a: usize, b: usize) -> usize {
    if a <= ROOM && b <= ROOM {
        a + b
    } else {
        ROOM
    }
}

/// The terms written so far, and where the bodies of a definition are.
struct WrittenBodies {
    terms: Vec<Node>,
    bodies: Vec<Placed>,
}

/// The variable that is the element: the last one.
fn element_of(body: &Body) -> usize {
    if body.variables.is_empty() {
        0
    } else {
        body.variables.len() - 1
    }
}

/// Writes a body; the bodies have the scopes from one on, the last body the first scope.
fn write_body(
    written: WrittenBodies,
    literals: &[Vec<usize>],
    first: usize,
    count: usize,
    body: &Body,
) -> Option<WrittenBodies> {
    let scope = capped(first, count - 1 - written.bodies.len());
    let known = Known {
        bodies: &written.bodies,
        literals,
    };
    match write(written.terms, scope, known, &body.terms) {
        None => None,
        Some(one) => {
            let placed = Placed {
                place: one.place,
                scope,
                element: element_of(body),
            };
            Some(WrittenBodies {
                terms: one.terms,
                bodies: pushed(written.bodies, placed),
            })
        }
    }
}

fn then_body(
    written: Option<WrittenBodies>,
    literals: &[Vec<usize>],
    first: usize,
    count: usize,
    body: &Body,
) -> Option<WrittenBodies> {
    match written {
        None => None,
        Some(written) => write_body(written, literals, first, count, body),
    }
}

fn write_bodies(
    terms: Vec<Node>,
    literals: &[Vec<usize>],
    first: usize,
    bodies: &[Body],
) -> Option<WrittenBodies> {
    let mut written = Some(WrittenBodies {
        terms,
        bodies: Vec::new(),
    });
    let mut i = 0;
    while i < bodies.len() {
        written = then_body(written, literals, first, bodies.len(), &bodies[i]);
        i += 1;
    }
    written
}

fn is_each(node: &Node) -> bool {
    matches!(&node.term, program::Term::Each(_))
}

/// The terms from one on that are list operators with a body.
fn operators_from(terms: &[Node], first: usize) -> Vec<usize> {
    let mut operators = Vec::new();
    let mut e = first;
    while e < terms.len() {
        if is_each(&terms[e]) {
            operators = pushed(operators, e);
        }
        e += 1;
    }
    operators
}

/// Variables of these types.
fn variables_from(types: &[Ty]) -> Vec<Variable> {
    let mut variables = Vec::new();
    let mut i = 0;
    while i < types.len() {
        let variable = Variable {
            declared: types[i].clone(),
        };
        variables = pushed(variables, variable);
        i += 1;
    }
    variables
}

/// The scopes written so far, with their variables.
struct Scopes {
    scopes: Vec<Scope>,
    variables: Vec<Vec<Variable>>,
}

/// The scopes with those of the bodies, the last body first, which the operators have in order. Only
/// a program that has no room for all terms has fewer operators than bodies.
fn with_bodies(scopes: Scopes, d: usize, operators: &[usize], bodies: &[Body]) -> Scopes {
    let mut scopes = scopes;
    let mut left = bodies.len();
    while left > 0 {
        left -= 1;
        if left < operators.len() {
            scopes = Scopes {
                scopes: added(scopes.scopes, Scope::Body(operators[left], d)),
                variables: added(scopes.variables, variables_from(&bodies[left].variables)),
            };
        }
    }
    scopes
}

/// What is written before a definition.
struct Before {
    definitions: Vec<program::Definition>,
    scales: Vec<GivenScale>,
}

/// What is written of a definition, but for its scales and its literal arguments.
struct Rest {
    scopes: Vec<Scope>,
    variables: Vec<Vec<Variable>>,
    parameters: Vec<program::Parameter>,
    outlets: Vec<program::Outlet>,
    providers: Vec<program::Provider>,
}

/// What is written, with a definition more, and where its literal arguments are.
struct Finished {
    terms: Vec<Node>,
    scopes: Vec<Scope>,
    variables: Vec<Vec<Variable>>,
    definitions: Vec<program::Definition>,
    scales: Vec<GivenScale>,
    places: Vec<usize>,
}

/// What is written, with a definition more, whose terms are those from one on.
fn with_definition(
    before: Before,
    site: Site,
    first: usize,
    rest: Rest,
    written: WrittenLiterals,
    bodies: &[Body],
) -> Option<Finished> {
    let scopes = Scopes {
        scopes: rest.scopes,
        variables: rest.variables,
    };
    let operators = operators_from(&written.terms, first);
    let scopes = with_bodies(scopes, site.definition, &operators, bodies);
    let definition = program::Definition {
        scope: site.scope,
        provider_scope: site.scope + 1,
        parameters: rest.parameters,
        outlets: rest.outlets,
        providers: rest.providers,
        applications: applications_from(&written.terms, first),
    };
    Some(Finished {
        terms: written.terms,
        scopes: scopes.scopes,
        variables: scopes.variables,
        definitions: pushed(before.definitions, definition),
        scales: before.scales,
        places: written.places,
    })
}

/// Writes the literal arguments of a definition, after its scales.
fn finish_literals(
    before: Before,
    site: Site,
    first: usize,
    rest: Rest,
    terms: Vec<Node>,
    definition: &Definition,
) -> Option<Finished> {
    match write_literals(terms, site, &definition.literals) {
        None => None,
        Some(written) => with_definition(before, site, first, rest, written, &definition.bodies),
    }
}

/// Writes the scales that a definition gives, after its providers.
fn finish_definition(
    before: Before,
    site: Site,
    first: usize,
    rest: Rest,
    terms: Vec<Node>,
    definition: &Definition,
) -> Option<Finished> {
    let written = WrittenScales {
        terms,
        scales: before.scales,
    };
    match write_scales(written, site, &definition.scales) {
        None => None,
        Some(written) => {
            let before = Before {
                definitions: before.definitions,
                scales: written.scales,
            };
            finish_literals(before, site, first, rest, written.terms, definition)
        }
    }
}

/// Writes the providers of a definition, after its results.
fn write_bindings(
    before: Before,
    site: Site,
    first: usize,
    writing: Writing,
    definition: &Definition,
) -> Option<Finished> {
    match write_providers(
        writing.terms,
        site.scope + 1,
        site.known,
        &definition.providers,
    ) {
        None => None,
        Some(written) => {
            let rest = Rest {
                scopes: writing.scopes,
                variables: writing.variables,
                parameters: writing.parameters,
                outlets: writing.outlets,
                providers: written.providers,
            };
            finish_definition(before, site, first, rest, written.terms, definition)
        }
    }
}

/// The scopes with that of a definition, and that of its providers.
fn with_scopes(scopes: Scopes, d: usize) -> Scopes {
    let names = added(scopes.scopes, Scope::Definition(d));
    let variables = added(scopes.variables, Vec::new());
    Scopes {
        scopes: added(names, Scope::Provider(d)),
        variables: added(variables, Vec::new()),
    }
}

/// Writes a definition after its bodies.
fn write_rest(
    before: Before,
    scopes: Scopes,
    written: WrittenBodies,
    literals: &[Vec<usize>],
    first: usize,
    definition: &Definition,
) -> Option<Finished> {
    let site = Site {
        definition: before.definitions.len(),
        scope: scopes.scopes.len(),
        known: Known {
            bodies: &written.bodies,
            literals,
        },
    };
    let scopes = with_scopes(scopes, site.definition);
    let writing = Writing {
        terms: written.terms,
        scopes: scopes.scopes,
        variables: scopes.variables,
        parameters: Vec::new(),
        outlets: Vec::new(),
    };
    let writing = write_parameters(writing, site, &definition.parameters);
    match write_outlets(writing, site, &definition.outlets) {
        None => None,
        Some(writing) => write_bindings(before, site, first, writing, definition),
    }
}

/// A definition has a scope, one for its providers, one for the predicates of every parameter, and
/// one for every body.
fn write_definition(numbering: Numbering, definition: &Definition) -> Option<Numbering> {
    let literals = numbering.literals;
    let first = numbering.terms.len();
    let scope = numbering.scopes.len();
    let bodies = capped(capped(scope, 2), definition.parameters.len());
    match write_bodies(numbering.terms, &literals, bodies, &definition.bodies) {
        None => None,
        Some(written) => {
            let scopes = Scopes {
                scopes: numbering.scopes,
                variables: numbering.variables,
            };
            let before = Before {
                definitions: numbering.definitions,
                scales: numbering.scales,
            };
            let finished = write_rest(before, scopes, written, &literals, first, definition);
            with_literals(finished, literals)
        }
    }
}

/// What is written, with where the literal arguments of all definitions so far are.
fn with_literals(finished: Option<Finished>, literals: Vec<Vec<usize>>) -> Option<Numbering> {
    match finished {
        None => None,
        Some(finished) => Some(Numbering {
            terms: finished.terms,
            scopes: finished.scopes,
            variables: finished.variables,
            definitions: finished.definitions,
            scales: finished.scales,
            literals: pushed(literals, finished.places),
        }),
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

/// The definitions that give a unit of a family its scale.
fn declarers(scales: &[GivenScale], family: usize, unit: usize) -> Vec<Declarer> {
    let mut declarers = Vec::new();
    let mut i = 0;
    while i < scales.len() {
        if scales[i].family == family && scales[i].unit == unit {
            let declarer = Declarer {
                definition: scales[i].definition,
                term: scales[i].place,
            };
            declarers = pushed(declarers, declarer);
        }
        i += 1;
    }
    declarers
}

fn unit_of(scales: &[GivenScale], family: usize, unit: usize, scale: &Scale) -> program::Unit {
    match scale {
        Scale::Literal(q) => program::Unit {
            scale: program::Scale::Literal(q.clone()),
        },
        Scale::Dynamic => program::Unit {
            scale: program::Scale::Dynamic(declarers(scales, family, unit)),
        },
    }
}

fn family_of(scales: &[GivenScale], f: usize, family: &Family) -> program::Family {
    let mut units = Vec::new();
    let mut u = 0;
    while u < family.units.len() {
        units = pushed(units, unit_of(scales, f, u, &family.units[u]));
        u += 1;
    }
    program::Family {
        kind: family.kind,
        units,
    }
}

fn families_of(scales: &[GivenScale], families: &[Family]) -> Vec<program::Family> {
    let mut written = Vec::new();
    let mut f = 0;
    while f < families.len() {
        written = pushed(written, family_of(scales, f, &families[f]));
        f += 1;
    }
    written
}

fn written(
    before: Before,
    scopes: Scopes,
    first: usize,
    rest: WrittenImplicits,
    program: &Program,
) -> Option<program::Program> {
    let applications = applications_from(&rest.terms, first);
    Some(program::Program {
        definitions: before.definitions,
        families: families_of(&before.scales, &program.families),
        implicits: rest.implicits,
        scopes: scopes.scopes,
        variables: scopes.variables,
        terms: rest.terms,
        root: program.root,
        applications,
    })
}

/// Writes the implicit parameters of a program after its definitions.
fn number_after(numbering: Numbering, program: &Program) -> Option<program::Program> {
    let first = numbering.terms.len();
    match write_implicits(numbering.terms, &numbering.literals, &program.implicits) {
        None => None,
        Some(rest) => {
            let before = Before {
                definitions: numbering.definitions,
                scales: numbering.scales,
            };
            let scopes = Scopes {
                scopes: numbering.scopes,
                variables: numbering.variables,
            };
            written(before, scopes, first, rest, program)
        }
    }
}

/// What is seen of the terms of a definition with so many bodies: the body that the next operator has,
/// when those before it have the bodies before that; and which literal arguments of which definitions
/// applications have.
struct Seen {
    bodies: usize,
    next: Option<usize>,
    used: Vec<Vec<bool>>,
}

/// The body after one that an operator has, when that is the next one.
fn body_after(next: Option<usize>, bodies: usize, body: usize) -> Option<usize> {
    match next {
        None => None,
        Some(next) => {
            if body == next && next < bodies {
                Some(next + 1)
            } else {
                None
            }
        }
    }
}

fn see_body(seen: Seen, body: usize) -> Seen {
    Seen {
        bodies: seen.bodies,
        next: body_after(seen.next, seen.bodies, body),
        used: seen.used,
    }
}

fn use_literal(mut used: Vec<Vec<bool>>, definition: usize, k: usize) -> Vec<Vec<bool>> {
    if definition < used.len() && k < used[definition].len() {
        used[definition][k] = true;
        used
    } else {
        used
    }
}

fn use_argument(used: Vec<Vec<bool>>, definition: usize, argument: &Argument) -> Vec<Vec<bool>> {
    match argument.literal {
        None => used,
        Some(k) => use_literal(used, definition, k),
    }
}

fn use_arguments(
    used: Vec<Vec<bool>>,
    definition: usize,
    arguments: &[Argument],
) -> Vec<Vec<bool>> {
    let mut used = used;
    let mut i = 0;
    while i < arguments.len() {
        used = use_argument(used, definition, &arguments[i]);
        i += 1;
    }
    used
}

fn see_application(seen: Seen, application: &Application) -> Seen {
    Seen {
        bodies: seen.bodies,
        next: seen.next,
        used: use_arguments(seen.used, application.definition, &application.arguments),
    }
}

fn see_term(seen: Seen, term: &Term) -> Seen {
    match &term.form {
        Form::Each(_, body) => see_body(seen, *body),
        Form::Sum(sum) => see_body(seen, sum.body),
        Form::Apply(application) => see_application(seen, application),
        _ => seen,
    }
}

fn see_terms(seen: Seen, terms: &[Term]) -> Seen {
    let mut seen = seen;
    let mut i = 0;
    while i < terms.len() {
        seen = see_term(seen, &terms[i]);
        i += 1;
    }
    seen
}

/// Sees so many lists of terms.
fn see_all<'a, F: Fn(usize) -> &'a [Term]>(seen: Seen, count: usize, terms: F) -> Seen {
    let mut seen = seen;
    let mut i = 0;
    while i < count {
        seen = see_terms(seen, terms(i));
        i += 1;
    }
    seen
}

fn see_default(seen: Seen, default: &Option<Vec<Term>>) -> Seen {
    match default {
        None => seen,
        Some(terms) => see_terms(seen, terms),
    }
}

fn see_parameter(seen: Seen, parameter: &Parameter) -> Seen {
    let predicates = &parameter.predicates;
    let seen = see_default(seen, &parameter.default);
    let seen = see_default(seen, &parameter.owner);
    see_all(seen, predicates.len(), |i| &predicates[i].condition)
}

fn see_parameters(seen: Seen, parameters: &[Parameter]) -> Seen {
    let mut seen = seen;
    let mut x = 0;
    while x < parameters.len() {
        seen = see_parameter(seen, &parameters[x]);
        x += 1;
    }
    seen
}

/// Sees the terms of a definition, in the order in which they are written.
fn see_definition(used: Vec<Vec<bool>>, definition: &Definition) -> Seen {
    let bodies = &definition.bodies;
    let outlets = &definition.outlets;
    let providers = &definition.providers;
    let scales = &definition.scales;
    let literals = &definition.literals;
    let seen = Seen {
        bodies: bodies.len(),
        next: Some(0),
        used,
    };
    let seen = see_all(seen, bodies.len(), |i| &bodies[i].terms);
    let seen = see_parameters(seen, &definition.parameters);
    let seen = see_all(seen, outlets.len(), |i| &outlets[i].body);
    let seen = see_all(seen, providers.len(), |i| &providers[i].term);
    let seen = see_all(seen, scales.len(), |i| &scales[i].term);
    see_all(seen, literals.len(), |i| &literals[i].terms)
}

/// The operators of a definition have its bodies in order, each once.
fn used_by(seen: Seen) -> Option<Vec<Vec<bool>>> {
    match seen.next {
        None => None,
        Some(next) => {
            if next == seen.bodies {
                Some(seen.used)
            } else {
                None
            }
        }
    }
}

fn is_scale_dynamic(scale: &Scale) -> bool {
    matches!(scale, Scale::Dynamic)
}

fn is_dynamic(families: &[Family], family: usize, unit: usize) -> bool {
    family < families.len()
        && unit < families[family].units.len()
        && is_scale_dynamic(&families[family].units[unit])
}

/// A parameter has an owner only when its type has a measure.
fn is_owner_used(parameter: &Parameter) -> bool {
    parameter.owner.is_none() || base_measure(&parameter.declared.base).is_some()
}

/// Only parameters of measures have owners, and the units that have scales are dynamic.
fn are_sizes_used(families: &[Family], definition: &Definition) -> bool {
    let parameters = &definition.parameters;
    let scales = &definition.scales;
    all(parameters.len(), |x| is_owner_used(&parameters[x]))
        && all(scales.len(), |i| {
            is_dynamic(families, scales[i].family, scales[i].unit)
        })
}

/// Sees a definition; nothing when it has parts that nothing uses.
fn use_definition(
    used: Vec<Vec<bool>>,
    families: &[Family],
    definition: &Definition,
) -> Option<Vec<Vec<bool>>> {
    if are_sizes_used(families, definition) {
        used_by(see_definition(used, definition))
    } else {
        None
    }
}

fn then_use(
    used: Option<Vec<Vec<bool>>>,
    families: &[Family],
    definition: &Definition,
) -> Option<Vec<Vec<bool>>> {
    match used {
        None => None,
        Some(used) => use_definition(used, families, definition),
    }
}

fn use_definitions(used: Vec<Vec<bool>>, program: &Program) -> Option<Vec<Vec<bool>>> {
    let mut used = Some(used);
    let mut d = 0;
    while d < program.definitions.len() {
        used = then_use(used, &program.families, &program.definitions[d]);
        d += 1;
    }
    used
}

/// Sees the root binding terms, which have no bodies.
fn see_implicits(used: Vec<Vec<bool>>, implicits: &[Implicit]) -> Seen {
    let seen = Seen {
        bodies: 0,
        next: None,
        used,
    };
    see_all(seen, implicits.len(), |g| &implicits[g].root)
}

fn falses(count: usize) -> Vec<bool> {
    let mut falses = Vec::new();
    let mut i = 0;
    while i < count {
        falses = pushed(falses, false);
        i += 1;
    }
    falses
}

/// No literal argument is used.
fn unused(definitions: &[Definition]) -> Vec<Vec<bool>> {
    let mut unused = Vec::new();
    let mut d = 0;
    while d < definitions.len() {
        unused = pushed(unused, falses(definitions[d].literals.len()));
        d += 1;
    }
    unused
}

fn are_true(values: &[bool]) -> bool {
    all(values.len(), |i| values[i])
}

/// Every literal argument is used.
fn are_all_used(used: &[Vec<bool>]) -> bool {
    all(used.len(), |d| are_true(&used[d]))
}

/// The operators of every definition have its bodies in order, each once; only parameters of measures
/// have owners; the units to which definitions give scales are dynamic; and every literal argument is
/// one of some application. The tree says so and not the program, which has no room for all terms.
fn is_all_used(program: &Program) -> bool {
    match use_definitions(unused(&program.definitions), program) {
        None => false,
        Some(used) => are_all_used(&see_implicits(used, &program.implicits).used),
    }
}

/// Writes a tree down; nothing when it is not whole.
fn write_program(program: &Program) -> Option<program::Program> {
    let numbering = Numbering {
        terms: Vec::new(),
        scopes: pushed(Vec::new(), Scope::Root),
        variables: pushed(Vec::new(), Vec::new()),
        definitions: Vec::new(),
        scales: Vec::new(),
        literals: Vec::new(),
    };
    match write_definitions(numbering, &program.definitions) {
        None => None,
        Some(numbering) => number_after(numbering, program),
    }
}

/// The program that a tree is written as; nothing when a root binding, a default, an owner, a
/// condition of a predicate, a body, a provider, a scale or a literal argument is not one tree, when
/// an application has a literal argument that its definition does not list, or when the tree has
/// parts that nothing uses.
pub fn number(program: &Program) -> Option<program::Program> {
    if is_all_used(program) {
        write_program(program)
    } else {
        None
    }
}
