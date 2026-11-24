//! A tree of the IR, written down as a program (`CORE.md` 5).
//!
//! What has no room is left out, and makes the program larger than planning accepts (6.6).

use crate::ir::program;
use crate::ir::program::{Node, Program, Scope, Ty, Variable};
use crate::ir::tree::{Branch, Definition, Form, Outlet, Parameter, Term};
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

/// The terms written so far, and where those of a list are.
struct WrittenList {
    terms: Vec<Node>,
    places: Vec<usize>,
}

/// The terms written so far, and the branches of a choice.
struct WrittenBranches {
    terms: Vec<Node>,
    branches: Vec<program::Branch>,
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

fn push(terms: Vec<Node>, ty: &Ty, term: program::Term) -> Written {
    let place = terms.len();
    let node = Node {
        scope: SCOPE,
        ty: ty.clone(),
        term,
    };
    Written {
        terms: added(terms, node),
        place,
    }
}

/// Writes a term, after the terms that are its parts.
fn write(terms: Vec<Node>, term: &Term) -> Written {
    match &term.form {
        Form::Boolean(b) => push(terms, &term.ty, program::Term::Boolean(*b)),
        Form::Number(q) => push(terms, &term.ty, program::Term::Number(q.clone())),
        Form::Read(l) => push(terms, &term.ty, program::Term::Read(*l)),
        Form::Primitive(operator, operands) => {
            let list = write_list(terms, operands, Vec::new());
            let written = program::Term::Primitive(*operator, list.places);
            push(list.terms, &term.ty, written)
        }
        Form::Junction(absorbing, operands) => {
            let list = write_list(terms, operands, Vec::new());
            let written = program::Term::Junction(*absorbing, list.places);
            push(list.terms, &term.ty, written)
        }
        Form::Choose(default, branches) => {
            let default = write(terms, default);
            let list = write_branches(default.terms, branches, Vec::new());
            let written = program::Term::Choose(default.place, list.branches);
            push(list.terms, &term.ty, written)
        }
        Form::Veto(kind, message) => push(terms, &term.ty, program::Term::Veto(*kind, *message)),
        Form::Probe(operand) => {
            let operand = write(terms, operand);
            let written = program::Term::Probe(operand.place);
            push(operand.terms, &term.ty, written)
        }
    }
}

/// Writes the terms of a list, from the one after the places.
fn write_list(terms: Vec<Node>, list: &[Term], places: Vec<usize>) -> WrittenList {
    if places.len() < list.len() {
        let written = write(terms, &list[places.len()]);
        write_list(written.terms, list, pushed(places, written.place))
    } else {
        WrittenList { terms, places }
    }
}

/// Writes the branches of a choice, from the one after those written.
fn write_branches(
    terms: Vec<Node>,
    list: &[Branch],
    branches: Vec<program::Branch>,
) -> WrittenBranches {
    if branches.len() < list.len() {
        let condition = write(terms, &list[branches.len()].condition);
        let body = write(condition.terms, &list[branches.len()].body);
        let branch = program::Branch {
            condition: condition.place,
            body: body.place,
        };
        write_branches(body.terms, list, pushed(branches, branch))
    } else {
        WrittenBranches { terms, branches }
    }
}

fn write_default(terms: Vec<Node>, default: &Option<Term>) -> WrittenDefault {
    match default {
        None => WrittenDefault { terms, place: None },
        Some(term) => {
            let written = write(terms, term);
            WrittenDefault {
                terms: written.terms,
                place: Some(written.place),
            }
        }
    }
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

/// A parameter has a term of its own, one of its request value, and a scope for its predicates.
fn write_parameter(writing: Writing, parameter: &Parameter) -> Writing {
    let x = writing.parameters.len();
    let declared = &parameter.declared;
    let own = push(writing.terms, declared, program::Term::Parameter(x));
    let given = push(own.terms, declared, program::Term::Given(x));
    let default = write_default(given.terms, &parameter.default);
    let written = program::Parameter {
        label: parameter.label,
        declared: declared.clone(),
        term: own.place,
        given: given.place,
        owner: None,
        default: default.place,
        predicates: Vec::new(),
        scope: writing.scopes.len(),
    };
    Writing {
        terms: default.terms,
        scopes: added(writing.scopes, Scope::Predicate(0, x)),
        variables: added(writing.variables, variables_of(declared)),
        parameters: pushed(writing.parameters, written),
        outlets: writing.outlets,
    }
}

fn write_parameters(mut writing: Writing, parameters: &[Parameter]) -> Writing {
    let mut x = 0;
    while x < parameters.len() {
        writing = write_parameter(writing, &parameters[x]);
        x += 1;
    }
    writing
}

fn write_outlet(writing: Writing, outlet: &Outlet) -> Writing {
    let body = write(writing.terms, &outlet.body);
    let written = program::Outlet {
        label: outlet.label,
        declared: outlet.declared.clone(),
        body: body.place,
    };
    Writing {
        terms: body.terms,
        scopes: writing.scopes,
        variables: writing.variables,
        parameters: writing.parameters,
        outlets: pushed(writing.outlets, written),
    }
}

fn write_outlets(mut writing: Writing, outlets: &[Outlet]) -> Writing {
    let mut i = 0;
    while i < outlets.len() {
        writing = write_outlet(writing, &outlets[i]);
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

fn written(writing: Writing) -> Program {
    let definition = program::Definition {
        scope: SCOPE,
        provider_scope: PROVIDERS,
        parameters: writing.parameters,
        outlets: writing.outlets,
        providers: Vec::new(),
        applications: Vec::new(),
    };
    Program {
        definitions: pushed(Vec::new(), definition),
        families: Vec::new(),
        implicits: Vec::new(),
        scopes: writing.scopes,
        variables: writing.variables,
        terms: writing.terms,
        root: 0,
        applications: Vec::new(),
    }
}

/// The program that a definition is written as.
pub fn number(definition: &Definition) -> Program {
    let writing = Writing {
        terms: Vec::new(),
        scopes: first_scopes(),
        variables: first_variables(),
        parameters: Vec::new(),
        outlets: Vec::new(),
    };
    let writing = write_parameters(writing, &definition.parameters);
    written(write_outlets(writing, &definition.outlets))
}
