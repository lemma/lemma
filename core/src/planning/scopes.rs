//! The premises of scope of terms (`CORE.md` 6.1).

use crate::ir::program::{
    Application, Argument, Branch, Definition, Each, ListOperator, Node, Operator, Program,
    Provider, Scope, Sizing, Term, Total,
};
use crate::ir::queries::{
    definition_of, field_count, find_field, valid_definition, variable_count,
};
use crate::math::loops::all;

fn is_given_term(node: &Node) -> bool {
    matches!(&node.term, Term::Given(_))
}

/// The term has the scope, and is no request value: only its parameter reads that (7.8).
pub fn has_scope(program: &Program, e: usize, scope: usize) -> bool {
    e < program.terms.len() && program.terms[e].scope == scope && !is_given_term(&program.terms[e])
}

pub fn is_position(found: Option<usize>, l: usize) -> bool {
    match found {
        None => false,
        Some(k) => k == l,
    }
}

fn operand_scoped(program: &Program, operands: &[usize], scope: usize, i: usize) -> bool {
    has_scope(program, operands[i], scope)
}

fn operands_scoped(program: &Program, operands: &[usize], scope: usize) -> bool {
    all(operands.len(), |i| {
        operand_scoped(program, operands, scope, i)
    })
}

fn branch_scoped(program: &Program, branches: &[Branch], scope: usize, i: usize) -> bool {
    has_scope(program, branches[i].condition, scope) && has_scope(program, branches[i].body, scope)
}

fn branches_scoped(program: &Program, branches: &[Branch], scope: usize) -> bool {
    all(branches.len(), |i| {
        branch_scoped(program, branches, scope, i)
    })
}

/// The parameter whose place a term of a scope is.
pub fn parameter_at(program: &Program, scope: Scope, x: usize) -> bool {
    match scope {
        Scope::Definition(d) => {
            d < program.definitions.len() && x < program.definitions[d].parameters.len()
        }
        _ => false,
    }
}

fn parameter_scoped(program: &Program, e: usize, scope: Scope, x: usize) -> bool {
    match scope {
        Scope::Definition(d) => {
            parameter_at(program, scope, x) && program.definitions[d].parameters[x].term == e
        }
        _ => false,
    }
}

fn read_scoped(program: &Program, scope: usize, l: usize) -> bool {
    match valid_definition(program, scope) {
        None => false,
        Some(d) => l < field_count(&program.definitions[d]),
    }
}

fn given_scoped(program: &Program, e: usize, scope: Scope, x: usize) -> bool {
    match scope {
        Scope::Definition(d) => {
            parameter_at(program, scope, x) && program.definitions[d].parameters[x].given == e
        }
        _ => false,
    }
}

fn binder_scoped(program: &Program, scope: usize, k: usize) -> bool {
    k < variable_count(program, scope)
}

/// The scope is of the body of the term, in the definition of its own scope.
fn is_body_scope(program: &Program, e: usize, outer: usize, scope: usize) -> bool {
    if scope < program.scopes.len() {
        match program.scopes[scope] {
            Scope::Body(other, d) => {
                other == e && is_position(definition_of(program.scopes[outer]), d)
            }
            _ => false,
        }
    } else {
        false
    }
}

/// The term is the last variable of its scope.
fn is_element_term(program: &Program, e: usize, scope: usize) -> bool {
    has_scope(program, e, scope) && reads_variable(&program.terms[e], scope_last(program, scope))
}

fn scope_last(program: &Program, scope: usize) -> usize {
    let count = variable_count(program, scope);
    if count == 0 {
        0
    } else {
        count - 1
    }
}

fn reads_variable(node: &Node, k: usize) -> bool {
    match &node.term {
        Term::Binder(j) => *j == k,
        _ => false,
    }
}

fn operator_scoped(program: &Program, operator: ListOperator, outer: usize, scope: usize) -> bool {
    match operator {
        ListOperator::Find(y) => is_element_term(program, y, scope),
        ListOperator::Sum(total) => total_scoped(program, total, outer),
        _ => true,
    }
}

fn total_scoped(program: &Program, total: Total, outer: usize) -> bool {
    match total {
        Total::Amount(_) => true,
        Total::Loose(family) => family < program.families.len(),
        Total::Owned(family, e) => family < program.families.len() && has_scope(program, e, outer),
    }
}

/// 6.1: the body of a list operator has a scope of its own, with one variable more.
fn each_scoped(program: &Program, e: usize, outer: usize, each: Each) -> bool {
    has_scope(program, each.list, outer)
        && is_body_scope(program, e, outer, each.scope)
        && outer < each.scope
        && has_scope(program, each.body, each.scope)
        && variable_count(program, each.scope) > variable_count(program, outer)
        && variable_count(program, each.scope) - variable_count(program, outer) == 1
        && operator_scoped(program, each.operator, outer, each.scope)
}

fn has_field(program: &Program, definitions: &[usize], label: usize, i: usize) -> bool {
    definitions[i] < program.definitions.len()
        && find_field(&program.definitions[definitions[i]], label).is_some()
}

fn have_field(program: &Program, definitions: &[usize], label: usize) -> bool {
    all(definitions.len(), |i| {
        has_field(program, definitions, label, i)
    })
}

/// Every parameter before this one is lower.
fn argument_scope(argument: Argument, scope: usize, inner: usize) -> usize {
    if argument.literal {
        inner
    } else {
        scope
    }
}

fn is_quantity(node: &Node) -> bool {
    matches!(&node.term, Term::Quantity(_))
}

fn is_quantity_at(program: &Program, e: usize) -> bool {
    e < program.terms.len() && is_quantity(&program.terms[e])
}

fn are_two_quantities(program: &Program, operands: &[usize]) -> bool {
    operands.len() == 2
        && is_quantity_at(program, operands[0])
        && is_quantity_at(program, operands[1])
}

/// A measure literal, or a range of two.
fn is_literal_term(program: &Program, node: &Node) -> bool {
    match &node.term {
        Term::Quantity(_) => true,
        Term::Primitive(Operator::Range, operands) => are_two_quantities(program, operands),
        _ => false,
    }
}

fn is_literal_argument(program: &Program, argument: Argument) -> bool {
    !argument.literal
        || (argument.term < program.terms.len()
            && is_literal_term(program, &program.terms[argument.term]))
}

fn argument_scoped(
    program: &Program,
    arguments: &[Argument],
    scope: usize,
    inner: usize,
    i: usize,
) -> bool {
    has_scope(
        program,
        arguments[i].term,
        argument_scope(arguments[i], scope, inner),
    ) && is_literal_argument(program, arguments[i])
        && (i == 0 || arguments[i - 1].parameter < arguments[i].parameter)
}

fn arguments_scoped(program: &Program, arguments: &[Argument], scope: usize, inner: usize) -> bool {
    all(arguments.len(), |i| {
        argument_scoped(program, arguments, scope, inner, i)
    })
}

fn parameters_exist(callee: &Definition, arguments: &[Argument], i: usize) -> bool {
    arguments[i].parameter < callee.parameters.len()
}

fn arguments_exist(callee: &Definition, arguments: &[Argument]) -> bool {
    all(arguments.len(), |i| parameters_exist(callee, arguments, i))
}

/// Every implicit before this one is lower.
fn provider_scoped(program: &Program, providers: &[Provider], scope: usize, i: usize) -> bool {
    has_scope(program, providers[i].term, scope)
        && providers[i].implicit < program.implicits.len()
        && !program.implicits[providers[i].implicit].fixed
        && (i == 0 || providers[i - 1].implicit < providers[i].implicit)
}

pub fn providers_scoped(program: &Program, providers: &[Provider], scope: usize) -> bool {
    all(providers.len(), |i| {
        provider_scoped(program, providers, scope, i)
    })
}

/// The term is the one its name stands for.
fn is_named(applications: &[usize], name: usize, e: usize) -> bool {
    name < applications.len() && applications[name] == e
}

/// The scope is not of the body of a list operator.
fn is_bodyless(scope: Scope) -> bool {
    !matches!(scope, Scope::Body(_, _))
}

fn application_scoped(
    program: &Program,
    e: usize,
    scope: Scope,
    application: &Application,
) -> bool {
    is_bodyless(scope) && application_named(program, e, scope, application)
}

/// 6.2: the definitions that a term of a scope may apply are below this one. The name is one of
/// its scope.
fn application_named(program: &Program, e: usize, scope: Scope, application: &Application) -> bool {
    match definition_of(scope) {
        None => {
            application.definition < program.definitions.len()
                && is_named(&program.applications, application.name, e)
        }
        Some(d) => {
            d < program.definitions.len()
                && application.definition < d
                && is_named(&program.definitions[d].applications, application.name, e)
        }
    }
}

fn apply_scoped(program: &Program, e: usize, node: &Node, application: &Application) -> bool {
    application_scoped(program, e, program.scopes[node.scope], application)
        && arguments_scoped(
            program,
            &application.arguments,
            node.scope,
            program.definitions[application.definition].scope,
        )
        && arguments_exist(
            &program.definitions[application.definition],
            &application.arguments,
        )
        && providers_scoped(program, &application.providers, node.scope)
}

/// The term, if there is one, has the scope.
pub fn option_scoped(program: &Program, term: Option<usize>, scope: usize) -> bool {
    match term {
        None => true,
        Some(e) => has_scope(program, e, scope),
    }
}

/// The unit is one of a family of the program.
pub fn is_unit(program: &Program, family: usize, unit: usize) -> bool {
    family < program.families.len() && unit < program.families[family].units.len()
}

fn sizing_scoped(program: &Program, sizing: Sizing, count: usize, scope: usize) -> bool {
    match sizing {
        Sizing::Keep(j) => j < count,
        Sizing::Fresh(family, owner) => {
            family < program.families.len() && option_scoped(program, owner, scope)
        }
    }
}

fn term_scoped(program: &Program, e: usize, node: &Node) -> bool {
    match &node.term {
        Term::Boolean(_) => true,
        Term::Number(_) => true,
        Term::Ratio(_) => true,
        Term::Parameter(x) => parameter_scoped(program, e, program.scopes[node.scope], *x),
        Term::Read(l) => read_scoped(program, node.scope, *l),
        Term::Given(x) => given_scoped(program, e, program.scopes[node.scope], *x),
        Term::Binder(k) => binder_scoped(program, node.scope, *k),
        Term::Implicit(g) => *g < program.implicits.len(),
        Term::Project(a, label, definitions) => {
            has_scope(program, *a, node.scope) && have_field(program, definitions, *label)
        }
        Term::Apply(application) => apply_scoped(program, e, node, application),
        Term::Primitive(_, operands) => operands_scoped(program, operands, node.scope),
        Term::Junction(_, operands) => operands_scoped(program, operands, node.scope),
        Term::Choose(default, branches) => {
            has_scope(program, *default, node.scope)
                && branches_scoped(program, branches, node.scope)
        }
        Term::Veto(_) => true,
        Term::Probe(a) => has_scope(program, *a, node.scope),
        Term::List(elements) => operands_scoped(program, elements, node.scope),
        Term::Each(each) => each_scoped(program, e, node.scope, *each),
        Term::End(_, list) => has_scope(program, *list, node.scope),
        Term::Own => definition_of(program.scopes[node.scope]).is_some(),
        Term::Quantity(q) => {
            is_unit(program, q.family, q.unit) && option_scoped(program, q.owner, node.scope)
        }
        Term::Magnitude(m) => {
            is_unit(program, m.family, m.unit) && has_scope(program, m.measure, node.scope)
        }
        Term::Sized(_, operands, sizing) => {
            operands_scoped(program, operands, node.scope)
                && sizing_scoped(program, *sizing, operands.len(), node.scope)
        }
        Term::Text(_) => true,
        Term::Date(_) => true,
        Term::Time(_) => true,
        Term::Instant => matches!(program.scopes[node.scope], Scope::Root),
    }
}

/// 6.1, for one term.
pub fn is_scoped(program: &Program, e: usize) -> bool {
    program.terms[e].scope < program.scopes.len() && term_scoped(program, e, &program.terms[e])
}
