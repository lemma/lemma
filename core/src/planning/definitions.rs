//! The premises of definitions, implicit parameters and the root (`CORE.md` 5.1, 6.4).

use crate::ir::program::{
    Definition, Implicit, Node, Outlet, Owned, Parameter, Path, Predicate, Program, Scope, Term, Ty,
};
use crate::ir::queries::{definition_of, field_count, field_label, find_field, variable_count};
use crate::ir::types::{
    base_measure, fits, has_index, is_free, is_rowless, is_well_formed, row_definition, Kind,
};
use crate::math::loops::all;
use crate::planning::operands::{has_kind, has_type};
use crate::planning::paths::owner_spells;
use crate::planning::ranking::{Level, Ranking};
use crate::planning::ranks::{is_bound_below, providers_ranked};
use crate::planning::rejections::{first, Premise};
use crate::planning::scopes::{has_scope, is_position, option_scoped, providers_scoped};
use crate::planning::typing::{all_provided, providers_typed, within};

fn label_first(definition: &Definition, l: usize) -> bool {
    is_position(find_field(definition, field_label(definition, l)), l)
}

/// 5.1: the labels of a definition are distinct.
pub fn are_labels_distinct(definition: &Definition) -> bool {
    all(field_count(definition), |l| label_first(definition, l))
}

fn is_definition_scope(program: &Program, scope: usize, d: usize) -> bool {
    if scope < program.scopes.len() {
        match program.scopes[scope] {
            Scope::Definition(other) => other == d,
            _ => false,
        }
    } else {
        false
    }
}

fn is_provider_scope(program: &Program, scope: usize, d: usize) -> bool {
    if scope < program.scopes.len() {
        match program.scopes[scope] {
            Scope::Provider(other) => other == d,
            _ => false,
        }
    } else {
        false
    }
}

fn is_predicate_scope(program: &Program, scope: usize, d: usize, x: usize) -> bool {
    if scope < program.scopes.len() {
        match program.scopes[scope] {
            Scope::Predicate(other, y) => other == d && y == x,
            _ => false,
        }
    } else {
        false
    }
}

fn is_parameter_term(node: &Node, x: usize) -> bool {
    match &node.term {
        Term::Parameter(y) => *y == x,
        _ => false,
    }
}

fn is_own(program: &Program, e: usize, scope: usize, x: usize) -> bool {
    has_scope(program, e, scope) && is_parameter_term(&program.terms[e], x)
}

fn is_given_term(node: &Node, x: usize) -> bool {
    match &node.term {
        Term::Given(y) => *y == x,
        _ => false,
    }
}

fn is_given(program: &Program, e: usize, scope: usize, x: usize) -> bool {
    e < program.terms.len()
        && program.terms[e].scope == scope
        && is_given_term(&program.terms[e], x)
}

fn predicate_scoped(program: &Program, predicates: &[Predicate], scope: usize, i: usize) -> bool {
    has_scope(program, predicates[i].condition, scope)
}

fn predicates_scoped(program: &Program, predicates: &[Predicate], scope: usize) -> bool {
    all(predicates.len(), |i| {
        predicate_scoped(program, predicates, scope, i)
    })
}

fn condition_differs(predicates: &[Predicate], i: usize, j: usize) -> bool {
    predicates[j].condition != predicates[i].condition
}

fn condition_new(predicates: &[Predicate], i: usize) -> bool {
    all(i, |j| condition_differs(predicates, i, j))
}

/// 5.1: the conditions of a parameter are distinct terms.
fn are_conditions_distinct(predicates: &[Predicate]) -> bool {
    all(predicates.len(), |i| condition_new(predicates, i))
}

fn parameter_scoped(program: &Program, scope: usize, d: usize, x: usize) -> bool {
    let parameter = &program.definitions[d].parameters[x];
    is_own(program, parameter.term, scope, x)
        && is_given(program, parameter.given, scope, x)
        && option_scoped(program, parameter.default, scope)
        && is_predicate_scope(program, parameter.scope, d, x)
        && variable_count(program, parameter.scope) == 1
        && predicates_scoped(program, &parameter.predicates, parameter.scope)
        && are_conditions_distinct(&parameter.predicates)
}

fn parameters_scoped(program: &Program, scope: usize, d: usize) -> bool {
    all(program.definitions[d].parameters.len(), |x| {
        parameter_scoped(program, scope, d, x)
    })
}

fn outlet_scoped(program: &Program, outlets: &[Outlet], scope: usize, i: usize) -> bool {
    has_scope(program, outlets[i].body, scope)
}

fn outlets_scoped(program: &Program, outlets: &[Outlet], scope: usize) -> bool {
    all(outlets.len(), |i| outlet_scoped(program, outlets, scope, i))
}

fn is_application_named(node: &Node, name: usize) -> bool {
    match &node.term {
        Term::Apply(application) => application.name == name,
        _ => false,
    }
}

/// The application is of the definition, or of the root binding terms.
fn is_owned(program: &Program, node: &Node, d: Option<usize>) -> bool {
    if node.scope < program.scopes.len() {
        same_owner(definition_of(program.scopes[node.scope]), d)
    } else {
        false
    }
}

fn same_owner(a: Option<usize>, b: Option<usize>) -> bool {
    match a {
        None => b.is_none(),
        Some(a) => match b {
            None => false,
            Some(b) => a == b,
        },
    }
}

fn application_listed(
    program: &Program,
    applications: &[usize],
    d: Option<usize>,
    i: usize,
) -> bool {
    applications[i] < program.terms.len()
        && is_application_named(&program.terms[applications[i]], i)
        && is_owned(program, &program.terms[applications[i]], d)
}

fn applications_listed(program: &Program, applications: &[usize], d: Option<usize>) -> bool {
    all(applications.len(), |i| {
        application_listed(program, applications, d, i)
    })
}

fn definition_scoped(program: &Program, d: usize) -> bool {
    let definition = &program.definitions[d];
    is_definition_scope(program, definition.scope, d)
        && is_provider_scope(program, definition.provider_scope, d)
        && variable_count(program, definition.scope) == 0
        && variable_count(program, definition.provider_scope) == 0
        && are_labels_distinct(definition)
        && parameters_scoped(program, definition.scope, d)
        && outlets_scoped(program, &definition.outlets, definition.scope)
        && providers_scoped(program, &definition.providers, definition.provider_scope)
        && applications_listed(program, &definition.applications, Some(d))
}

fn default_typed(program: &Program, default: Option<usize>, ty: &Ty) -> bool {
    match default {
        None => true,
        Some(e) => has_type(program, e, ty),
    }
}

fn predicate_typed(program: &Program, predicates: &[Predicate], i: usize) -> bool {
    has_kind(program, predicates[i].condition, Kind::Boolean)
}

fn predicates_typed(program: &Program, predicates: &[Predicate]) -> bool {
    all(predicates.len(), |i| {
        predicate_typed(program, predicates, i)
    })
}

/// 4.3: the type of a row parameter is of lists, and it has no default term.
fn row_typed(parameter: &Parameter) -> bool {
    is_rowless(&parameter.declared)
        || (parameter.declared.list.is_some() && parameter.default.is_none())
}

/// 6.4, rule 6: the definition of the rows of a list parameter needs no argument.
fn rows_provided(program: &Program, declared: &Ty) -> bool {
    match row_definition(declared) {
        None => true,
        Some(d) => {
            d < program.definitions.len() && all_provided(&program.definitions[d], &no_arguments())
        }
    }
}

fn variable_typed(program: &Program, parameter: &Parameter) -> bool {
    variable_count(program, parameter.scope) == 1
        && fits(
            &parameter.declared,
            &program.variables[parameter.scope][0].declared,
        )
}

/// The path of the origin of the type of a parameter is a term of the definition.
fn owner_typed(program: &Program, parameter: &Parameter, scope: usize) -> bool {
    match base_measure(&parameter.declared.base) {
        None => true,
        Some(m) => owner_spelled(program, &m.owned, parameter.owner, scope),
    }
}

fn owner_spelled(program: &Program, owned: &Owned, owner: Option<usize>, scope: usize) -> bool {
    match owned {
        Owned::By(path) => path_spelled(program, path, owner, scope),
        _ => owner.is_none(),
    }
}

fn path_spelled(program: &Program, path: &Path, owner: Option<usize>, scope: usize) -> bool {
    match owner {
        None => false,
        Some(e) => has_scope(program, e, scope) && owner_spells(program, e, path),
    }
}

fn parameter_typed(program: &Program, scope: usize, parameters: &[Parameter], x: usize) -> bool {
    let parameter = &parameters[x];
    is_well_formed(&parameter.declared, within(program, scope))
        && !has_index(&parameter.declared)
        && row_typed(parameter)
        && owner_typed(program, parameter, scope)
        && rows_provided(program, &parameter.declared)
        && variable_typed(program, parameter)
        && has_type(program, parameter.term, &parameter.declared)
        && has_type(program, parameter.given, &parameter.declared)
        && default_typed(program, parameter.default, &parameter.declared)
        && predicates_typed(program, &parameter.predicates)
}

fn parameters_typed(program: &Program, scope: usize, parameters: &[Parameter]) -> bool {
    all(parameters.len(), |x| {
        parameter_typed(program, scope, parameters, x)
    })
}

fn outlet_typed(program: &Program, scope: usize, outlets: &[Outlet], i: usize) -> bool {
    is_well_formed(&outlets[i].declared, within(program, scope))
        && has_type(program, outlets[i].body, &outlets[i].declared)
}

fn outlets_typed(program: &Program, scope: usize, outlets: &[Outlet]) -> bool {
    all(outlets.len(), |i| outlet_typed(program, scope, outlets, i))
}

fn definition_typed(program: &Program, d: usize) -> bool {
    let definition = &program.definitions[d];
    parameters_typed(program, definition.scope, &definition.parameters)
        && outlets_typed(program, definition.scope, &definition.outlets)
        && providers_typed(program, &definition.providers)
}

fn rank_at_most(ranking: &Ranking, e: usize, levels: &[Level]) -> bool {
    levels.len() == 1 && e < ranking.terms.len() && ranking.terms[e].rank <= levels[0].rank
}

/// What the predicates of a parameter bind has at least the rank of the parameter.
fn parameter_ranked(ranking: &Ranking, parameters: &[Parameter], x: usize) -> bool {
    let parameter = &parameters[x];
    parameter.scope < ranking.variables.len()
        && rank_at_most(ranking, parameter.term, &ranking.variables[parameter.scope])
}

fn parameters_ranked(ranking: &Ranking, parameters: &[Parameter]) -> bool {
    all(parameters.len(), |x| {
        parameter_ranked(ranking, parameters, x)
    })
}

fn definition_ranked(program: &Program, ranking: &Ranking, definition: &Definition) -> bool {
    parameters_ranked(ranking, &definition.parameters)
        && providers_ranked(program, ranking, &definition.providers)
}

pub fn check_definition(program: &Program, ranking: &Ranking, d: usize) -> Option<Premise> {
    first(
        definition_scoped(program, d),
        definition_ranked(program, ranking, &program.definitions[d]),
        definition_typed(program, d),
    )
}

fn implicit_typed(program: &Program, implicit: &Implicit) -> bool {
    is_free(&implicit.declared)
        && is_well_formed(&implicit.declared, within(program, 0))
        && has_type(program, implicit.root, &implicit.declared)
}

pub fn check_implicit(program: &Program, ranking: &Ranking, g: usize) -> Option<Premise> {
    first(
        has_scope(program, program.implicits[g].root, 0),
        is_bound_below(program, ranking, program.implicits[g].root, g),
        implicit_typed(program, &program.implicits[g]),
    )
}

fn is_root_scope(scope: Scope) -> bool {
    matches!(scope, Scope::Root)
}

fn no_arguments() -> Vec<crate::ir::program::Argument> {
    Vec::new()
}

fn is_body_of(node: &Node, scope: usize) -> bool {
    match &node.term {
        Term::Each(each) => each.scope == scope,
        _ => false,
    }
}

/// 6.1: a scope of a body is that of its list operator.
fn scope_owned(program: &Program, s: usize) -> bool {
    match program.scopes[s] {
        Scope::Body(e, _) => e < program.terms.len() && is_body_of(&program.terms[e], s),
        _ => true,
    }
}

fn scopes_owned(program: &Program) -> bool {
    all(program.scopes.len(), |s| scope_owned(program, s))
}

fn root_scoped(program: &Program) -> bool {
    !program.scopes.is_empty()
        && is_root_scope(program.scopes[0])
        && program.variables.len() == program.scopes.len()
        && program.variables[0].is_empty()
        && program.root < program.definitions.len()
        && applications_listed(program, &program.applications, None)
        && scopes_owned(program)
}

fn root_typed(program: &Program) -> bool {
    program.root < program.definitions.len()
        && all_provided(&program.definitions[program.root], &no_arguments())
}

pub fn check_root(program: &Program) -> Option<Premise> {
    first(root_scoped(program), true, root_typed(program))
}
