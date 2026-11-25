//! The premises of ranking of terms (`CORE.md` 6.2).

use crate::ir::program::{
    Application, Argument, Branch, Definition, Each, ListOperator, MeasureType, Node, Parameter,
    Predicate, Program, Provider, Scope, Sizing, Term, Total, Ty,
};
use crate::ir::queries::{
    field_count, field_term, find_field, scope_at, valid_definition, variable_count,
};
use crate::ir::types::{base_measure, is_by, is_dynamic, is_row};
use crate::math::loops::all;
use crate::planning::ranking::{ImplicitRank, Level, Ranking};
use crate::planning::scopes::{is_unit, parameter_at};

/// The term has a lower rank.
pub fn has_rank_below(ranking: &Ranking, e: usize, rank: usize) -> bool {
    e < ranking.terms.len() && ranking.terms[e].rank < rank
}

/// The term has a lower rank than another.
fn has_rank_below_term(ranking: &Ranking, e: usize, other: usize) -> bool {
    other < ranking.terms.len() && has_rank_below(ranking, e, ranking.terms[other].rank)
}

fn level_below(a: Level, b: Level) -> bool {
    a.rank < b.rank || (a.rank == b.rank && a.layer < b.layer)
}

fn level_at_most(a: Level, b: Level) -> bool {
    a.rank < b.rank || (a.rank == b.rank && a.layer <= b.layer)
}

/// The term is below the level.
pub fn is_below(ranking: &Ranking, e: usize, level: Level) -> bool {
    e < ranking.terms.len() && level_below(ranking.terms[e], level)
}

/// The term is at most at the level.
fn is_at_most(ranking: &Ranking, e: usize, level: Level) -> bool {
    e < ranking.terms.len() && level_at_most(ranking.terms[e], level)
}

fn operand_ranked(ranking: &Ranking, operands: &[usize], level: Level, i: usize) -> bool {
    is_below(ranking, operands[i], level)
}

fn operands_ranked(ranking: &Ranking, operands: &[usize], level: Level) -> bool {
    all(operands.len(), |i| {
        operand_ranked(ranking, operands, level, i)
    })
}

fn branch_ranked(ranking: &Ranking, branches: &[Branch], level: Level, i: usize) -> bool {
    is_below(ranking, branches[i].condition, level) && is_below(ranking, branches[i].body, level)
}

fn branches_ranked(ranking: &Ranking, branches: &[Branch], level: Level) -> bool {
    all(branches.len(), |i| {
        branch_ranked(ranking, branches, level, i)
    })
}

fn predicate_ranked(ranking: &Ranking, predicates: &[Predicate], level: Level, i: usize) -> bool {
    is_below(ranking, predicates[i].condition, level)
}

fn predicates_ranked(ranking: &Ranking, predicates: &[Predicate], level: Level) -> bool {
    all(predicates.len(), |i| {
        predicate_ranked(ranking, predicates, level, i)
    })
}

fn default_ranked(ranking: &Ranking, default: Option<usize>, rank: usize) -> bool {
    match default {
        None => true,
        Some(e) => has_rank_below(ranking, e, rank),
    }
}

fn parameter_ranked(ranking: &Ranking, parameter: &Parameter, level: Level) -> bool {
    has_rank_below(ranking, parameter.given, level.rank)
        && default_ranked(ranking, parameter.default, level.rank)
        && predicates_ranked(ranking, &parameter.predicates, level)
}

fn own_ranked(program: &Program, ranking: &Ranking, scope: Scope, x: usize, level: Level) -> bool {
    match scope {
        Scope::Definition(d) => {
            parameter_at(program, scope, x)
                && parameter_ranked(ranking, &program.definitions[d].parameters[x], level)
        }
        _ => false,
    }
}

fn read_ranked(program: &Program, ranking: &Ranking, scope: usize, l: usize, level: Level) -> bool {
    match valid_definition(program, scope) {
        None => false,
        Some(d) => {
            l < field_count(&program.definitions[d])
                && is_below(ranking, field_term(&program.definitions[d], l), level)
        }
    }
}

/// The levels of the variables of a scope.
fn scope_levels(ranking: &Ranking, scope: usize) -> &[Level] {
    &ranking.variables[scope]
}

fn level_ranked(levels: &[Level], k: usize, level: Level) -> bool {
    k < levels.len() && level_at_most(levels[k], level)
}

/// What the variable is bound to is below the level.
fn binder_ranked(ranking: &Ranking, scope: usize, k: usize, level: Level) -> bool {
    scope < ranking.variables.len() && level_ranked(scope_levels(ranking, scope), k, level)
}

/// The term has a rank below, or not above when it is read in a row.
fn field_term_ranked(ranking: &Ranking, e: usize, rank: usize, row: bool) -> bool {
    has_rank_below(ranking, e, rank) || (row && has_rank(ranking, e, rank))
}

fn has_rank(ranking: &Ranking, e: usize, rank: usize) -> bool {
    e < ranking.terms.len() && ranking.terms[e].rank == rank
}

fn label_ranked(
    ranking: &Ranking,
    definition: &Definition,
    label: usize,
    rank: usize,
    row: bool,
) -> bool {
    match find_field(definition, label) {
        None => false,
        Some(l) => field_term_ranked(ranking, field_term(definition, l), rank, row),
    }
}

fn field_ranked(
    program: &Program,
    ranking: &Ranking,
    definitions: &[usize],
    label: usize,
    rank: usize,
    row: bool,
    i: usize,
) -> bool {
    definitions[i] < program.definitions.len()
        && label_ranked(
            ranking,
            &program.definitions[definitions[i]],
            label,
            rank,
            row,
        )
}

fn fields_ranked(
    program: &Program,
    ranking: &Ranking,
    definitions: &[usize],
    label: usize,
    rank: usize,
    row: bool,
) -> bool {
    all(definitions.len(), |i| {
        field_ranked(program, ranking, definitions, label, rank, row, i)
    })
}

fn is_row_term(program: &Program, e: usize) -> bool {
    e < program.terms.len() && is_row(&program.terms[e].ty)
}

fn is_provider(scope: Scope) -> bool {
    matches!(scope, Scope::Provider(_))
}

fn reads_applied(ranking: &Ranking, node: &Node) -> bool {
    match &node.term {
        Term::Implicit(g) => *g < ranking.implicits.len() && ranking.implicits[*g].applied,
        _ => false,
    }
}

/// 6.2, pass-through: the term reads an implicit that is always an application, in the provider
/// terms of a definition.
fn is_passed(program: &Program, ranking: &Ranking, e: usize, scope: Scope) -> bool {
    is_provider(scope) && e < program.terms.len() && reads_applied(ranking, &program.terms[e])
}

fn project_ranked(
    program: &Program,
    ranking: &Ranking,
    a: usize,
    definitions: &[usize],
    label: usize,
    node: &Node,
    level: Level,
) -> bool {
    let recursive =
        is_row_term(program, a) || is_passed(program, ranking, a, scope_at(program, node.scope));
    is_below(ranking, a, level)
        && fields_ranked(program, ranking, definitions, label, level.rank, recursive)
}

fn has_rank_at_most(ranking: &Ranking, e: usize, rank: usize) -> bool {
    e < ranking.terms.len() && ranking.terms[e].rank <= rank
}

fn has_rank_at_most_term(ranking: &Ranking, e: usize, other: usize) -> bool {
    other < ranking.terms.len() && has_rank_at_most(ranking, e, ranking.terms[other].rank)
}

/// 6.2, pass-through: an argument of an application in the provider terms of a definition.
fn argument_passed(
    ranking: &Ranking,
    parameter: &Parameter,
    argument: Argument,
    scope: Scope,
) -> bool {
    is_provider(scope)
        && !argument.literal
        && has_rank_at_most_term(ranking, argument.term, parameter.term)
}

fn argument_below(
    ranking: &Ranking,
    parameter: &Parameter,
    argument: Argument,
    scope: Scope,
) -> bool {
    has_rank_below_term(ranking, argument.term, parameter.term)
        || argument_passed(ranking, parameter, argument, scope)
}

fn argument_ranked(
    ranking: &Ranking,
    callee: &Definition,
    arguments: &[Argument],
    scope: Scope,
    i: usize,
) -> bool {
    arguments[i].parameter < callee.parameters.len()
        && argument_below(
            ranking,
            &callee.parameters[arguments[i].parameter],
            arguments[i],
            scope,
        )
}

fn arguments_ranked(
    ranking: &Ranking,
    callee: &Definition,
    arguments: &[Argument],
    scope: Scope,
) -> bool {
    all(arguments.len(), |i| {
        argument_ranked(ranking, callee, arguments, scope, i)
    })
}

fn is_apply(node: &Node) -> bool {
    matches!(&node.term, Term::Apply(_))
}

/// What binds an implicit parameter has a lower rank, and is an application where all that binds it
/// is.
fn binding_ranked(program: &Program, ranking: &Ranking, e: usize, implicit: ImplicitRank) -> bool {
    has_rank_below(ranking, e, implicit.rank)
        && (!implicit.applied || (e < program.terms.len() && is_apply(&program.terms[e])))
}

/// What binds an implicit parameter is below it.
pub fn is_bound_below(program: &Program, ranking: &Ranking, e: usize, g: usize) -> bool {
    g < ranking.implicits.len() && binding_ranked(program, ranking, e, ranking.implicits[g])
}

fn provider_ranked(program: &Program, ranking: &Ranking, providers: &[Provider], i: usize) -> bool {
    is_bound_below(program, ranking, providers[i].term, providers[i].implicit)
}

pub fn providers_ranked(program: &Program, ranking: &Ranking, providers: &[Provider]) -> bool {
    all(providers.len(), |i| {
        provider_ranked(program, ranking, providers, i)
    })
}

fn apply_ranked(
    program: &Program,
    ranking: &Ranking,
    application: &Application,
    scope: Scope,
) -> bool {
    application.definition < program.definitions.len()
        && arguments_ranked(
            ranking,
            &program.definitions[application.definition],
            &application.arguments,
            scope,
        )
        && providers_ranked(program, ranking, &application.providers)
}

fn implicit_ranked(ranking: &Ranking, g: usize, rank: usize) -> bool {
    g < ranking.implicits.len() && ranking.implicits[g].rank < rank
}

fn variable_ranked(outer: &[Level], inner: &[Level], k: usize) -> bool {
    k < inner.len() && level_at_most(outer[k], inner[k])
}

/// The variables of a scope are bound to no less below the levels of the variables of another.
fn variables_ranked(outer: &[Level], inner: &[Level]) -> bool {
    all(outer.len(), |k| variable_ranked(outer, inner, k))
}

/// The variable at the place of the element is bound to what is below no less than the list.
fn element_ranked(ranking: &Ranking, list: usize, inner: &[Level], k: usize) -> bool {
    k < inner.len() && is_at_most(ranking, list, inner[k])
}

fn body_ranked(
    program: &Program,
    ranking: &Ranking,
    list: usize,
    outer: usize,
    scope: usize,
) -> bool {
    outer < ranking.variables.len()
        && scope < ranking.variables.len()
        && variables_ranked(scope_levels(ranking, outer), scope_levels(ranking, scope))
        && element_ranked(
            ranking,
            list,
            scope_levels(ranking, scope),
            variable_count(program, outer),
        )
}

fn operator_ranked(ranking: &Ranking, operator: ListOperator, level: Level) -> bool {
    match operator {
        ListOperator::Find(y) => is_below(ranking, y, level),
        ListOperator::Sum(total) => total_ranked(ranking, total, level),
        _ => true,
    }
}

fn total_ranked(ranking: &Ranking, total: Total, level: Level) -> bool {
    match total {
        Total::Owned(_, e) => is_below(ranking, e, level),
        _ => true,
    }
}

fn owner_ranked(ranking: &Ranking, owner: Option<usize>, level: Level) -> bool {
    match owner {
        None => true,
        Some(e) => is_below(ranking, e, level),
    }
}

fn rank_before(ranks: &[usize], unit: usize, rank: usize) -> bool {
    unit < ranks.len() && ranks[unit] < rank
}

/// The unit has a rank below.
fn has_unit_below(ranking: &Ranking, family: usize, unit: usize, rank: usize) -> bool {
    family < ranking.units.len() && rank_before(&ranking.units[family], unit, rank)
}

/// The unit has a literal scale, or a rank below.
fn unit_ranked(
    program: &Program,
    ranking: &Ranking,
    family: usize,
    unit: usize,
    rank: usize,
) -> bool {
    is_unit(program, family, unit)
        && (!is_dynamic(&program.families[family].units[unit])
            || has_unit_below(ranking, family, unit, rank))
}

fn type_unit_ranked(
    program: &Program,
    ranking: &Ranking,
    m: &MeasureType,
    rank: usize,
    i: usize,
) -> bool {
    unit_ranked(program, ranking, m.family, m.units[i], rank)
}

/// 6.2: the units a request value of the type may be in.
fn type_units_ranked(program: &Program, ranking: &Ranking, m: &MeasureType, rank: usize) -> bool {
    all(m.units.len(), |i| {
        type_unit_ranked(program, ranking, m, rank, i)
    })
}

fn base_ranked(program: &Program, ranking: &Ranking, ty: &Ty, rank: usize) -> bool {
    match base_measure(&ty.base) {
        None => true,
        Some(m) => !is_by(&m.owned) || type_units_ranked(program, ranking, m, rank),
    }
}

fn given_parameter_ranked(
    program: &Program,
    ranking: &Ranking,
    parameter: &Parameter,
    level: Level,
) -> bool {
    owner_ranked(ranking, parameter.owner, level)
        && base_ranked(program, ranking, &parameter.declared, level.rank)
}

fn given_ranked(
    program: &Program,
    ranking: &Ranking,
    scope: Scope,
    x: usize,
    level: Level,
) -> bool {
    match scope {
        Scope::Definition(d) => {
            parameter_at(program, scope, x)
                && given_parameter_ranked(
                    program,
                    ranking,
                    &program.definitions[d].parameters[x],
                    level,
                )
        }
        _ => false,
    }
}

fn sizing_ranked(ranking: &Ranking, sizing: Sizing, level: Level) -> bool {
    match sizing {
        Sizing::Keep(_) => true,
        Sizing::Fresh(_, owner) => owner_ranked(ranking, owner, level),
    }
}

fn each_ranked(
    program: &Program,
    ranking: &Ranking,
    node: &Node,
    each: Each,
    level: Level,
) -> bool {
    is_below(ranking, each.list, level)
        && is_below(ranking, each.body, level)
        && operator_ranked(ranking, each.operator, level)
        && body_ranked(program, ranking, each.list, node.scope, each.scope)
}

fn term_ranked(program: &Program, ranking: &Ranking, node: &Node, level: Level) -> bool {
    match &node.term {
        Term::Boolean(_) => true,
        Term::Number(_) => true,
        Term::Ratio(_) => true,
        Term::Parameter(x) => {
            own_ranked(program, ranking, scope_at(program, node.scope), *x, level)
        }
        Term::Read(l) => read_ranked(program, ranking, node.scope, *l, level),
        Term::Given(x) => given_ranked(program, ranking, scope_at(program, node.scope), *x, level),
        Term::Binder(k) => binder_ranked(ranking, node.scope, *k, level),
        Term::Implicit(g) => implicit_ranked(ranking, *g, level.rank),
        Term::Project(a, label, definitions) => {
            project_ranked(program, ranking, *a, definitions, *label, node, level)
        }
        Term::Apply(application) => {
            apply_ranked(program, ranking, application, scope_at(program, node.scope))
        }
        Term::Primitive(_, operands) => operands_ranked(ranking, operands, level),
        Term::Junction(_, operands) => operands_ranked(ranking, operands, level),
        Term::Choose(default, branches) => {
            is_below(ranking, *default, level) && branches_ranked(ranking, branches, level)
        }
        Term::Veto(_) => true,
        Term::Probe(a) => is_below(ranking, *a, level),
        Term::List(elements) => operands_ranked(ranking, elements, level),
        Term::Each(each) => each_ranked(program, ranking, node, *each, level),
        Term::End(_, list) => is_below(ranking, *list, level),
        Term::Own => true,
        Term::Quantity(q) => {
            owner_ranked(ranking, q.owner, level)
                && unit_ranked(program, ranking, q.family, q.unit, level.rank)
        }
        Term::Magnitude(m) => {
            is_below(ranking, m.measure, level)
                && unit_ranked(program, ranking, m.family, m.unit, level.rank)
        }
        Term::Sized(_, operands, sizing) => {
            operands_ranked(ranking, operands, level) && sizing_ranked(ranking, *sizing, level)
        }
        Term::Text(_) => true,
        Term::Date(_) => true,
        Term::Time(_) => true,
        Term::Instant => true,
    }
}

/// 6.2, for one term: what it reads is below it.
pub fn is_ranked(program: &Program, ranking: &Ranking, e: usize) -> bool {
    e < ranking.terms.len() && term_ranked(program, ranking, &program.terms[e], ranking.terms[e])
}
