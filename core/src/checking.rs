//! The premises of terms (`CORE.md` 6.1 to 6.3), for one term.

use crate::calendar::{is_valid_date, is_valid_time};
use crate::dates::is_text;
use crate::operators::{is_ordered, row, Kind};
use crate::programs::{
    Amount, Application, Argument, Branch, Definition, Each, Family, FamilyKind, Implicit,
    IndexType, KeyPart, ListOperator, Magnitude, MeasureType, Node, Operator, Owned, Parameter,
    Path, Predicate, Program, Provider, Quantity, Root, Scale, Scope, Sizing, Term, Total, Ty,
    Unit, Variable,
};
use crate::rationals::is_exact;
use crate::types::{
    base_measure, element_fits, elements_fit, end_measure_of, ends_fit, fits, has_ends,
    has_instance, index_of, is, is_among, is_by, is_end_of, is_entry, is_family_kind, is_free,
    is_instance, is_instance_of, is_instances, is_item_of, is_key_part, is_key_value,
    is_literal_unit, is_owned_as, is_range, is_row, is_subset, is_unowned, is_well_formed,
    key_fits, kind_of, length, list_fits, listed_fits, measure_fits, measure_of, owned_fits,
    units_fit, Within,
};

fn is_given_term(node: &Node) -> bool {
    matches!(&node.term, Term::Given(_))
}

/// The term has the scope, and is no request value: only its parameter reads that (7.8).
pub fn has_scope(program: &Program, e: usize, scope: usize) -> bool {
    e < program.terms.len() && program.terms[e].scope == scope && !is_given_term(&program.terms[e])
}

/// The term has a lower rank.
pub fn has_rank_below(program: &Program, e: usize, rank: usize) -> bool {
    e < program.terms.len() && program.terms[e].rank < rank
}

/// A rank and a layer (6.2).
#[derive(Clone, Copy)]
pub struct Level {
    pub rank: usize,
    pub layer: usize,
}

fn level_of(node: &Node) -> Level {
    Level {
        rank: node.rank,
        layer: node.layer,
    }
}

fn level_below(a: Level, b: Level) -> bool {
    a.rank < b.rank || (a.rank == b.rank && a.layer < b.layer)
}

fn level_at_most(a: Level, b: Level) -> bool {
    a.rank < b.rank || (a.rank == b.rank && a.layer <= b.layer)
}

/// The term is below the level.
pub fn is_below(program: &Program, e: usize, level: Level) -> bool {
    e < program.terms.len() && level_below(level_of(&program.terms[e]), level)
}

/// The term is at most at the level.
fn is_at_most(program: &Program, e: usize, level: Level) -> bool {
    e < program.terms.len() && level_at_most(level_of(&program.terms[e]), level)
}

/// The type of the term fits.
pub fn has_type(program: &Program, e: usize, ty: &Ty) -> bool {
    e < program.terms.len() && fits(&program.terms[e].ty, ty)
}

/// The term has the kind.
pub fn has_kind(program: &Program, e: usize, kind: Kind) -> bool {
    e < program.terms.len() && is(&program.terms[e].ty, kind)
}

/// The definition whose instance the frames of a scope have.
pub fn definition_of(scope: Scope) -> Option<usize> {
    match scope {
        Scope::Root => None,
        Scope::Definition(d) => Some(d),
        Scope::Provider(d) => Some(d),
        Scope::Predicate(d, _) => Some(d),
        Scope::Body(_, d) => Some(d),
    }
}

/// The definition of a scope, when it is one of the program.
fn valid_definition(program: &Program, scope: usize) -> Option<usize> {
    if scope < program.scopes.len() {
        below(
            definition_of(program.scopes[scope]),
            program.definitions.len(),
        )
    } else {
        None
    }
}

fn below(d: Option<usize>, count: usize) -> Option<usize> {
    if let Some(d) = d {
        if d < count {
            return Some(d);
        }
    }
    None
}

/// The number of fields of a definition.
pub fn field_count(definition: &Definition) -> usize {
    definition.parameters.len() + definition.outlets.len()
}

/// The term of a field.
pub fn field_term(definition: &Definition, l: usize) -> usize {
    if l < definition.parameters.len() {
        definition.parameters[l].term
    } else {
        definition.outlets[l - definition.parameters.len()].body
    }
}

/// The label of a field.
fn field_label(definition: &Definition, l: usize) -> usize {
    if l < definition.parameters.len() {
        definition.parameters[l].label
    } else {
        definition.outlets[l - definition.parameters.len()].label
    }
}

/// The type of a field.
fn field_type(definition: &Definition, l: usize) -> &Ty {
    if l < definition.parameters.len() {
        &definition.parameters[l].declared
    } else {
        &definition.outlets[l - definition.parameters.len()].declared
    }
}

/// The field of a definition with a label.
pub fn find_field(definition: &Definition, label: usize) -> Option<usize> {
    let mut found = None;
    let mut l = 0;
    while l < field_count(definition) && found.is_none() {
        found = field_at(definition, label, l);
        l += 1;
    }
    found
}

fn field_at(definition: &Definition, label: usize, l: usize) -> Option<usize> {
    if field_label(definition, l) == label {
        Some(l)
    } else {
        None
    }
}

fn label_first(definition: &Definition, l: usize) -> bool {
    is_position(find_field(definition, field_label(definition, l)), l)
}

fn is_position(found: Option<usize>, l: usize) -> bool {
    match found {
        None => false,
        Some(k) => k == l,
    }
}

/// 5.1: the labels of a definition are distinct.
pub fn are_labels_distinct(definition: &Definition) -> bool {
    let mut all = true;
    let mut l = 0;
    while l < field_count(definition) && all {
        all = label_first(definition, l);
        l += 1;
    }
    all
}

// Scopes (6.1)

fn operand_scoped(program: &Program, operands: &[usize], scope: usize, i: usize) -> bool {
    has_scope(program, operands[i], scope)
}

fn operands_scoped(program: &Program, operands: &[usize], scope: usize) -> bool {
    let mut all = true;
    let mut i = 0;
    while i < operands.len() && all {
        all = operand_scoped(program, operands, scope, i);
        i += 1;
    }
    all
}

fn branch_scoped(program: &Program, branches: &[Branch], scope: usize, i: usize) -> bool {
    has_scope(program, branches[i].condition, scope) && has_scope(program, branches[i].body, scope)
}

fn branches_scoped(program: &Program, branches: &[Branch], scope: usize) -> bool {
    let mut all = true;
    let mut i = 0;
    while i < branches.len() && all {
        all = branch_scoped(program, branches, scope, i);
        i += 1;
    }
    all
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

/// The number of the variables of a scope.
pub fn variable_count(program: &Program, scope: usize) -> usize {
    if scope < program.variables.len() {
        program.variables[scope].len()
    } else {
        0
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
    let mut all = true;
    let mut i = 0;
    while i < definitions.len() && all {
        all = has_field(program, definitions, label, i);
        i += 1;
    }
    all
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
    let mut all = true;
    let mut i = 0;
    while i < arguments.len() && all {
        all = argument_scoped(program, arguments, scope, inner, i);
        i += 1;
    }
    all
}

fn parameters_exist(callee: &Definition, arguments: &[Argument], i: usize) -> bool {
    arguments[i].parameter < callee.parameters.len()
}

fn arguments_exist(callee: &Definition, arguments: &[Argument]) -> bool {
    let mut all = true;
    let mut i = 0;
    while i < arguments.len() && all {
        all = parameters_exist(callee, arguments, i);
        i += 1;
    }
    all
}

fn is_apply(node: &Node) -> bool {
    matches!(&node.term, Term::Apply(_))
}

/// 6.2: a binding of an implicit that is always an application is one.
pub fn is_applied(program: &Program, e: usize, applied: bool) -> bool {
    !applied || (e < program.terms.len() && is_apply(&program.terms[e]))
}

/// 6.1: a provider may bind an implicit to a term.
fn may_bind(program: &Program, implicit: &Implicit, e: usize) -> bool {
    !implicit.fixed && is_applied(program, e, implicit.applied)
}

/// Every implicit before this one is lower.
fn provider_scoped(program: &Program, providers: &[Provider], scope: usize, i: usize) -> bool {
    has_scope(program, providers[i].term, scope)
        && providers[i].implicit < program.implicits.len()
        && may_bind(
            program,
            &program.implicits[providers[i].implicit],
            providers[i].term,
        )
        && (i == 0 || providers[i - 1].implicit < providers[i].implicit)
}

pub fn providers_scoped(program: &Program, providers: &[Provider], scope: usize) -> bool {
    let mut all = true;
    let mut i = 0;
    while i < providers.len() && all {
        all = provider_scoped(program, providers, scope, i);
        i += 1;
    }
    all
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

fn owner_scoped(program: &Program, owner: Option<usize>, scope: usize) -> bool {
    match owner {
        None => true,
        Some(e) => has_scope(program, e, scope),
    }
}

/// The unit is one of a family of the program.
fn is_unit(program: &Program, family: usize, unit: usize) -> bool {
    family < program.families.len() && unit < program.families[family].units.len()
}

fn sizing_scoped(program: &Program, sizing: Sizing, count: usize, scope: usize) -> bool {
    match sizing {
        Sizing::Keep(j) => j < count,
        Sizing::Fresh(family, owner) => {
            family < program.families.len() && owner_scoped(program, owner, scope)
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
        Term::Veto(_, m) => *m < program.messages,
        Term::Probe(a) => has_scope(program, *a, node.scope),
        Term::List(elements) => operands_scoped(program, elements, node.scope),
        Term::Each(each) => each_scoped(program, e, node.scope, *each),
        Term::End(_, list) => has_scope(program, *list, node.scope),
        Term::Own => definition_of(program.scopes[node.scope]).is_some(),
        Term::Quantity(q) => {
            is_unit(program, q.family, q.unit) && owner_scoped(program, q.owner, node.scope)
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

// Ranks (6.2)

fn operand_ranked(program: &Program, operands: &[usize], level: Level, i: usize) -> bool {
    is_below(program, operands[i], level)
}

fn operands_ranked(program: &Program, operands: &[usize], level: Level) -> bool {
    let mut all = true;
    let mut i = 0;
    while i < operands.len() && all {
        all = operand_ranked(program, operands, level, i);
        i += 1;
    }
    all
}

fn branch_ranked(program: &Program, branches: &[Branch], level: Level, i: usize) -> bool {
    is_below(program, branches[i].condition, level) && is_below(program, branches[i].body, level)
}

fn branches_ranked(program: &Program, branches: &[Branch], level: Level) -> bool {
    let mut all = true;
    let mut i = 0;
    while i < branches.len() && all {
        all = branch_ranked(program, branches, level, i);
        i += 1;
    }
    all
}

fn predicate_ranked(program: &Program, predicates: &[Predicate], level: Level, i: usize) -> bool {
    is_below(program, predicates[i].condition, level)
}

fn predicates_ranked(program: &Program, predicates: &[Predicate], level: Level) -> bool {
    let mut all = true;
    let mut i = 0;
    while i < predicates.len() && all {
        all = predicate_ranked(program, predicates, level, i);
        i += 1;
    }
    all
}

fn default_ranked(program: &Program, default: Option<usize>, rank: usize) -> bool {
    match default {
        None => true,
        Some(e) => has_rank_below(program, e, rank),
    }
}

fn parameter_ranked(program: &Program, parameter: &Parameter, level: Level) -> bool {
    parameter.rank <= level.rank
        && has_rank_below(program, parameter.given, parameter.rank)
        && default_ranked(program, parameter.default, parameter.rank)
        && predicates_ranked(program, &parameter.predicates, level)
}

fn own_ranked(program: &Program, scope: Scope, x: usize, level: Level) -> bool {
    match scope {
        Scope::Definition(d) => {
            parameter_at(program, scope, x)
                && parameter_ranked(program, &program.definitions[d].parameters[x], level)
        }
        _ => false,
    }
}

fn read_ranked(program: &Program, scope: usize, l: usize, level: Level) -> bool {
    match valid_definition(program, scope) {
        None => false,
        Some(d) => {
            l < field_count(&program.definitions[d])
                && is_below(program, field_term(&program.definitions[d], l), level)
        }
    }
}

fn variable_level(variable: &Variable) -> Level {
    Level {
        rank: variable.rank,
        layer: variable.layer,
    }
}

/// What the variable is bound to is below the level.
fn binder_ranked(program: &Program, scope: usize, k: usize, level: Level) -> bool {
    k < variable_count(program, scope)
        && level_at_most(variable_level(&program.variables[scope][k]), level)
}

/// The term has a rank below, or not above when it is read in a row.
fn field_term_ranked(program: &Program, e: usize, rank: usize, row: bool) -> bool {
    has_rank_below(program, e, rank) || (row && has_rank(program, e, rank))
}

fn has_rank(program: &Program, e: usize, rank: usize) -> bool {
    e < program.terms.len() && program.terms[e].rank == rank
}

fn label_ranked(
    program: &Program,
    definition: &Definition,
    label: usize,
    rank: usize,
    row: bool,
) -> bool {
    match find_field(definition, label) {
        None => false,
        Some(l) => field_term_ranked(program, field_term(definition, l), rank, row),
    }
}

fn field_ranked(
    program: &Program,
    definitions: &[usize],
    label: usize,
    rank: usize,
    row: bool,
    i: usize,
) -> bool {
    definitions[i] < program.definitions.len()
        && label_ranked(
            program,
            &program.definitions[definitions[i]],
            label,
            rank,
            row,
        )
}

fn fields_ranked(
    program: &Program,
    definitions: &[usize],
    label: usize,
    rank: usize,
    row: bool,
) -> bool {
    let mut all = true;
    let mut i = 0;
    while i < definitions.len() && all {
        all = field_ranked(program, definitions, label, rank, row, i);
        i += 1;
    }
    all
}

fn is_row_term(program: &Program, e: usize) -> bool {
    e < program.terms.len() && is_row(&program.terms[e].ty)
}

fn is_provider(scope: Scope) -> bool {
    matches!(scope, Scope::Provider(_))
}

fn reads_applied(program: &Program, node: &Node) -> bool {
    match &node.term {
        Term::Implicit(g) => *g < program.implicits.len() && program.implicits[*g].applied,
        _ => false,
    }
}

/// 6.2, pass-through: the term reads an implicit that is always an application, in the provider
/// terms of a definition.
fn is_passed(program: &Program, e: usize, scope: Scope) -> bool {
    is_provider(scope) && e < program.terms.len() && reads_applied(program, &program.terms[e])
}

fn project_ranked(
    program: &Program,
    a: usize,
    definitions: &[usize],
    label: usize,
    node: &Node,
) -> bool {
    let recursive = is_row_term(program, a) || is_passed(program, a, scope_at(program, node.scope));
    is_below(program, a, level_of(node))
        && fields_ranked(program, definitions, label, node.rank, recursive)
}

fn has_rank_at_most(program: &Program, e: usize, rank: usize) -> bool {
    e < program.terms.len() && program.terms[e].rank <= rank
}

/// 6.2, pass-through: an argument of an application in the provider terms of a definition.
fn argument_passed(
    program: &Program,
    parameter: &Parameter,
    argument: Argument,
    scope: Scope,
) -> bool {
    is_provider(scope)
        && !argument.literal
        && has_rank_at_most(program, argument.term, parameter.rank)
}

fn argument_below(
    program: &Program,
    parameter: &Parameter,
    argument: Argument,
    scope: Scope,
) -> bool {
    has_rank_below(program, argument.term, parameter.rank)
        || argument_passed(program, parameter, argument, scope)
}

fn argument_ranked(
    program: &Program,
    callee: &Definition,
    arguments: &[Argument],
    scope: Scope,
    i: usize,
) -> bool {
    arguments[i].parameter < callee.parameters.len()
        && argument_below(
            program,
            &callee.parameters[arguments[i].parameter],
            arguments[i],
            scope,
        )
}

fn arguments_ranked(
    program: &Program,
    callee: &Definition,
    arguments: &[Argument],
    scope: Scope,
) -> bool {
    let mut all = true;
    let mut i = 0;
    while i < arguments.len() && all {
        all = argument_ranked(program, callee, arguments, scope, i);
        i += 1;
    }
    all
}

fn provider_ranked(program: &Program, providers: &[Provider], i: usize) -> bool {
    providers[i].implicit < program.implicits.len()
        && has_rank_below(
            program,
            providers[i].term,
            program.implicits[providers[i].implicit].rank,
        )
}

pub fn providers_ranked(program: &Program, providers: &[Provider]) -> bool {
    let mut all = true;
    let mut i = 0;
    while i < providers.len() && all {
        all = provider_ranked(program, providers, i);
        i += 1;
    }
    all
}

fn apply_ranked(program: &Program, application: &Application, scope: Scope) -> bool {
    application.definition < program.definitions.len()
        && arguments_ranked(
            program,
            &program.definitions[application.definition],
            &application.arguments,
            scope,
        )
        && providers_ranked(program, &application.providers)
}

fn implicit_ranked(program: &Program, g: usize, rank: usize) -> bool {
    g < program.implicits.len() && program.implicits[g].rank < rank
}

fn scope_at(program: &Program, scope: usize) -> Scope {
    if scope < program.scopes.len() {
        program.scopes[scope]
    } else {
        Scope::Root
    }
}

fn variable_ranked(outer: &[Variable], inner: &[Variable], k: usize) -> bool {
    k < inner.len() && level_at_most(variable_level(&outer[k]), variable_level(&inner[k]))
}

/// The variables of a scope are bound to no less below the levels of the variables of another.
fn variables_ranked(outer: &[Variable], inner: &[Variable]) -> bool {
    let mut all = true;
    let mut k = 0;
    while k < outer.len() && all {
        all = variable_ranked(outer, inner, k);
        k += 1;
    }
    all
}

fn last_ranked(program: &Program, list: usize, inner: &[Variable]) -> bool {
    !inner.is_empty() && is_at_most(program, list, variable_level(&inner[inner.len() - 1]))
}

fn scope_variables(program: &Program, scope: usize) -> &[Variable] {
    &program.variables[scope]
}

fn body_ranked(program: &Program, list: usize, outer: usize, scope: usize) -> bool {
    outer < program.variables.len()
        && scope < program.variables.len()
        && variables_ranked(
            scope_variables(program, outer),
            scope_variables(program, scope),
        )
        && last_ranked(program, list, scope_variables(program, scope))
}

fn operator_ranked(program: &Program, operator: ListOperator, level: Level) -> bool {
    match operator {
        ListOperator::Find(y) => is_below(program, y, level),
        ListOperator::Sum(total) => total_ranked(program, total, level),
        _ => true,
    }
}

fn total_ranked(program: &Program, total: Total, level: Level) -> bool {
    match total {
        Total::Owned(_, e) => is_below(program, e, level),
        _ => true,
    }
}

fn owner_ranked(program: &Program, owner: Option<usize>, level: Level) -> bool {
    match owner {
        None => true,
        Some(e) => is_below(program, e, level),
    }
}

/// The unit has a rank below.
fn unit_ranked(unit: &Unit, rank: usize) -> bool {
    match &unit.scale {
        Scale::Literal(_) => true,
        Scale::Dynamic(_) => unit.rank < rank,
    }
}

fn unit_ranked_at(program: &Program, family: usize, unit: usize, rank: usize) -> bool {
    is_unit(program, family, unit) && unit_ranked(&program.families[family].units[unit], rank)
}

fn type_unit_ranked(program: &Program, m: &MeasureType, rank: usize, i: usize) -> bool {
    unit_ranked_at(program, m.family, m.units[i], rank)
}

/// 6.2: the units a request value of the type may be in.
fn type_units_ranked(program: &Program, m: &MeasureType, rank: usize) -> bool {
    let mut all = true;
    let mut i = 0;
    while i < m.units.len() && all {
        all = type_unit_ranked(program, m, rank, i);
        i += 1;
    }
    all
}

fn base_ranked(program: &Program, ty: &Ty, rank: usize) -> bool {
    match base_measure(&ty.base) {
        None => true,
        Some(m) => !is_by(&m.owned) || type_units_ranked(program, m, rank),
    }
}

fn given_parameter_ranked(program: &Program, parameter: &Parameter, level: Level) -> bool {
    owner_ranked(program, parameter.owner, level)
        && base_ranked(program, &parameter.declared, level.rank)
}

fn given_ranked(program: &Program, scope: Scope, x: usize, level: Level) -> bool {
    match scope {
        Scope::Definition(d) => {
            parameter_at(program, scope, x)
                && given_parameter_ranked(program, &program.definitions[d].parameters[x], level)
        }
        _ => false,
    }
}

fn sizing_ranked(program: &Program, sizing: Sizing, level: Level) -> bool {
    match sizing {
        Sizing::Keep(_) => true,
        Sizing::Fresh(_, owner) => owner_ranked(program, owner, level),
    }
}

fn each_ranked(program: &Program, node: &Node, each: Each) -> bool {
    is_below(program, each.list, level_of(node))
        && is_below(program, each.body, level_of(node))
        && operator_ranked(program, each.operator, level_of(node))
        && body_ranked(program, each.list, node.scope, each.scope)
}

/// 6.2, for one term: what it reads is below it.
pub fn is_ranked(program: &Program, e: usize) -> bool {
    let node = &program.terms[e];
    let level = level_of(node);
    match &node.term {
        Term::Boolean(_) => true,
        Term::Number(_) => true,
        Term::Ratio(_) => true,
        Term::Parameter(x) => own_ranked(program, scope_at(program, node.scope), *x, level),
        Term::Read(l) => read_ranked(program, node.scope, *l, level),
        Term::Given(x) => given_ranked(program, scope_at(program, node.scope), *x, level),
        Term::Binder(k) => binder_ranked(program, node.scope, *k, level),
        Term::Implicit(g) => implicit_ranked(program, *g, node.rank),
        Term::Project(a, label, definitions) => {
            project_ranked(program, *a, definitions, *label, node)
        }
        Term::Apply(application) => {
            apply_ranked(program, application, scope_at(program, node.scope))
        }
        Term::Primitive(_, operands) => operands_ranked(program, operands, level),
        Term::Junction(_, operands) => operands_ranked(program, operands, level),
        Term::Choose(default, branches) => {
            is_below(program, *default, level) && branches_ranked(program, branches, level)
        }
        Term::Veto(_, _) => true,
        Term::Probe(a) => is_below(program, *a, level),
        Term::List(elements) => operands_ranked(program, elements, level),
        Term::Each(each) => each_ranked(program, node, *each),
        Term::End(_, list) => is_below(program, *list, level),
        Term::Own => true,
        Term::Quantity(q) => {
            owner_ranked(program, q.owner, level)
                && unit_ranked_at(program, q.family, q.unit, node.rank)
        }
        Term::Magnitude(m) => {
            is_below(program, m.measure, level)
                && unit_ranked_at(program, m.family, m.unit, node.rank)
        }
        Term::Sized(_, operands, sizing) => {
            operands_ranked(program, operands, level) && sizing_ranked(program, *sizing, level)
        }
        Term::Text(_) => true,
        Term::Date(_) => true,
        Term::Time(_) => true,
        Term::Instant => true,
    }
}

// Types (6.3)

fn own_typed(program: &Program, scope: Scope, x: usize, ty: &Ty) -> bool {
    match scope {
        Scope::Definition(d) => {
            parameter_at(program, scope, x)
                && fits(&program.definitions[d].parameters[x].declared, ty)
        }
        _ => false,
    }
}

fn read_typed(program: &Program, scope: usize, l: usize, ty: &Ty) -> bool {
    match valid_definition(program, scope) {
        None => false,
        Some(d) => {
            l < field_count(&program.definitions[d])
                && fits(field_type(&program.definitions[d], l), ty)
        }
    }
}

fn binder_typed(program: &Program, scope: usize, k: usize, ty: &Ty) -> bool {
    k < variable_count(program, scope) && fits(&program.variables[scope][k].declared, ty)
}

fn own_instance_typed(program: &Program, scope: usize, ty: &Ty) -> bool {
    match valid_definition(program, scope) {
        None => false,
        Some(d) => has_instance(ty, d),
    }
}

fn implicit_typed(program: &Program, g: usize, ty: &Ty) -> bool {
    g < program.implicits.len() && fits(&program.implicits[g].declared, ty)
}

/// The label of a root, when it is a field.
fn root_label(definition: &Definition, root: Root) -> Option<usize> {
    match root {
        Root::Field(l) => {
            if l < field_count(definition) {
                Some(field_label(definition, l))
            } else {
                None
            }
        }
        _ => None,
    }
}

fn reads_root(node: &Node, root: Root) -> bool {
    match &node.term {
        Term::Own => matches!(root, Root::Own),
        Term::Read(l) => is_field_root(root, *l),
        Term::Binder(k) => is_variable_root(root, *k),
        _ => false,
    }
}

fn is_field_root(root: Root, l: usize) -> bool {
    match root {
        Root::Field(other) => other == l,
        _ => false,
    }
}

fn is_variable_root(root: Root, k: usize) -> bool {
    match root {
        Root::Variable(other) => other == k,
        _ => false,
    }
}

/// The operand of a projection of the label.
fn projected(node: &Node, label: usize) -> Option<usize> {
    match &node.term {
        Term::Project(a, other, _) => {
            if *other == label {
                Some(*a)
            } else {
                None
            }
        }
        _ => None,
    }
}

/// How far a term is compared with a path: what is left of the term, and the number of labels.
struct Spelling {
    term: Option<usize>,
    count: usize,
}

fn spell_label(program: &Program, labels: &[usize], spelling: Spelling) -> Spelling {
    let label = labels[spelling.count - 1];
    match spelling.term {
        None => Spelling {
            term: None,
            count: spelling.count - 1,
        },
        Some(e) => Spelling {
            term: projected_at(program, e, label),
            count: spelling.count - 1,
        },
    }
}

fn projected_at(program: &Program, e: usize, label: usize) -> Option<usize> {
    if e < program.terms.len() {
        projected(&program.terms[e], label)
    } else {
        None
    }
}

fn spell_labels(program: &Program, e: usize, labels: &[usize], count: usize) -> Option<usize> {
    let mut spelling = Spelling {
        term: Some(e),
        count,
    };
    while spelling.count > 0 {
        spelling = spell_label(program, labels, spelling);
    }
    spelling.term
}

/// The term spells the path up to a number of its labels (3.3).
fn spells(program: &Program, e: usize, path: &Path, count: usize) -> bool {
    match spell_labels(program, e, &path.labels, count) {
        None => false,
        Some(root) => root < program.terms.len() && reads_root(&program.terms[root], path.root),
    }
}

fn same_label_from(a: &[usize], from: usize, b: &[usize], i: usize) -> bool {
    a[from + i] == b[i]
}

/// The last labels of the first are the second.
fn ends_with(a: &[usize], from: usize, b: &[usize]) -> bool {
    let mut all = true;
    let mut i = 0;
    while i < b.len() && all {
        all = same_label_from(a, from, b, i);
        i += 1;
    }
    all
}

/// The path is the term and then the labels (6.3, projection).
fn joins_labels(program: &Program, e: usize, labels: &[usize], path: &Path) -> bool {
    labels.len() <= path.labels.len()
        && ends_with(&path.labels, path.labels.len() - labels.len(), labels)
        && spells(program, e, path, path.labels.len() - labels.len())
}

/// The path is the term, then the label and the labels.
fn joins_label(program: &Program, e: usize, label: usize, labels: &[usize], path: &Path) -> bool {
    labels.len() < path.labels.len()
        && ends_with(&path.labels, path.labels.len() - labels.len(), labels)
        && path.labels[path.labels.len() - labels.len() - 1] == label
        && spells(program, e, path, path.labels.len() - labels.len() - 1)
}

/// The path is the term and then the path of a definition (6.3, projection).
fn joins(program: &Program, e: usize, definition: &Definition, inner: &Path, path: &Path) -> bool {
    match inner.root {
        Root::Own => joins_labels(program, e, &inner.labels, path),
        _ => match root_label(definition, inner.root) {
            None => false,
            Some(label) => joins_label(program, e, label, &inner.labels, path),
        },
    }
}

fn lifted_path_fits(
    program: &Program,
    e: usize,
    definition: &Definition,
    inner: &Path,
    owned: &Owned,
) -> bool {
    match owned {
        Owned::None => false,
        Owned::Several => true,
        Owned::By(path) => {
            is_subset(&inner.definitions, &path.definitions)
                && joins(program, e, definition, inner, path)
        }
    }
}

fn lifted_owned_fits(
    program: &Program,
    e: usize,
    definition: &Definition,
    inner: &Owned,
    owned: &Owned,
) -> bool {
    match inner {
        Owned::By(path) => lifted_path_fits(program, e, definition, path, owned),
        _ => owned_fits(inner, owned),
    }
}

fn lifted_measure_fits(
    program: &Program,
    e: usize,
    definition: &Definition,
    inner: &MeasureType,
    ty: &Ty,
) -> bool {
    match base_measure(&ty.base) {
        None => false,
        Some(m) => {
            units_fit(inner, m) && lifted_owned_fits(program, e, definition, &inner.owned, &m.owned)
        }
    }
}

/// The type of a field, read in an instance that a term is, fits (6.3, projection).
fn lifted_fits(program: &Program, e: usize, definition: &Definition, inner: &Ty, ty: &Ty) -> bool {
    match base_measure(&inner.base) {
        None => fits(inner, ty) && !is_row(ty),
        Some(m) => {
            list_fits(inner.list, ty.list)
                && is_range(&inner.base) == is_range(&ty.base)
                && lifted_measure_fits(program, e, definition, m, ty)
        }
    }
}

fn label_typed(
    program: &Program,
    e: usize,
    definition: &Definition,
    label: usize,
    ty: &Ty,
) -> bool {
    match find_field(definition, label) {
        None => false,
        Some(l) => lifted_fits(program, e, definition, field_type(definition, l), ty),
    }
}

fn field_typed(
    program: &Program,
    e: usize,
    definitions: &[usize],
    label: usize,
    ty: &Ty,
    i: usize,
) -> bool {
    definitions[i] < program.definitions.len()
        && label_typed(program, e, &program.definitions[definitions[i]], label, ty)
}

fn fields_typed(program: &Program, e: usize, definitions: &[usize], label: usize, ty: &Ty) -> bool {
    let mut all = true;
    let mut i = 0;
    while i < definitions.len() && all {
        all = field_typed(program, e, definitions, label, ty, i);
        i += 1;
    }
    all
}

fn operand_is_instance(program: &Program, a: usize, definitions: &[usize]) -> bool {
    a < program.terms.len() && is_instance_of(&program.terms[a].ty, definitions)
}

fn is_veto_term(node: &Node) -> bool {
    matches!(&node.term, Term::Veto(_, _))
}

fn is_veto_at(program: &Program, e: usize) -> bool {
    e < program.terms.len() && is_veto_term(&program.terms[e])
}

/// 6.3: a literal argument has the type, and so has another when the type says the same in every
/// instance. A veto has no value. No row parameter is bound.
fn argument_fits(program: &Program, argument: Argument, declared: &Ty) -> bool {
    !is_row(declared)
        && ((has_type(program, argument.term, declared) && (argument.literal || is_free(declared)))
            || is_veto_at(program, argument.term))
}

fn argument_typed(
    program: &Program,
    callee: &Definition,
    arguments: &[Argument],
    i: usize,
) -> bool {
    arguments[i].parameter < callee.parameters.len()
        && argument_fits(
            program,
            arguments[i],
            &callee.parameters[arguments[i].parameter].declared,
        )
}

fn arguments_typed(program: &Program, callee: &Definition, arguments: &[Argument]) -> bool {
    let mut all = true;
    let mut i = 0;
    while i < arguments.len() && all {
        all = argument_typed(program, callee, arguments, i);
        i += 1;
    }
    all
}

fn provider_typed(program: &Program, providers: &[Provider], i: usize) -> bool {
    providers[i].implicit < program.implicits.len()
        && has_type(
            program,
            providers[i].term,
            &program.implicits[providers[i].implicit].declared,
        )
}

pub fn providers_typed(program: &Program, providers: &[Provider]) -> bool {
    let mut all = true;
    let mut i = 0;
    while i < providers.len() && all {
        all = provider_typed(program, providers, i);
        i += 1;
    }
    all
}

/// The argument that binds a parameter.
pub fn find_argument(arguments: &[Argument], x: usize) -> Option<Argument> {
    let mut found = None;
    let mut i = 0;
    while i < arguments.len() && found.is_none() {
        found = argument_at(arguments, x, i);
        i += 1;
    }
    found
}

fn argument_at(arguments: &[Argument], x: usize, i: usize) -> Option<Argument> {
    if arguments[i].parameter == x {
        Some(arguments[i])
    } else {
        None
    }
}

/// 6.4, rule 6: a parameter of an instance type has a default term, or is bound.
pub fn is_provided(parameter: &Parameter, bound: bool) -> bool {
    bound || parameter.default.is_some() || !is_instance(&parameter.declared)
}

fn parameter_provided(callee: &Definition, arguments: &[Argument], i: usize) -> bool {
    is_provided(&callee.parameters[i], find_argument(arguments, i).is_some())
}

pub fn all_provided(callee: &Definition, arguments: &[Argument]) -> bool {
    let mut all = true;
    let mut i = 0;
    while i < callee.parameters.len() && all {
        all = parameter_provided(callee, arguments, i);
        i += 1;
    }
    all
}

fn apply_typed(program: &Program, application: &Application, ty: &Ty) -> bool {
    application.definition < program.definitions.len()
        && has_instance(ty, application.definition)
        && arguments_typed(
            program,
            &program.definitions[application.definition],
            &application.arguments,
        )
        && all_provided(
            &program.definitions[application.definition],
            &application.arguments,
        )
        && providers_typed(program, &application.providers)
}

fn operand_kind(program: &Program, e: usize) -> Option<Kind> {
    if e < program.terms.len() {
        kind_of(&program.terms[e].ty)
    } else {
        None
    }
}

fn row_gives(result: Option<Kind>, ty: &Ty) -> bool {
    match result {
        None => false,
        Some(kind) => is(ty, kind),
    }
}

fn unary_typed(program: &Program, operator: Operator, a: usize, ty: &Ty) -> bool {
    match operand_kind(program, a) {
        None => false,
        Some(a) => row_gives(row(operator, &[a]), ty),
    }
}

fn binary_typed(program: &Program, operator: Operator, a: usize, b: usize, ty: &Ty) -> bool {
    match operand_kind(program, a) {
        None => false,
        Some(a) => match operand_kind(program, b) {
            None => false,
            Some(b) => row_gives(row(operator, &[a, b]), ty),
        },
    }
}

fn fits_in(n: usize, length: Option<usize>) -> bool {
    match length {
        None => false,
        Some(m) => n <= m,
    }
}

fn sum_fits(a: usize, b: usize, length: Option<usize>) -> bool {
    match a.checked_add(b) {
        None => false,
        Some(n) => fits_in(n, length),
    }
}

/// 6.3: `++`.
fn append_typed(program: &Program, operands: &[usize], ty: &Ty) -> bool {
    operands.len() == 2
        && operands[0] < program.terms.len()
        && operands[1] < program.terms.len()
        && elements_fit(&program.terms[operands[0]].ty, ty)
        && elements_fit(&program.terms[operands[1]].ty, ty)
        && sum_fits(
            length(&program.terms[operands[0]].ty),
            length(&program.terms[operands[1]].ty),
            ty.list,
        )
}

/// 6.3: `top`.
fn top_typed(program: &Program, operands: &[usize], ty: &Ty) -> bool {
    operands.len() == 2
        && ty.list.is_some()
        && has_type(program, operands[0], ty)
        && has_kind(program, operands[1], Kind::Number)
}

fn is_comparison(operator: Operator) -> bool {
    matches!(
        operator,
        Operator::Less | Operator::AtMost | Operator::Greater | Operator::AtLeast | Operator::Is
    )
}

fn is_scaling(operator: Operator) -> bool {
    matches!(
        operator,
        Operator::Multiply | Operator::Divide | Operator::Power
    )
}

/// The unit is one of both types, and literal when one of them has no known owner.
fn is_shared(family: &Family, a: &MeasureType, b: &MeasureType, i: usize) -> bool {
    is_among(&b.units, a.units[i])
        && ((is_by(&a.owned) && is_by(&b.owned)) || is_literal_unit(family, a.units[i]))
}

fn share_unit(family: &Family, a: &MeasureType, b: &MeasureType) -> bool {
    let mut any = false;
    let mut i = 0;
    while i < a.units.len() && !any {
        any = is_shared(family, a, b, i);
        i += 1;
    }
    any
}

/// 6.3: two measures of one family that meet at shared units (4.2).
fn measures_meet(program: &Program, a: &MeasureType, b: &MeasureType) -> bool {
    a.family == b.family
        && a.family < program.families.len()
        && share_unit(&program.families[a.family], a, b)
}

fn meets_measure(program: &Program, a: &MeasureType, b: &Ty) -> bool {
    match measure_of(b) {
        None => false,
        Some(b) => measures_meet(program, a, b),
    }
}

fn types_meet(program: &Program, a: &Ty, b: &Ty) -> bool {
    match measure_of(a) {
        None => false,
        Some(a) => meets_measure(program, a, b),
    }
}

/// 6.3: a comparison of measures.
fn comparison_typed(program: &Program, operands: &[usize], ty: &Ty) -> bool {
    operands.len() == 2
        && operands[0] < program.terms.len()
        && operands[1] < program.terms.len()
        && is(ty, Kind::Boolean)
        && types_meet(
            program,
            &program.terms[operands[0]].ty,
            &program.terms[operands[1]].ty,
        )
}

/// The kind of the base of the values of a type: that of a measure is a number (7.11).
fn base_kind_of(ty: &Ty) -> Option<Kind> {
    if measure_of(ty).is_some() {
        Some(Kind::Number)
    } else {
        kind_of(ty)
    }
}

fn operand_base(program: &Program, e: usize) -> Option<Kind> {
    if e < program.terms.len() {
        base_kind_of(&program.terms[e].ty)
    } else {
        None
    }
}

fn is_number(kind: Option<Kind>) -> bool {
    match kind {
        None => false,
        Some(kind) => crate::operators::same(kind, Kind::Number),
    }
}

/// The operator takes the base kinds of the operands to a number.
fn scales_to_number(program: &Program, operator: Operator, a: usize, b: usize) -> bool {
    match operand_base(program, a) {
        None => false,
        Some(a) => match operand_base(program, b) {
            None => false,
            Some(b) => is_number(row(operator, &[a, b])),
        },
    }
}

/// 6.3: a product or a quotient of measures and numbers, as a number.
fn scaling_typed(program: &Program, operator: Operator, operands: &[usize], ty: &Ty) -> bool {
    operands.len() == 2
        && is(ty, Kind::Number)
        && scales_to_number(program, operator, operands[0], operands[1])
}

/// 6.3: a primitive on measures whose result is none.
fn measures_typed(program: &Program, operator: Operator, operands: &[usize], ty: &Ty) -> bool {
    if is_comparison(operator) {
        comparison_typed(program, operands, ty)
    } else {
        is_scaling(operator) && scaling_typed(program, operator, operands, ty)
    }
}

fn plain_typed(program: &Program, operator: Operator, operands: &[usize], ty: &Ty) -> bool {
    table_typed(program, operator, operands, ty) || measures_typed(program, operator, operands, ty)
}

fn all_ends(program: &Program, operands: &[usize], ty: &Ty) -> bool {
    operands.len() == 2
        && operands[0] < program.terms.len()
        && operands[1] < program.terms.len()
        && is_end_of(&program.terms[operands[0]].ty, ty)
        && is_end_of(&program.terms[operands[1]].ty, ty)
}

/// 6.3: `lower` and `upper`.
fn end_of_typed(program: &Program, operands: &[usize], ty: &Ty) -> bool {
    operands.len() == 1
        && operands[0] < program.terms.len()
        && ends_fit(&program.terms[operands[0]].ty, ty)
}

fn meets_ends(program: &Program, a: &MeasureType, range: &Ty) -> bool {
    match end_measure_of(range) {
        None => false,
        Some(b) => measures_meet(program, a, b),
    }
}

fn kind_has_ends(kind: Option<Kind>, range: &Ty) -> bool {
    match kind {
        None => false,
        Some(kind) => is_ordered(kind) && has_ends(range, kind),
    }
}

fn is_member_of(program: &Program, ty: &Ty, range: &Ty) -> bool {
    match measure_of(ty) {
        None => kind_has_ends(kind_of(ty), range),
        Some(m) => meets_ends(program, m, range),
    }
}

/// 6.3: `member`.
fn member_typed(program: &Program, operands: &[usize], ty: &Ty) -> bool {
    operands.len() == 2
        && operands[0] < program.terms.len()
        && operands[1] < program.terms.len()
        && is(ty, Kind::Boolean)
        && is_member_of(
            program,
            &program.terms[operands[0]].ty,
            &program.terms[operands[1]].ty,
        )
}

fn is_of_kind(program: &Program, e: usize, kind: FamilyKind) -> bool {
    match operand_measure(program, e) {
        None => false,
        Some(m) => is_family_kind(&program.families, m.family, kind),
    }
}

/// 6.3: a shift by a measure of a family of the kind.
fn shift_typed(program: &Program, operands: &[usize], kind: FamilyKind, ty: &Ty) -> bool {
    operands.len() == 2
        && is(ty, Kind::Date)
        && has_kind(program, operands[0], Kind::Date)
        && is_of_kind(program, operands[1], kind)
}

/// 8.2: the calendar year, month or week of a date.
fn calendar_typed(program: &Program, operands: &[usize], ty: &Ty) -> bool {
    operands.len() == 1 && has_kind(program, operands[0], Kind::Date) && has_ends(ty, Kind::Date)
}

fn key_part_typed(program: &Program, operands: &[usize], key: &[KeyPart], i: usize) -> bool {
    operands[i + 1] < program.terms.len() && is_key_part(&program.terms[operands[i + 1]].ty, key[i])
}

/// The operands after the first are the parts of a key.
fn key_parts_typed(program: &Program, operands: &[usize], key: &[KeyPart]) -> bool {
    let mut all = true;
    let mut i = 0;
    while i < key.len() && all {
        all = key_part_typed(program, operands, key, i);
        i += 1;
    }
    all
}

fn key_value_typed(program: &Program, operands: &[usize], key: &[KeyPart], i: usize) -> bool {
    operands[i + 1] < program.terms.len()
        && is_key_value(&program.terms[operands[i + 1]].ty, key[i])
}

/// The operands after the first match the parts of a key.
fn key_values_typed(program: &Program, operands: &[usize], key: &[KeyPart]) -> bool {
    let mut all = true;
    let mut i = 0;
    while i < key.len() && all {
        all = key_value_typed(program, operands, key, i);
        i += 1;
    }
    all
}

fn entry_of(program: &Program, operands: &[usize], index: &IndexType) -> bool {
    1 <= index.length
        && operands.len() - 1 == index.key.len()
        && operand_is_instance(program, operands[0], &index.definitions)
        && key_parts_typed(program, operands, &index.key)
}

/// 6.3: `entry`.
fn entry_typed(program: &Program, operands: &[usize], ty: &Ty) -> bool {
    match index_of(ty) {
        None => false,
        Some(index) => !operands.is_empty() && entry_of(program, operands, index),
    }
}

fn lookup_in(program: &Program, operands: &[usize], index: &IndexType, ty: &Ty) -> bool {
    operands.len() - 1 == index.key.len()
        && is_instances(ty, &index.definitions)
        && key_values_typed(program, operands, &index.key)
}

fn lookup_of(program: &Program, operands: &[usize], ty: &Ty) -> bool {
    match index_of(&program.terms[operands[0]].ty) {
        None => false,
        Some(index) => lookup_in(program, operands, index, ty),
    }
}

/// 6.3: `lookup`.
fn lookup_typed(program: &Program, operands: &[usize], ty: &Ty) -> bool {
    !operands.is_empty() && operands[0] < program.terms.len() && lookup_of(program, operands, ty)
}

/// 6.3, primitive, `++` and `top`.
fn primitive_typed(program: &Program, operator: Operator, operands: &[usize], ty: &Ty) -> bool {
    match operator {
        Operator::Append => append_typed(program, operands, ty),
        Operator::Top => top_typed(program, operands, ty),
        Operator::Entry => entry_typed(program, operands, ty),
        Operator::Lookup => lookup_typed(program, operands, ty),
        Operator::Range => all_ends(program, operands, ty),
        Operator::Lower => end_of_typed(program, operands, ty),
        Operator::Upper => end_of_typed(program, operands, ty),
        Operator::Member => member_typed(program, operands, ty),
        Operator::ShiftDuration => shift_typed(program, operands, FamilyKind::Duration, ty),
        Operator::ShiftCalendar => shift_typed(program, operands, FamilyKind::Calendar, ty),
        Operator::CalendarYear => calendar_typed(program, operands, ty),
        Operator::CalendarMonth => calendar_typed(program, operands, ty),
        Operator::CalendarWeek => calendar_typed(program, operands, ty),
        _ => plain_typed(program, operator, operands, ty),
    }
}

/// The operator table (8.2).
fn table_typed(program: &Program, operator: Operator, operands: &[usize], ty: &Ty) -> bool {
    if operands.len() == 1 {
        unary_typed(program, operator, operands[0], ty)
    } else if operands.len() == 2 {
        binary_typed(program, operator, operands[0], operands[1], ty)
    } else {
        false
    }
}

fn operand_boolean(program: &Program, operands: &[usize], i: usize) -> bool {
    has_kind(program, operands[i], Kind::Boolean)
}

fn operands_boolean(program: &Program, operands: &[usize]) -> bool {
    let mut all = true;
    let mut i = 0;
    while i < operands.len() && all {
        all = operand_boolean(program, operands, i);
        i += 1;
    }
    all
}

fn branch_typed(program: &Program, branches: &[Branch], ty: &Ty, i: usize) -> bool {
    has_kind(program, branches[i].condition, Kind::Boolean)
        && has_type(program, branches[i].body, ty)
}

fn branches_typed(program: &Program, branches: &[Branch], ty: &Ty) -> bool {
    let mut all = true;
    let mut i = 0;
    while i < branches.len() && all {
        all = branch_typed(program, branches, ty, i);
        i += 1;
    }
    all
}

fn item_typed(program: &Program, elements: &[usize], ty: &Ty, i: usize) -> bool {
    elements[i] < program.terms.len() && is_item_of(&program.terms[elements[i]].ty, ty)
}

fn items_typed(program: &Program, elements: &[usize], ty: &Ty) -> bool {
    let mut all = true;
    let mut i = 0;
    while i < elements.len() && all {
        all = item_typed(program, elements, ty, i);
        i += 1;
    }
    all
}

/// 6.3: a list literal.
fn list_typed(program: &Program, elements: &[usize], ty: &Ty) -> bool {
    fits_in(elements.len(), ty.list) && items_typed(program, elements, ty)
}

fn variable_typed(outer: &[Variable], inner: &[Variable], k: usize) -> bool {
    k < inner.len() && fits(&outer[k].declared, &inner[k].declared)
}

/// The variables of a scope have the types of those of another.
fn variables_typed(outer: &[Variable], inner: &[Variable]) -> bool {
    let mut all = true;
    let mut k = 0;
    while k < outer.len() && all {
        all = variable_typed(outer, inner, k);
        k += 1;
    }
    all
}

fn last_typed(list: &Ty, inner: &[Variable]) -> bool {
    !inner.is_empty() && element_fits(list, &inner[inner.len() - 1].declared)
}

fn body_typed(program: &Program, list: &Ty, outer: usize, scope: usize) -> bool {
    outer < program.variables.len()
        && scope < program.variables.len()
        && variables_typed(
            scope_variables(program, outer),
            scope_variables(program, scope),
        )
        && last_typed(list, scope_variables(program, scope))
}

// Measures (6.3)

/// The definitions that a type of instances is of are those of the path, which the term spells.
pub fn owner_spells(program: &Program, e: usize, path: &Path) -> bool {
    e < program.terms.len()
        && is_instance_of(&program.terms[e].ty, &path.definitions)
        && spells(program, e, path, path.labels.len())
}

/// The origin of an owner (6.3).
fn is_origin(program: &Program, owner: Option<usize>, owned: &Owned) -> bool {
    match owner {
        None => is_unowned(owned) || is_several(owned),
        Some(e) => is_origin_of(program, e, owned),
    }
}

fn is_several(owned: &Owned) -> bool {
    matches!(owned, Owned::Several)
}

fn is_origin_of(program: &Program, e: usize, owned: &Owned) -> bool {
    match owned {
        Owned::By(path) => owner_spells(program, e, path),
        _ => false,
    }
}

fn is_unit_of(program: &Program, m: &MeasureType, unit: usize) -> bool {
    m.family < program.families.len()
        && is_among(&m.units, unit)
        && (is_by(&m.owned) || is_literal_unit(&program.families[m.family], unit))
}

/// 6.3: a measure literal.
fn quantity_typed(program: &Program, q: &Quantity, ty: &Ty) -> bool {
    match measure_of(ty) {
        None => false,
        Some(m) => {
            is_exact(&q.number)
                && m.family == q.family
                && is_unit_of(program, m, q.unit)
                && is_origin(program, q.owner, &m.owned)
        }
    }
}

fn magnitude_of(program: &Program, m: &MeasureType, magnitude: Magnitude) -> bool {
    m.family == magnitude.family && is_unit_of(program, m, magnitude.unit)
}

/// 6.3: a magnitude in a unit.
fn magnitude_typed(program: &Program, magnitude: Magnitude, ty: &Ty) -> bool {
    magnitude.measure < program.terms.len()
        && is(ty, Kind::Number)
        && match measure_of(&program.terms[magnitude.measure].ty) {
            None => false,
            Some(m) => magnitude_of(program, m, magnitude),
        }
}

/// The operand is a measure of the type, or of its family and units with no owner.
fn keeps(program: &Program, e: usize, m: &MeasureType) -> bool {
    match operand_measure(program, e) {
        None => false,
        Some(a) => {
            units_fit(a, m) && is_owned_as(&a.owned, &m.owned) && measures_meet(program, a, m)
        }
    }
}

fn operand_measure(program: &Program, e: usize) -> Option<&MeasureType> {
    if e < program.terms.len() {
        measure_of(&program.terms[e].ty)
    } else {
        None
    }
}

fn is_kept(program: &Program, e: usize, m: &MeasureType) -> bool {
    match operand_measure(program, e) {
        None => false,
        Some(a) => measure_fits(a, m),
    }
}

fn keeps_at(program: &Program, operands: &[usize], m: &MeasureType, i: usize) -> bool {
    keeps(program, operands[i], m)
}

/// Every operand is a measure of the type, or of its family and units with no owner, and meets the
/// type.
fn all_keep(program: &Program, operands: &[usize], m: &MeasureType) -> bool {
    let mut all = true;
    let mut i = 0;
    while i < operands.len() && all {
        all = keeps_at(program, operands, m, i);
        i += 1;
    }
    all
}

fn is_additive(operator: Operator) -> bool {
    matches!(operator, Operator::Add | Operator::Subtract)
}

fn is_rounding(operator: Operator) -> bool {
    matches!(
        operator,
        Operator::Round | Operator::Floor | Operator::Ceiling
    )
}

/// The operator is of measures of one family (6.3), with this number of operands.
fn is_of_family(operator: Operator, count: usize) -> bool {
    (is_additive(operator) && count == 2)
        || (is_rounding(operator) && (count == 1 || count == 2))
        || (matches!(operator, Operator::Absolute) && count == 1)
}

fn is_numeric_operand(program: &Program, e: usize) -> bool {
    has_kind(program, e, Kind::Number) || has_kind(program, e, Kind::Ratio)
}

/// The other operand of a product or a quotient that keeps the measure is a number or a ratio.
fn scales_kept(program: &Program, operator: Operator, operands: &[usize], j: usize) -> bool {
    operands.len() == 2
        && match operator {
            Operator::Multiply => is_numeric_operand(program, operands[1 - j]),
            Operator::Divide => j == 0 && is_numeric_operand(program, operands[1]),
            _ => false,
        }
}

/// 6.3, `keep`.
fn keep_typed(
    program: &Program,
    operator: Operator,
    operands: &[usize],
    j: usize,
    m: &MeasureType,
) -> bool {
    !is_several(&m.owned)
        && j < operands.len()
        && is_kept(program, operands[j], m)
        && ((is_of_family(operator, operands.len())
            && (j == 0 || is_additive(operator))
            && all_keep(program, operands, m))
            || (j < 2 && scales_kept(program, operator, operands, j)))
}

fn units_kept(program: &Program, operands: &[usize], m: &MeasureType, i: usize) -> bool {
    match operand_measure(program, operands[i]) {
        None => false,
        Some(a) => units_fit(a, m),
    }
}

fn all_units_kept(program: &Program, operands: &[usize], m: &MeasureType) -> bool {
    let mut all = true;
    let mut i = 0;
    while i < operands.len() && all {
        all = units_kept(program, operands, m, i);
        i += 1;
    }
    all
}

/// 6.3, `loose` and `fresh`.
fn fresh_typed(
    program: &Program,
    operator: Operator,
    operands: &[usize],
    owner: Option<usize>,
    m: &MeasureType,
) -> bool {
    (is_several(&m.owned)
        && owner.is_none()
        && is_of_family(operator, operands.len())
        && all_units_kept(program, operands, m))
        || (is_scaling(operator)
            && operands.len() == 2
            && scales_to_number(program, operator, operands[0], operands[1])
            && is_origin(program, owner, &m.owned))
}

fn is_date_range(program: &Program, e: usize) -> bool {
    e < program.terms.len() && has_ends(&program.terms[e].ty, Kind::Date)
}

/// 6.3: a span, as a measure of a family of the kind.
fn span_typed(
    program: &Program,
    operands: &[usize],
    owner: Option<usize>,
    kind: FamilyKind,
    m: &MeasureType,
) -> bool {
    operands.len() == 1
        && is_date_range(program, operands[0])
        && is_family_kind(&program.families, m.family, kind)
        && is_origin(program, owner, &m.owned)
}

fn made_typed(
    program: &Program,
    operator: Operator,
    operands: &[usize],
    owner: Option<usize>,
    m: &MeasureType,
) -> bool {
    match operator {
        Operator::SpanDuration => span_typed(program, operands, owner, FamilyKind::Duration, m),
        Operator::SpanCalendar => span_typed(program, operands, owner, FamilyKind::Calendar, m),
        _ => fresh_typed(program, operator, operands, owner, m),
    }
}

fn sizing_typed(
    program: &Program,
    operator: Operator,
    operands: &[usize],
    sizing: Sizing,
    m: &MeasureType,
) -> bool {
    match sizing {
        Sizing::Keep(j) => keep_typed(program, operator, operands, j, m),
        Sizing::Fresh(family, owner) => {
            m.family == family && made_typed(program, operator, operands, owner, m)
        }
    }
}

/// 6.3: a primitive whose result is a measure.
fn sized_typed(
    program: &Program,
    operator: Operator,
    operands: &[usize],
    sizing: Sizing,
    ty: &Ty,
) -> bool {
    match measure_of(ty) {
        None => false,
        Some(m) => sizing_typed(program, operator, operands, sizing, m),
    }
}

/// 6.3: a sum of measures of a family.
fn total_measure_typed(
    program: &Program,
    family: usize,
    owner: Option<usize>,
    body: usize,
    m: &MeasureType,
) -> bool {
    m.family == family
        && match owner {
            None => {
                (is_several(&m.owned) && units_kept(program, &[body], m, 0))
                    || (is_unowned(&m.owned) && is_kept(program, body, m))
            }
            Some(e) => is_origin_of(program, e, &m.owned) && is_kept(program, body, m),
        }
}

fn total_typed(
    program: &Program,
    family: usize,
    owner: Option<usize>,
    body: usize,
    ty: &Ty,
) -> bool {
    match measure_of(ty) {
        None => false,
        Some(m) => total_measure_typed(program, family, owner, body, m),
    }
}

fn sum_typed(program: &Program, total: Total, body: usize, ty: &Ty) -> bool {
    match total {
        Total::Amount(amount) => amount_typed(program, amount, body, ty),
        Total::Loose(family) => total_typed(program, family, None, body, ty),
        Total::Owned(family, e) => total_typed(program, family, Some(e), body, ty),
    }
}

fn amount_typed(program: &Program, amount: Amount, body: usize, ty: &Ty) -> bool {
    is(ty, amount_kind(amount)) && has_kind(program, body, amount_kind(amount))
}

fn amount_kind(amount: Amount) -> Kind {
    match amount {
        Amount::Number => Kind::Number,
        Amount::Ratio => Kind::Ratio,
    }
}

fn has_order(program: &Program, e: usize) -> bool {
    is_ordered_kind(operand_kind(program, e)) || operand_measure(program, e).is_some()
}

fn is_ordered_kind(kind: Option<Kind>) -> bool {
    match kind {
        None => false,
        Some(kind) => is_ordered(kind),
    }
}

/// 6.3: a list operator, for its list and its body.
fn operator_typed(
    program: &Program,
    operator: ListOperator,
    list: &Ty,
    body: usize,
    ty: &Ty,
) -> bool {
    match operator {
        ListOperator::Map => listed_fits(&program.terms[body].ty, length(list), ty),
        ListOperator::Filter => fits(list, ty) && has_kind(program, body, Kind::Boolean),
        ListOperator::Sort(_) => fits(list, ty) && has_order(program, body),
        ListOperator::Find(y) => has_type(program, y, ty) && has_kind(program, body, Kind::Boolean),
        ListOperator::Junction(_) => {
            is(ty, Kind::Boolean) && has_kind(program, body, Kind::Boolean)
        }
        ListOperator::Sum(total) => sum_typed(program, total, body, ty),
        ListOperator::Product(amount) => amount_typed(program, amount, body, ty),
        ListOperator::Unique => is(ty, Kind::Boolean) && is_entry(&program.terms[body].ty),
        ListOperator::Index => index_typed(length(list), &program.terms[body].ty, ty),
    }
}

/// 6.3: `index`, of entries.
fn index_typed(length: usize, body: &Ty, ty: &Ty) -> bool {
    is_entry(body)
        && match index_of(ty) {
            None => false,
            Some(index) => length <= index.length && entry_fits(body, index),
        }
}

fn entry_fits(body: &Ty, index: &IndexType) -> bool {
    match index_of(body) {
        None => false,
        Some(entry) => key_fits(entry, index),
    }
}

fn each_typed(program: &Program, node: &Node, each: Each) -> bool {
    each.list < program.terms.len()
        && each.body < program.terms.len()
        && program.terms[each.list].ty.list.is_some()
        && body_typed(
            program,
            &program.terms[each.list].ty,
            node.scope,
            each.scope,
        )
        && operator_typed(
            program,
            each.operator,
            &program.terms[each.list].ty,
            each.body,
            &node.ty,
        )
}

/// 6.3: `first` and `last`.
fn end_typed(program: &Program, list: usize, ty: &Ty) -> bool {
    list < program.terms.len() && element_fits(&program.terms[list].ty, ty)
}

fn scope_fields(program: &Program, scope: usize) -> usize {
    match valid_definition(program, scope) {
        None => 0,
        Some(d) => field_count(&program.definitions[d]),
    }
}

/// What a type is well formed in, in a scope.
pub fn within(program: &Program, scope: usize) -> Within<'_> {
    Within {
        count: program.definitions.len(),
        families: &program.families,
        definition: valid_definition(program, scope),
        fields: scope_fields(program, scope),
        variables: variable_count(program, scope),
    }
}

/// 6.3, for one term: it has the type it is written with.
pub fn is_typed(program: &Program, e: usize) -> bool {
    let node = &program.terms[e];
    is_well_formed(&node.ty, within(program, node.scope)) && term_typed(program, node)
}

fn term_typed(program: &Program, node: &Node) -> bool {
    match &node.term {
        Term::Boolean(_) => is(&node.ty, Kind::Boolean),
        Term::Number(q) => is(&node.ty, Kind::Number) && is_exact(q),
        Term::Ratio(q) => is(&node.ty, Kind::Ratio) && is_exact(q),
        Term::Parameter(x) => own_typed(program, scope_at(program, node.scope), *x, &node.ty),
        Term::Read(l) => read_typed(program, node.scope, *l, &node.ty),
        Term::Given(x) => own_typed(program, scope_at(program, node.scope), *x, &node.ty),
        Term::Binder(k) => binder_typed(program, node.scope, *k, &node.ty),
        Term::Implicit(g) => implicit_typed(program, *g, &node.ty),
        Term::Project(a, label, definitions) => {
            operand_is_instance(program, *a, definitions)
                && fields_typed(program, *a, definitions, *label, &node.ty)
        }
        Term::Apply(application) => apply_typed(program, application, &node.ty),
        Term::Primitive(operator, operands) => {
            primitive_typed(program, *operator, operands, &node.ty)
        }
        Term::Junction(_, operands) => {
            is(&node.ty, Kind::Boolean) && operands_boolean(program, operands)
        }
        Term::Choose(default, branches) => {
            has_type(program, *default, &node.ty) && branches_typed(program, branches, &node.ty)
        }
        Term::Veto(_, _) => true,
        Term::Probe(a) => is(&node.ty, Kind::Boolean) && *a < program.terms.len(),
        Term::List(elements) => list_typed(program, elements, &node.ty),
        Term::Each(each) => each_typed(program, node, *each),
        Term::End(_, list) => end_typed(program, *list, &node.ty),
        Term::Own => own_instance_typed(program, node.scope, &node.ty),
        Term::Quantity(q) => quantity_typed(program, q, &node.ty),
        Term::Magnitude(m) => magnitude_typed(program, *m, &node.ty),
        Term::Sized(operator, operands, sizing) => {
            sized_typed(program, *operator, operands, *sizing, &node.ty)
        }
        Term::Text(text) => is(&node.ty, Kind::Text) && is_text(text),
        Term::Date(d) => is(&node.ty, Kind::Date) && is_valid_date(d.date),
        Term::Time(t) => is(&node.ty, Kind::Time) && is_valid_time(t.time),
        Term::Instant => is(&node.ty, Kind::Date),
    }
}
