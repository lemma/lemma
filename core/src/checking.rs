//! The premises of terms (`CORE.md` 6.1 to 6.3), for one term.

use crate::operators::{row, Kind};
use crate::programs::{
    Amount, Application, Argument, Branch, Definition, Each, ListOperator, Node, Operator,
    Parameter, Predicate, Program, Provider, Scope, Term, Ty, Variable,
};
use crate::rationals::is_exact;
use crate::types::{
    element_fits, elements_fit, fits, has_instance, is, is_instance, is_instance_of, is_item_of,
    is_row, is_rowless, kind_of, length, lifted_fits, listed_fits,
};

/// The term has the scope.
pub fn has_scope(program: &Program, e: usize, scope: usize) -> bool {
    e < program.terms.len() && program.terms[e].scope == scope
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

fn operator_scoped(program: &Program, operator: ListOperator, scope: usize) -> bool {
    match operator {
        ListOperator::Find(y) => is_element_term(program, y, scope),
        _ => true,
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
        && operator_scoped(program, each.operator, each.scope)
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
fn argument_scoped(program: &Program, arguments: &[Argument], scope: usize, i: usize) -> bool {
    has_scope(program, arguments[i].term, scope)
        && (i == 0 || arguments[i - 1].parameter < arguments[i].parameter)
}

fn arguments_scoped(program: &Program, arguments: &[Argument], scope: usize) -> bool {
    let mut all = true;
    let mut i = 0;
    while i < arguments.len() && all {
        all = argument_scoped(program, arguments, scope, i);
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

/// Every implicit before this one is lower.
fn provider_scoped(program: &Program, providers: &[Provider], scope: usize, i: usize) -> bool {
    has_scope(program, providers[i].term, scope)
        && providers[i].implicit < program.implicits.len()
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
        && arguments_scoped(program, &application.arguments, node.scope)
        && arguments_exist(
            &program.definitions[application.definition],
            &application.arguments,
        )
        && providers_scoped(program, &application.providers, node.scope)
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

fn project_ranked(
    program: &Program,
    a: usize,
    definitions: &[usize],
    label: usize,
    level: Level,
) -> bool {
    is_below(program, a, level)
        && fields_ranked(
            program,
            definitions,
            label,
            level.rank,
            is_row_term(program, a),
        )
}

fn argument_ranked(
    program: &Program,
    callee: &Definition,
    arguments: &[Argument],
    i: usize,
) -> bool {
    arguments[i].parameter < callee.parameters.len()
        && has_rank_below(
            program,
            arguments[i].term,
            callee.parameters[arguments[i].parameter].rank,
        )
}

fn arguments_ranked(program: &Program, callee: &Definition, arguments: &[Argument]) -> bool {
    let mut all = true;
    let mut i = 0;
    while i < arguments.len() && all {
        all = argument_ranked(program, callee, arguments, i);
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

fn apply_ranked(program: &Program, application: &Application) -> bool {
    application.definition < program.definitions.len()
        && arguments_ranked(
            program,
            &program.definitions[application.definition],
            &application.arguments,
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
        _ => true,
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
        Term::Given(_) => true,
        Term::Binder(k) => binder_ranked(program, node.scope, *k, level),
        Term::Implicit(g) => implicit_ranked(program, *g, node.rank),
        Term::Project(a, label, definitions) => {
            project_ranked(program, *a, definitions, *label, level)
        }
        Term::Apply(application) => apply_ranked(program, application),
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

fn implicit_typed(program: &Program, g: usize, ty: &Ty) -> bool {
    g < program.implicits.len() && fits(&program.implicits[g].declared, ty)
}

fn label_typed(definition: &Definition, label: usize, ty: &Ty) -> bool {
    match find_field(definition, label) {
        None => false,
        Some(l) => lifted_fits(field_type(definition, l), ty),
    }
}

fn field_typed(program: &Program, definitions: &[usize], label: usize, ty: &Ty, i: usize) -> bool {
    definitions[i] < program.definitions.len()
        && label_typed(&program.definitions[definitions[i]], label, ty)
}

fn fields_typed(program: &Program, definitions: &[usize], label: usize, ty: &Ty) -> bool {
    let mut all = true;
    let mut i = 0;
    while i < definitions.len() && all {
        all = field_typed(program, definitions, label, ty, i);
        i += 1;
    }
    all
}

fn operand_is_instance(program: &Program, a: usize, definitions: &[usize]) -> bool {
    a < program.terms.len() && is_instance_of(&program.terms[a].ty, definitions)
}

fn argument_typed(
    program: &Program,
    callee: &Definition,
    arguments: &[Argument],
    i: usize,
) -> bool {
    arguments[i].parameter < callee.parameters.len()
        && is_rowless(&callee.parameters[arguments[i].parameter].declared)
        && has_type(
            program,
            arguments[i].term,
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

/// The position of the argument that binds a parameter.
pub fn find_argument(arguments: &[Argument], x: usize) -> Option<usize> {
    let mut found = None;
    let mut i = 0;
    while i < arguments.len() && found.is_none() {
        found = argument_at(arguments, x, i);
        i += 1;
    }
    found
}

fn argument_at(arguments: &[Argument], x: usize, i: usize) -> Option<usize> {
    if arguments[i].parameter == x {
        Some(arguments[i].term)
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

/// 6.3, primitive, `++` and `top`.
fn primitive_typed(program: &Program, operator: Operator, operands: &[usize], ty: &Ty) -> bool {
    match operator {
        Operator::Append => append_typed(program, operands, ty),
        Operator::Top => top_typed(program, operands, ty),
        _ => table_typed(program, operator, operands, ty),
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

fn amount_kind(amount: Amount) -> Kind {
    match amount {
        Amount::Number => Kind::Number,
        Amount::Ratio => Kind::Ratio,
    }
}

fn has_order(program: &Program, e: usize) -> bool {
    has_kind(program, e, Kind::Number) || has_kind(program, e, Kind::Ratio)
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
        ListOperator::Sum(amount) => {
            is(ty, amount_kind(amount)) && has_kind(program, body, amount_kind(amount))
        }
        ListOperator::Product(amount) => {
            is(ty, amount_kind(amount)) && has_kind(program, body, amount_kind(amount))
        }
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

/// 6.3, for one term: it has the type it is written with.
pub fn is_typed(program: &Program, e: usize) -> bool {
    let node = &program.terms[e];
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
                && fields_typed(program, definitions, *label, &node.ty)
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
    }
}
