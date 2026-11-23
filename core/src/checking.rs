//! The premises of terms (`CORE.md` 6.1 to 6.3), for one term.

use crate::operators::{row, Kind};
use crate::programs::{
    Application, Argument, Branch, Definition, Node, Parameter, Predicate, Program, Provider,
    Scope, Term, Ty,
};
use crate::rationals::is_exact;
use crate::types::{fits, has_instance, is, is_instance, is_instance_of, kind_of};

/// The term has the scope.
pub fn has_scope(program: &Program, e: usize, scope: usize) -> bool {
    e < program.terms.len() && program.terms[e].scope == scope
}

/// The term has a lower rank.
pub fn has_rank_below(program: &Program, e: usize, rank: usize) -> bool {
    e < program.terms.len() && program.terms[e].rank < rank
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

/// The type of a field fits.
fn field_fits(definition: &Definition, l: usize, ty: &Ty) -> bool {
    if l < definition.parameters.len() {
        fits(&definition.parameters[l].declared, ty)
    } else {
        fits(
            &definition.outlets[l - definition.parameters.len()].declared,
            ty,
        )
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

fn binder_scoped(program: &Program, scope: Scope) -> bool {
    match scope {
        Scope::Predicate(d, x) => {
            d < program.definitions.len() && x < program.definitions[d].parameters.len()
        }
        _ => false,
    }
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

/// 6.2: the definitions that a term of a scope may apply are below this one. The name is one of
/// its scope.
fn application_scoped(
    program: &Program,
    e: usize,
    scope: Scope,
    application: &Application,
) -> bool {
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
        Term::Binder => binder_scoped(program, program.scopes[node.scope]),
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
    }
}

/// 6.1, for one term.
pub fn is_scoped(program: &Program, e: usize) -> bool {
    program.terms[e].scope < program.scopes.len() && term_scoped(program, e, &program.terms[e])
}

// Ranks (6.2)

fn operand_ranked(program: &Program, operands: &[usize], rank: usize, i: usize) -> bool {
    has_rank_below(program, operands[i], rank)
}

fn operands_ranked(program: &Program, operands: &[usize], rank: usize) -> bool {
    let mut all = true;
    let mut i = 0;
    while i < operands.len() && all {
        all = operand_ranked(program, operands, rank, i);
        i += 1;
    }
    all
}

fn branch_ranked(program: &Program, branches: &[Branch], rank: usize, i: usize) -> bool {
    has_rank_below(program, branches[i].condition, rank)
        && has_rank_below(program, branches[i].body, rank)
}

fn branches_ranked(program: &Program, branches: &[Branch], rank: usize) -> bool {
    let mut all = true;
    let mut i = 0;
    while i < branches.len() && all {
        all = branch_ranked(program, branches, rank, i);
        i += 1;
    }
    all
}

fn predicate_ranked(program: &Program, predicates: &[Predicate], rank: usize, i: usize) -> bool {
    has_rank_below(program, predicates[i].condition, rank)
}

fn predicates_ranked(program: &Program, predicates: &[Predicate], rank: usize) -> bool {
    let mut all = true;
    let mut i = 0;
    while i < predicates.len() && all {
        all = predicate_ranked(program, predicates, rank, i);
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

fn parameter_ranked(program: &Program, parameter: &Parameter, rank: usize) -> bool {
    default_ranked(program, parameter.default, rank)
        && predicates_ranked(program, &parameter.predicates, rank)
}

fn own_ranked(program: &Program, scope: Scope, x: usize, rank: usize) -> bool {
    match scope {
        Scope::Definition(d) => {
            parameter_at(program, scope, x)
                && parameter_ranked(program, &program.definitions[d].parameters[x], rank)
        }
        _ => false,
    }
}

fn read_ranked(program: &Program, scope: usize, l: usize, rank: usize) -> bool {
    match valid_definition(program, scope) {
        None => false,
        Some(d) => {
            l < field_count(&program.definitions[d])
                && has_rank_below(program, field_term(&program.definitions[d], l), rank)
        }
    }
}

fn label_ranked(program: &Program, definition: &Definition, label: usize, rank: usize) -> bool {
    match find_field(definition, label) {
        None => false,
        Some(l) => has_rank_below(program, field_term(definition, l), rank),
    }
}

fn field_ranked(
    program: &Program,
    definitions: &[usize],
    label: usize,
    rank: usize,
    i: usize,
) -> bool {
    definitions[i] < program.definitions.len()
        && label_ranked(program, &program.definitions[definitions[i]], label, rank)
}

fn fields_ranked(program: &Program, definitions: &[usize], label: usize, rank: usize) -> bool {
    let mut all = true;
    let mut i = 0;
    while i < definitions.len() && all {
        all = field_ranked(program, definitions, label, rank, i);
        i += 1;
    }
    all
}

fn has_rank_below_term(program: &Program, e: usize, other: usize) -> bool {
    other < program.terms.len() && has_rank_below(program, e, program.terms[other].rank)
}

fn argument_ranked(
    program: &Program,
    callee: &Definition,
    arguments: &[Argument],
    i: usize,
) -> bool {
    arguments[i].parameter < callee.parameters.len()
        && has_rank_below_term(
            program,
            arguments[i].term,
            callee.parameters[arguments[i].parameter].term,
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

/// 6.2, for one term: what it reads has a lower rank.
pub fn is_ranked(program: &Program, e: usize) -> bool {
    let node = &program.terms[e];
    match &node.term {
        Term::Boolean(_) => true,
        Term::Number(_) => true,
        Term::Ratio(_) => true,
        Term::Parameter(x) => own_ranked(program, scope_at(program, node.scope), *x, node.rank),
        Term::Read(l) => read_ranked(program, node.scope, *l, node.rank),
        Term::Binder => true,
        Term::Implicit(g) => implicit_ranked(program, *g, node.rank),
        Term::Project(a, label, definitions) => {
            has_rank_below(program, *a, node.rank)
                && fields_ranked(program, definitions, *label, node.rank)
        }
        Term::Apply(application) => apply_ranked(program, application),
        Term::Primitive(_, operands) => operands_ranked(program, operands, node.rank),
        Term::Junction(_, operands) => operands_ranked(program, operands, node.rank),
        Term::Choose(default, branches) => {
            has_rank_below(program, *default, node.rank)
                && branches_ranked(program, branches, node.rank)
        }
        Term::Veto(_, _) => true,
        Term::Probe(a) => has_rank_below(program, *a, node.rank),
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
            l < field_count(&program.definitions[d]) && field_fits(&program.definitions[d], l, ty)
        }
    }
}

fn binder_typed(program: &Program, scope: Scope, ty: &Ty) -> bool {
    match scope {
        Scope::Predicate(d, x) => {
            binder_scoped(program, scope)
                && fits(&program.definitions[d].parameters[x].declared, ty)
        }
        _ => false,
    }
}

fn implicit_typed(program: &Program, g: usize, ty: &Ty) -> bool {
    g < program.implicits.len() && fits(&program.implicits[g].declared, ty)
}

fn label_typed(definition: &Definition, label: usize, ty: &Ty) -> bool {
    match find_field(definition, label) {
        None => false,
        Some(l) => field_fits(definition, l, ty),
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

fn unary_typed(program: &Program, operator: crate::programs::Operator, a: usize, ty: &Ty) -> bool {
    match operand_kind(program, a) {
        None => false,
        Some(a) => row_gives(row(operator, &[a]), ty),
    }
}

fn binary_typed(
    program: &Program,
    operator: crate::programs::Operator,
    a: usize,
    b: usize,
    ty: &Ty,
) -> bool {
    match operand_kind(program, a) {
        None => false,
        Some(a) => match operand_kind(program, b) {
            None => false,
            Some(b) => row_gives(row(operator, &[a, b]), ty),
        },
    }
}

/// 6.3, primitive, with the operator table (8.2).
fn primitive_typed(
    program: &Program,
    operator: crate::programs::Operator,
    operands: &[usize],
    ty: &Ty,
) -> bool {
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

/// 6.3, for one term: it has the type it is written with.
pub fn is_typed(program: &Program, e: usize) -> bool {
    let node = &program.terms[e];
    match &node.term {
        Term::Boolean(_) => is(&node.ty, Kind::Boolean),
        Term::Number(q) => is(&node.ty, Kind::Number) && is_exact(q),
        Term::Ratio(q) => is(&node.ty, Kind::Ratio) && is_exact(q),
        Term::Parameter(x) => own_typed(program, scope_at(program, node.scope), *x, &node.ty),
        Term::Read(l) => read_typed(program, node.scope, *l, &node.ty),
        Term::Binder => binder_typed(program, scope_at(program, node.scope), &node.ty),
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
    }
}
