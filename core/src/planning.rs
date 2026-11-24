//! Planning (`CORE.md` 6): the premises, the bound and the plan.

use crate::checking::{
    all_provided, are_labels_distinct, definition_of, has_kind, has_rank_below, has_scope,
    has_type, is_applied, is_ranked, is_scoped, is_typed, owner_spells, providers_ranked,
    providers_scoped, providers_typed, variable_count, within,
};
use crate::operators::Kind;
use crate::passes::passed;
use crate::programs::{
    Declarer, Definition, Implicit, Node, Outlet, Owned, Parameter, Path, Predicate, Program,
    Scale, Scope, Term, Ty, Unit,
};
use crate::rationals::{is_exact, is_negative, is_zero, Rational};
use crate::types::{
    base_measure, fits, has_index, is_free, is_rowless, is_well_formed, length, row_definition,
};

/// The limits a plan holds for (6.6).
#[derive(Clone, Copy)]
pub struct Limits {
    pub steps: usize,
    /// The greatest number of rows and of elements of lists of a request, together.
    pub rows: usize,
    /// The greatest number of segments of a change-point query.
    pub segments: usize,
}

/// Where the places of a frame are among its slots: the number of terms of every scope, and the
/// position of every term in its scope.
pub struct Layout {
    pub sizes: Vec<usize>,
    pub positions: Vec<usize>,
}

/// A program accepted under its limits, with the bound on its steps (6.6).
pub struct Plan {
    pub program: Program,
    pub limits: Limits,
    pub layout: Layout,
    pub bound: usize,
}

/// Where a premise does not hold.
#[derive(Clone, Copy)]
pub enum Site {
    Term(usize),
    Definition(usize),
    Implicit(usize),
    Family(usize),
    Program,
}

/// A premise of section 6 that does not hold.
#[derive(Clone, Copy)]
pub enum Premise {
    /// A name or an index is not in scope (6.1).
    Scope,
    /// Something is read that does not have a lower rank (6.2).
    Rank,
    /// The type does not hold (6.3, 6.4).
    Type,
    /// The program is larger than a program can be (6.6).
    Size,
    /// The bound is above the step limit (6.6).
    Steps,
}

#[derive(Clone, Copy)]
pub struct Rejection {
    pub site: Site,
    pub premise: Premise,
}

pub enum Planned {
    Accepted(Box<Plan>),
    Rejected(Vec<Rejection>),
}

/// The first premise that does not hold.
fn first(scoped: bool, ranked: bool, typed: bool) -> Option<Premise> {
    if !scoped {
        Some(Premise::Scope)
    } else if !ranked {
        Some(Premise::Rank)
    } else if !typed {
        Some(Premise::Type)
    } else {
        None
    }
}

fn check_term(program: &Program, e: usize) -> Option<Premise> {
    first(
        is_scoped(program, e),
        is_ranked(program, e),
        is_typed(program, e),
    )
}

// Definitions (5.1, 6.4)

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

fn default_scoped(program: &Program, default: Option<usize>, scope: usize) -> bool {
    match default {
        None => true,
        Some(e) => has_scope(program, e, scope),
    }
}

fn predicate_scoped(program: &Program, predicates: &[Predicate], scope: usize, i: usize) -> bool {
    has_scope(program, predicates[i].condition, scope) && predicates[i].message < program.messages
}

fn predicates_scoped(program: &Program, predicates: &[Predicate], scope: usize) -> bool {
    let mut all = true;
    let mut i = 0;
    while i < predicates.len() && all {
        all = predicate_scoped(program, predicates, scope, i);
        i += 1;
    }
    all
}

fn parameter_scoped(program: &Program, scope: usize, d: usize, x: usize) -> bool {
    let parameter = &program.definitions[d].parameters[x];
    is_own(program, parameter.term, scope, x)
        && is_given(program, parameter.given, scope, x)
        && default_scoped(program, parameter.default, scope)
        && is_predicate_scope(program, parameter.scope, d, x)
        && variable_count(program, parameter.scope) == 1
        && predicates_scoped(program, &parameter.predicates, parameter.scope)
}

fn parameters_scoped(program: &Program, scope: usize, d: usize) -> bool {
    let mut all = true;
    let mut x = 0;
    while x < program.definitions[d].parameters.len() && all {
        all = parameter_scoped(program, scope, d, x);
        x += 1;
    }
    all
}

fn outlet_scoped(program: &Program, outlets: &[Outlet], scope: usize, i: usize) -> bool {
    has_scope(program, outlets[i].body, scope)
}

fn outlets_scoped(program: &Program, outlets: &[Outlet], scope: usize) -> bool {
    let mut all = true;
    let mut i = 0;
    while i < outlets.len() && all {
        all = outlet_scoped(program, outlets, scope, i);
        i += 1;
    }
    all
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
    let mut all = true;
    let mut i = 0;
    while i < applications.len() && all {
        all = application_listed(program, applications, d, i);
        i += 1;
    }
    all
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
    let mut all = true;
    let mut i = 0;
    while i < predicates.len() && all {
        all = predicate_typed(program, predicates, i);
        i += 1;
    }
    all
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
    let mut all = true;
    let mut x = 0;
    while x < parameters.len() && all {
        all = parameter_typed(program, scope, parameters, x);
        x += 1;
    }
    all
}

fn outlet_typed(program: &Program, scope: usize, outlets: &[Outlet], i: usize) -> bool {
    is_well_formed(&outlets[i].declared, within(program, scope))
        && has_type(program, outlets[i].body, &outlets[i].declared)
}

fn outlets_typed(program: &Program, scope: usize, outlets: &[Outlet]) -> bool {
    let mut all = true;
    let mut i = 0;
    while i < outlets.len() && all {
        all = outlet_typed(program, scope, outlets, i);
        i += 1;
    }
    all
}

fn definition_typed(program: &Program, d: usize) -> bool {
    let definition = &program.definitions[d];
    parameters_typed(program, definition.scope, &definition.parameters)
        && outlets_typed(program, definition.scope, &definition.outlets)
        && providers_typed(program, &definition.providers)
}

/// What the predicates of a parameter bind is below its value rank.
fn parameter_ranked(program: &Program, parameters: &[Parameter], x: usize) -> bool {
    let parameter = &parameters[x];
    variable_count(program, parameter.scope) == 1
        && parameter.rank <= program.variables[parameter.scope][0].rank
}

fn parameters_ranked(program: &Program, parameters: &[Parameter]) -> bool {
    let mut all = true;
    let mut x = 0;
    while x < parameters.len() && all {
        all = parameter_ranked(program, parameters, x);
        x += 1;
    }
    all
}

fn definition_ranked(program: &Program, definition: &Definition) -> bool {
    parameters_ranked(program, &definition.parameters)
        && providers_ranked(program, &definition.providers)
}

fn check_definition(program: &Program, d: usize) -> Option<Premise> {
    first(
        definition_scoped(program, d),
        definition_ranked(program, &program.definitions[d]),
        definition_typed(program, d),
    )
}

fn implicit_typed(program: &Program, implicit: &Implicit) -> bool {
    is_free(&implicit.declared)
        && is_well_formed(&implicit.declared, within(program, 0))
        && has_type(program, implicit.root, &implicit.declared)
}

fn check_implicit(program: &Program, g: usize) -> Option<Premise> {
    first(
        has_scope(program, program.implicits[g].root, 0)
            && is_applied(
                program,
                program.implicits[g].root,
                program.implicits[g].applied,
            ),
        has_rank_below(
            program,
            program.implicits[g].root,
            program.implicits[g].rank,
        ),
        implicit_typed(program, &program.implicits[g]),
    )
}

// Families (6.4)

fn literal_typed(scale: &Rational) -> bool {
    is_exact(scale) && !is_negative(scale) && !is_zero(scale)
}

/// Every declarer before this one is lower.
fn declarer_scoped(program: &Program, declarers: &[Declarer], i: usize) -> bool {
    declarers[i].definition < program.definitions.len()
        && has_scope(
            program,
            declarers[i].term,
            program.definitions[declarers[i].definition].scope,
        )
        && (i == 0 || declarers[i - 1].definition < declarers[i].definition)
}

fn declarers_scoped(program: &Program, declarers: &[Declarer]) -> bool {
    let mut all = true;
    let mut i = 0;
    while i < declarers.len() && all {
        all = declarer_scoped(program, declarers, i);
        i += 1;
    }
    all
}

fn unit_scoped(program: &Program, units: &[Unit], u: usize) -> bool {
    match &units[u].scale {
        Scale::Literal(_) => true,
        Scale::Dynamic(declarers) => !declarers.is_empty() && declarers_scoped(program, declarers),
    }
}

fn units_scoped(program: &Program, units: &[Unit]) -> bool {
    let mut all = true;
    let mut u = 0;
    while u < units.len() && all {
        all = unit_scoped(program, units, u);
        u += 1;
    }
    all
}

fn declarer_ranked(program: &Program, declarers: &[Declarer], rank: usize, i: usize) -> bool {
    has_rank_below(program, declarers[i].term, rank)
}

fn declarers_ranked(program: &Program, declarers: &[Declarer], rank: usize) -> bool {
    let mut all = true;
    let mut i = 0;
    while i < declarers.len() && all {
        all = declarer_ranked(program, declarers, rank, i);
        i += 1;
    }
    all
}

fn unit_ranked(program: &Program, units: &[Unit], u: usize) -> bool {
    match &units[u].scale {
        Scale::Literal(_) => true,
        Scale::Dynamic(declarers) => declarers_ranked(program, declarers, units[u].rank),
    }
}

fn units_ranked(program: &Program, units: &[Unit]) -> bool {
    let mut all = true;
    let mut u = 0;
    while u < units.len() && all {
        all = unit_ranked(program, units, u);
        u += 1;
    }
    all
}

fn declarer_typed(program: &Program, declarers: &[Declarer], i: usize) -> bool {
    has_kind(program, declarers[i].term, Kind::Number)
}

fn declarers_typed(program: &Program, declarers: &[Declarer]) -> bool {
    let mut all = true;
    let mut i = 0;
    while i < declarers.len() && all {
        all = declarer_typed(program, declarers, i);
        i += 1;
    }
    all
}

fn unit_typed(program: &Program, units: &[Unit], u: usize) -> bool {
    match &units[u].scale {
        Scale::Literal(scale) => literal_typed(scale),
        Scale::Dynamic(declarers) => declarers_typed(program, declarers),
    }
}

fn units_typed(program: &Program, units: &[Unit]) -> bool {
    let mut all = true;
    let mut u = 0;
    while u < units.len() && all {
        all = unit_typed(program, units, u);
        u += 1;
    }
    all
}

fn check_family(program: &Program, f: usize) -> Option<Premise> {
    first(
        units_scoped(program, &program.families[f].units),
        units_ranked(program, &program.families[f].units),
        units_typed(program, &program.families[f].units),
    )
}

fn check_families(program: &Program, rejections: Vec<Rejection>) -> Vec<Rejection> {
    let mut all = rejections;
    let mut f = 0;
    while f < program.families.len() {
        all = with_premise(all, Site::Family(f), check_family(program, f));
        f += 1;
    }
    all
}

fn is_root_scope(scope: Scope) -> bool {
    matches!(scope, Scope::Root)
}

fn no_arguments() -> Vec<crate::programs::Argument> {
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
    let mut all = true;
    let mut s = 0;
    while s < program.scopes.len() && all {
        all = scope_owned(program, s);
        s += 1;
    }
    all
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

fn check_root(program: &Program) -> Option<Premise> {
    first(root_scoped(program), true, root_typed(program))
}

fn with_premise(
    mut rejections: Vec<Rejection>,
    site: Site,
    premise: Option<Premise>,
) -> Vec<Rejection> {
    match premise {
        None => {}
        Some(premise) => rejections.push(Rejection { site, premise }),
    }
    rejections
}

fn check_terms(program: &Program, rejections: Vec<Rejection>) -> Vec<Rejection> {
    let mut all = rejections;
    let mut e = 0;
    while e < program.terms.len() {
        all = with_premise(all, Site::Term(e), check_term(program, e));
        e += 1;
    }
    all
}

fn check_definitions(program: &Program, rejections: Vec<Rejection>) -> Vec<Rejection> {
    let mut all = rejections;
    let mut d = 0;
    while d < program.definitions.len() {
        all = with_premise(all, Site::Definition(d), check_definition(program, d));
        d += 1;
    }
    all
}

fn check_implicits(program: &Program, rejections: Vec<Rejection>) -> Vec<Rejection> {
    let mut all = rejections;
    let mut g = 0;
    while g < program.implicits.len() {
        all = with_premise(all, Site::Implicit(g), check_implicit(program, g));
        g += 1;
    }
    all
}

fn check(program: &Program) -> Vec<Rejection> {
    let none = with_premise(Vec::new(), Site::Program, check_root(program));
    let definitions = check_definitions(program, check_terms(program, none));
    check_families(program, check_implicits(program, definitions))
}

// The layout and the bound (6.6)

fn zeros(count: usize) -> Vec<usize> {
    let mut all = Vec::new();
    let mut i = 0;
    while i < count {
        all.push(0);
        i += 1;
    }
    all
}

fn no_layout(program: &Program) -> Layout {
    Layout {
        sizes: zeros(program.scopes.len()),
        positions: Vec::new(),
    }
}

/// The next term has the next position in its scope.
fn place_term(program: &Program, mut layout: Layout, e: usize) -> Layout {
    let scope = program.terms[e].scope;
    let position = layout.sizes[scope];
    layout.positions.push(position);
    layout.sizes[scope] = position + 1;
    layout
}

fn lay_out(program: &Program) -> Layout {
    let mut layout = no_layout(program);
    let mut e = 0;
    while e < program.terms.len() {
        layout = place_term(program, layout, e);
        e += 1;
    }
    layout
}

/// A number, when it is not too large for one.
pub fn plus(a: Option<usize>, b: Option<usize>) -> Option<usize> {
    match a {
        None => None,
        Some(a) => match b {
            None => None,
            Some(b) => a.checked_add(b),
        },
    }
}

pub fn times(a: Option<usize>, b: usize) -> Option<usize> {
    if b == 0 {
        Some(0)
    } else {
        match a {
            None => None,
            Some(a) => a.checked_mul(b),
        }
    }
}

fn no_instances(count: usize) -> Vec<Option<usize>> {
    let mut all = Vec::new();
    let mut i = 0;
    while i < count {
        all.push(Some(0));
        i += 1;
    }
    all
}

fn with_instances(
    mut instances: Vec<Option<usize>>,
    d: usize,
    more: Option<usize>,
) -> Vec<Option<usize>> {
    let sum = plus(instances[d], more);
    instances[d] = sum;
    instances
}

/// The definition an application term is of.
fn callee(node: &Node) -> usize {
    match &node.term {
        Term::Apply(application) => application.definition,
        _ => panic!("BUG: an application in a list is not one"),
    }
}

/// Every application of the list makes as many instances as its frames.
fn count_applications(
    program: &Program,
    applications: &[usize],
    frames: Option<usize>,
    instances: Vec<Option<usize>>,
) -> Vec<Option<usize>> {
    let mut all = instances;
    let mut i = 0;
    while i < applications.len() {
        all = with_instances(all, callee(&program.terms[applications[i]]), frames);
        i += 1;
    }
    all
}

fn count_definition(
    program: &Program,
    instances: Vec<Option<usize>>,
    d: usize,
) -> Vec<Option<usize>> {
    let frames = instances[d];
    count_applications(
        program,
        &program.definitions[d].applications,
        frames,
        instances,
    )
}

fn is_row_parameter(parameters: &[Parameter], d: usize, x: usize) -> bool {
    is_row_definition(row_definition(&parameters[x].declared), d)
}

fn is_row_definition(definition: Option<usize>, d: usize) -> bool {
    match definition {
        None => false,
        Some(other) => other == d,
    }
}

/// Some parameter of the list has rows of the definition.
fn has_rows_in(parameters: &[Parameter], d: usize) -> bool {
    let mut any = false;
    let mut x = 0;
    while x < parameters.len() && !any {
        any = is_row_parameter(parameters, d, x);
        x += 1;
    }
    any
}

fn has_rows_of(program: &Program, d: usize, c: usize) -> bool {
    has_rows_in(&program.definitions[c].parameters, d)
}

/// Some parameter of the program has rows of the definition.
fn has_rows(program: &Program, d: usize) -> bool {
    let mut any = false;
    let mut c = 0;
    while c < program.definitions.len() && !any {
        any = has_rows_of(program, d, c);
        c += 1;
    }
    any
}

fn rows_of(program: &Program, rows: usize, d: usize) -> usize {
    if has_rows(program, d) {
        rows
    } else {
        0
    }
}

/// The instances that are rows of the request.
fn count_rows(program: &Program, rows: usize, instances: Vec<Option<usize>>) -> Vec<Option<usize>> {
    let mut all = instances;
    let mut d = 0;
    while d < program.definitions.len() {
        all = with_instances(all, d, Some(rows_of(program, rows, d)));
        d += 1;
    }
    all
}

/// The greatest number of instances of every definition.
fn count_instances(program: &Program, rows: usize) -> Vec<Option<usize>> {
    let root = with_instances(
        no_instances(program.definitions.len()),
        program.root,
        Some(1),
    );
    let with_rows = count_rows(program, rows, root);
    let mut all = count_applications(program, &program.applications, Some(1), with_rows);
    let mut d = program.definitions.len();
    while d > 0 {
        d -= 1;
        all = count_definition(program, all, d);
    }
    all
}

/// The greatest number of instances of a definition. One that is not of the program has none.
fn instances_of(instances: &[Option<usize>], d: usize) -> Option<usize> {
    if d < instances.len() {
        instances[d]
    } else {
        Some(0)
    }
}

/// The frames of the body of a list operator.
fn body_frames(program: &Program, frames: &[Option<usize>], e: usize) -> Option<usize> {
    times(
        instances_of(frames, program.terms[e].scope),
        list_length(program, &program.terms[e]),
    )
}

/// The greatest length of the list of a list operator.
fn list_length(program: &Program, node: &Node) -> usize {
    match &node.term {
        Term::Each(each) => length(&program.terms[each.list].ty),
        _ => panic!("BUG: a body is not of a list operator"),
    }
}

/// The greatest number of frames of a scope.
fn frames_of(
    program: &Program,
    instances: &[Option<usize>],
    frames: &[Option<usize>],
    scope: Scope,
) -> Option<usize> {
    match scope {
        Scope::Root => Some(1),
        Scope::Definition(d) => instances_of(instances, d),
        Scope::Provider(d) => instances_of(instances, d),
        Scope::Predicate(d, _) => instances_of(instances, d),
        Scope::Body(e, _) => body_frames(program, frames, e),
    }
}

fn with_frames(mut frames: Vec<Option<usize>>, more: Option<usize>) -> Vec<Option<usize>> {
    frames.push(more);
    frames
}

/// The greatest number of frames of every scope, before the passes.
fn count_frames(program: &Program, instances: &[Option<usize>]) -> Vec<Option<usize>> {
    let mut all = Vec::new();
    let mut scope = 0;
    while scope < program.scopes.len() {
        let more = frames_of(program, instances, &all, program.scopes[scope]);
        all = with_frames(all, more);
        scope += 1;
    }
    all
}

fn scope_bound(layout: &Layout, frames: &[Option<usize>], scope: usize) -> Option<usize> {
    times(frames[scope], layout.sizes[scope] + 1)
}

/// 6.6: the bound, when it is not too large for a number.
fn bound(program: &Program, rows: usize, layout: &Layout) -> Option<usize> {
    let instances = count_instances(program, rows);
    let frames = passed(program, rows, count_frames(program, &instances));
    let mut all = Some(0);
    let mut scope = 0;
    while scope < frames.len() {
        all = plus(all, scope_bound(layout, &frames, scope));
        scope += 1;
    }
    all
}

// The plan

/// The greatest number of terms, of scopes, of definitions, of implicits, and of the parts of a
/// term or a definition (6.6).
pub const SIZE: usize = 1_048_576;

fn is_type_sized(ty: &Ty) -> bool {
    match base_measure(&ty.base) {
        None => length(ty) <= SIZE,
        Some(m) => length(ty) <= SIZE && m.units.len() <= SIZE,
    }
}

fn is_term_sized(terms: &[Node], e: usize) -> bool {
    match &terms[e].term {
        Term::Sized(_, operands, _) => operands.len() <= SIZE,
        Term::Primitive(_, operands) => operands.len() <= SIZE,
        Term::Junction(_, operands) => operands.len() <= SIZE,
        Term::Choose(_, branches) => branches.len() <= SIZE,
        Term::List(elements) => elements.len() <= SIZE,
        _ => true,
    }
}

fn is_node_sized(terms: &[Node], e: usize) -> bool {
    is_term_sized(terms, e) && is_type_sized(&terms[e].ty)
}

fn are_terms_sized(terms: &[Node]) -> bool {
    let mut all = true;
    let mut e = 0;
    while e < terms.len() && all {
        all = is_node_sized(terms, e);
        e += 1;
    }
    all
}

fn is_parameter_sized(parameters: &[Parameter], x: usize) -> bool {
    parameters[x].predicates.len() <= SIZE
}

fn are_parameters_sized(parameters: &[Parameter]) -> bool {
    let mut all = true;
    let mut x = 0;
    while x < parameters.len() && all {
        all = is_parameter_sized(parameters, x);
        x += 1;
    }
    all
}

fn is_definition_sized(definitions: &[Definition], d: usize) -> bool {
    definitions[d].parameters.len() <= SIZE
        && definitions[d].outlets.len() <= SIZE
        && are_parameters_sized(&definitions[d].parameters)
}

fn are_definitions_sized(definitions: &[Definition]) -> bool {
    let mut all = true;
    let mut d = 0;
    while d < definitions.len() && all {
        all = is_definition_sized(definitions, d);
        d += 1;
    }
    all
}

fn is_sized(program: &Program) -> bool {
    program.terms.len() <= SIZE
        && program.scopes.len() <= SIZE
        && program.definitions.len() <= SIZE
        && program.implicits.len() <= SIZE
        && program.families.len() <= SIZE
        && are_terms_sized(&program.terms)
        && are_definitions_sized(&program.definitions)
}

fn rejected(premise: Premise) -> Planned {
    Planned::Rejected(with_premise(Vec::new(), Site::Program, Some(premise)))
}

/// The greatest step limit (6.6).
pub const STEPS: usize = 1_073_741_823;

fn accept(program: Program, limits: Limits, layout: Layout, bound: usize) -> Planned {
    if bound <= limits.steps && bound <= STEPS {
        Planned::Accepted(Box::new(Plan {
            program,
            limits,
            layout,
            bound,
        }))
    } else {
        rejected(Premise::Steps)
    }
}

/// The plan of a program that satisfies the premises.
fn plan_checked(program: Program, limits: Limits) -> Planned {
    let layout = lay_out(&program);
    match bound(&program, limits.rows, &layout) {
        None => rejected(Premise::Steps),
        Some(bound) => accept(program, limits, layout, bound),
    }
}

fn plan_sized(program: Program, limits: Limits) -> Planned {
    let rejections = check(&program);
    if rejections.is_empty() {
        plan_checked(program, limits)
    } else {
        Planned::Rejected(rejections)
    }
}

/// The plan of a program, or every rejection (6.6).
pub fn plan(program: Program, limits: Limits) -> Planned {
    if is_sized(&program) {
        plan_sized(program, limits)
    } else {
        rejected(Premise::Size)
    }
}
