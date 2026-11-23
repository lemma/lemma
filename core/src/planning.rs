//! Planning (`CORE.md` 6): the premises, the bound and the plan.

use crate::checking::{
    all_provided, are_labels_distinct, definition_of, has_kind, has_rank_below, has_scope,
    has_type, is_ranked, is_scoped, is_typed, providers_ranked, providers_scoped, providers_typed,
};
use crate::operators::Kind;
use crate::programs::{
    Definition, Implicit, Node, Outlet, Parameter, Predicate, Program, Scope, Term, Ty,
};
use crate::types::is_well_formed;

/// The limits a plan holds for (6.6).
#[derive(Clone, Copy)]
pub struct Limits {
    pub steps: usize,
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
    Accepted(Plan),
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
        && default_scoped(program, parameter.default, scope)
        && is_predicate_scope(program, parameter.scope, d, x)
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

fn parameter_typed(program: &Program, parameters: &[Parameter], x: usize) -> bool {
    let parameter = &parameters[x];
    is_well_formed(&parameter.declared, program.definitions.len())
        && has_type(program, parameter.term, &parameter.declared)
        && default_typed(program, parameter.default, &parameter.declared)
        && predicates_typed(program, &parameter.predicates)
}

fn parameters_typed(program: &Program, parameters: &[Parameter]) -> bool {
    let mut all = true;
    let mut x = 0;
    while x < parameters.len() && all {
        all = parameter_typed(program, parameters, x);
        x += 1;
    }
    all
}

fn outlet_typed(program: &Program, outlets: &[Outlet], i: usize) -> bool {
    is_well_formed(&outlets[i].declared, program.definitions.len())
        && has_type(program, outlets[i].body, &outlets[i].declared)
}

fn outlets_typed(program: &Program, outlets: &[Outlet]) -> bool {
    let mut all = true;
    let mut i = 0;
    while i < outlets.len() && all {
        all = outlet_typed(program, outlets, i);
        i += 1;
    }
    all
}

fn definition_typed(program: &Program, definition: &Definition) -> bool {
    parameters_typed(program, &definition.parameters)
        && outlets_typed(program, &definition.outlets)
        && providers_typed(program, &definition.providers)
}

fn check_definition(program: &Program, d: usize) -> Option<Premise> {
    first(
        definition_scoped(program, d),
        providers_ranked(program, &program.definitions[d].providers),
        definition_typed(program, &program.definitions[d]),
    )
}

fn implicit_typed(program: &Program, implicit: &Implicit) -> bool {
    is_well_formed(&implicit.declared, program.definitions.len())
        && has_type(program, implicit.root, &implicit.declared)
}

fn check_implicit(program: &Program, g: usize) -> Option<Premise> {
    first(
        has_scope(program, program.implicits[g].root, 0),
        has_rank_below(
            program,
            program.implicits[g].root,
            program.implicits[g].rank,
        ),
        implicit_typed(program, &program.implicits[g]),
    )
}

fn is_root_scope(scope: Scope) -> bool {
    matches!(scope, Scope::Root)
}

fn no_arguments() -> Vec<crate::programs::Argument> {
    Vec::new()
}

fn root_scoped(program: &Program) -> bool {
    !program.scopes.is_empty()
        && is_root_scope(program.scopes[0])
        && program.root < program.definitions.len()
        && applications_listed(program, &program.applications, None)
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
    check_implicits(
        program,
        check_definitions(program, check_terms(program, none)),
    )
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
fn plus(a: Option<usize>, b: Option<usize>) -> Option<usize> {
    match a {
        None => None,
        Some(a) => match b {
            None => None,
            Some(b) => a.checked_add(b),
        },
    }
}

fn times(a: Option<usize>, b: usize) -> Option<usize> {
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

/// The greatest number of instances of every definition.
fn count_instances(program: &Program) -> Vec<Option<usize>> {
    let root = with_instances(
        no_instances(program.definitions.len()),
        program.root,
        Some(1),
    );
    let mut all = count_applications(program, &program.applications, Some(1), root);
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

/// The greatest number of frames of a scope.
fn frames_of(instances: &[Option<usize>], scope: Scope) -> Option<usize> {
    match definition_of(scope) {
        None => Some(1),
        Some(d) => instances_of(instances, d),
    }
}

fn scope_bound(
    program: &Program,
    layout: &Layout,
    instances: &[Option<usize>],
    scope: usize,
) -> Option<usize> {
    times(
        frames_of(instances, program.scopes[scope]),
        layout.sizes[scope],
    )
}

/// 6.6: the bound, when it is not too large for a number.
fn bound(program: &Program, layout: &Layout) -> Option<usize> {
    let instances = count_instances(program);
    let mut all = Some(0);
    let mut scope = 0;
    while scope < program.scopes.len() {
        all = plus(all, scope_bound(program, layout, &instances, scope));
        scope += 1;
    }
    all
}

// The plan

/// The greatest number of terms, of scopes, of definitions, of implicits, and of the parts of a
/// term or a definition (6.6).
pub const SIZE: usize = 1_048_576;

fn is_term_sized(terms: &[Node], e: usize) -> bool {
    match &terms[e].term {
        Term::Primitive(_, operands) => operands.len() <= SIZE,
        Term::Junction(_, operands) => operands.len() <= SIZE,
        Term::Choose(_, branches) => branches.len() <= SIZE,
        _ => true,
    }
}

fn are_terms_sized(terms: &[Node]) -> bool {
    let mut all = true;
    let mut e = 0;
    while e < terms.len() && all {
        all = is_term_sized(terms, e);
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
        Planned::Accepted(Plan {
            program,
            limits,
            layout,
            bound,
        })
    } else {
        rejected(Premise::Steps)
    }
}

/// The plan of a program that satisfies the premises.
fn plan_checked(program: Program, limits: Limits) -> Planned {
    let layout = lay_out(&program);
    match bound(&program, &layout) {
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
