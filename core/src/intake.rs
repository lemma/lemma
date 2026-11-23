//! The intake of a request (`CORE.md` 7.2).

use crate::checking::find_argument;
use crate::operators::Kind;
use crate::planning::Plan;
use crate::programs::{Definition, Given, Node, Parameter, Part, Program, Request, Term, Ty};
use crate::rationals::is_exact;
use crate::types::is;

/// Why a request is not accepted (7.2).
#[derive(Clone, Copy)]
pub enum Fault {
    /// There is no part for the root, or a part that no instance has, or one that two have.
    Part(usize),
    /// The part does not have one entry per parameter or per application of its definition.
    Size(usize),
    /// The value is not of the shape of its parameter, or of one that is bound.
    Value(usize, usize),
}

/// What a part of the request is for: the definition of the instance and the application that
/// makes it.
#[derive(Clone, Copy)]
pub struct Owner {
    pub definition: Option<usize>,
    pub application: Option<usize>,
}

pub enum Intake {
    Accepted,
    Rejected(Fault),
}

/// The value has the shape of the type (7.2).
fn has_shape(value: &Given, ty: &Ty) -> bool {
    match value {
        Given::Boolean(_) => is(ty, Kind::Boolean),
        Given::Number(q) => is(ty, Kind::Number) && is_exact(q),
        Given::Ratio(q) => is(ty, Kind::Ratio) && is_exact(q),
    }
}

/// The argument that binds a parameter in the application.
fn bound_in(node: &Node, x: usize) -> bool {
    match &node.term {
        Term::Apply(application) => find_argument(&application.arguments, x).is_some(),
        _ => false,
    }
}

fn is_bound(program: &Program, application: Option<usize>, x: usize) -> bool {
    match application {
        None => false,
        Some(e) => bound_in(&program.terms[e], x),
    }
}

fn value_fits(value: &Option<Given>, parameter: &Parameter, bound: bool) -> bool {
    match value {
        None => true,
        Some(value) => !bound && has_shape(value, &parameter.declared),
    }
}

/// How far checking a request is: the owners of its parts, and the first fault.
struct Checking {
    owners: Vec<Option<Owner>>,
    fault: Option<Fault>,
}

fn check_value(
    program: &Program,
    definition: &Definition,
    part: &Part,
    owner: Owner,
    n: usize,
    x: usize,
) -> Option<Fault> {
    if value_fits(
        &part.values[x],
        &definition.parameters[x],
        is_bound(program, owner.application, x),
    ) {
        None
    } else {
        Some(Fault::Value(n, x))
    }
}

fn check_values(
    program: &Program,
    definition: &Definition,
    part: &Part,
    owner: Owner,
    n: usize,
) -> Option<Fault> {
    let mut fault = None;
    let mut x = 0;
    while x < definition.parameters.len() && fault.is_none() {
        fault = check_value(program, definition, part, owner, n, x);
        x += 1;
    }
    fault
}

fn check_sized(
    program: &Program,
    definition: &Definition,
    part: &Part,
    owner: Owner,
    n: usize,
) -> Option<Fault> {
    if part.values.len() == definition.parameters.len()
        && part.children.len() == definition.applications.len()
    {
        check_values(program, definition, part, owner, n)
    } else {
        Some(Fault::Size(n))
    }
}

/// The values of a part fit its owner.
fn check_part(program: &Program, part: &Part, owner: Owner, n: usize) -> Option<Fault> {
    match owner.definition {
        None => {
            if part.values.is_empty() && part.children.len() == program.applications.len() {
                None
            } else {
                Some(Fault::Size(n))
            }
        }
        Some(d) => check_sized(program, &program.definitions[d], part, owner, n),
    }
}

fn applications_of(program: &Program, owner: Owner, k: usize) -> usize {
    match owner.definition {
        None => program.applications[k],
        Some(d) => program.definitions[d].applications[k],
    }
}

fn owner_of(node: &Node, e: usize) -> Owner {
    match &node.term {
        Term::Apply(application) => Owner {
            definition: Some(application.definition),
            application: Some(e),
        },
        _ => panic!("BUG: an application in a list is not one"),
    }
}

/// The child gets its owner, if it has none.
fn own(mut checking: Checking, n: usize, c: usize, owner: Owner) -> Checking {
    if n < c && c < checking.owners.len() && checking.owners[c].is_none() {
        checking.owners[c] = Some(owner);
    } else {
        checking.fault = Some(Fault::Part(c));
    }
    checking
}

fn own_child(
    program: &Program,
    part: &Part,
    owner: Owner,
    n: usize,
    k: usize,
    checking: Checking,
) -> Checking {
    match part.children[k] {
        None => checking,
        Some(c) => {
            let e = applications_of(program, owner, k);
            own(checking, n, c, owner_of(&program.terms[e], e))
        }
    }
}

fn own_children(
    program: &Program,
    part: &Part,
    owner: Owner,
    n: usize,
    checking: Checking,
) -> Checking {
    let mut all = checking;
    let mut k = 0;
    while k < part.children.len() && all.fault.is_none() {
        all = own_child(program, part, owner, n, k, all);
        k += 1;
    }
    all
}

fn with_fault(mut checking: Checking, fault: Option<Fault>) -> Checking {
    checking.fault = fault;
    checking
}

fn check_owned(
    program: &Program,
    part: &Part,
    owner: Owner,
    n: usize,
    checking: Checking,
) -> Checking {
    let fault = check_part(program, part, owner, n);
    if fault.is_none() {
        own_children(program, part, owner, n, checking)
    } else {
        with_fault(checking, fault)
    }
}

fn check_next(program: &Program, parts: &[Part], n: usize, checking: Checking) -> Checking {
    let owner = checking.owners[n];
    match owner {
        None => with_fault(checking, Some(Fault::Part(n))),
        Some(owner) => check_owned(program, &parts[n], owner, n, checking),
    }
}

fn with_owner(mut owners: Vec<Option<Owner>>, owner: Option<Owner>) -> Vec<Option<Owner>> {
    owners.push(owner);
    owners
}

/// The owners of the first two parts.
fn first_owners(program: &Program) -> Vec<Option<Owner>> {
    let root = Owner {
        definition: None,
        application: None,
    };
    let instance = Owner {
        definition: Some(program.root),
        application: None,
    };
    with_owner(with_owner(Vec::new(), Some(root)), Some(instance))
}

fn no_owners(owners: Vec<Option<Owner>>, count: usize) -> Vec<Option<Owner>> {
    let mut all = owners;
    while all.len() < count {
        all = with_owner(all, None);
    }
    all
}

fn check_parts(program: &Program, parts: &[Part]) -> Checking {
    let mut checking = Checking {
        owners: no_owners(first_owners(program), parts.len()),
        fault: None,
    };
    let mut n = 0;
    while n < parts.len() && checking.fault.is_none() {
        checking = check_next(program, parts, n, checking);
        n += 1;
    }
    checking
}

fn intake_fault(fault: Option<Fault>) -> Intake {
    match fault {
        None => Intake::Accepted,
        Some(fault) => Intake::Rejected(fault),
    }
}

/// Whether the plan accepts the request (7.2).
pub fn intake(plan: &Plan, request: &Request) -> Intake {
    if request.parts.len() < 2 {
        Intake::Rejected(Fault::Part(request.parts.len()))
    } else {
        intake_fault(check_parts(&plan.program, &request.parts).fault)
    }
}
