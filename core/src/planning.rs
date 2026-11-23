//! Planning (`CORE.md` 6): the premises, the bound and the plan.

use crate::programs::{Branch, Given, Operator, Outlet, Parameter, Program, Request, Term, Ty};

/// The limits a plan holds for (6.6).
#[derive(Clone, Copy)]
pub struct Limits {
    pub steps: usize,
}

/// A program accepted under its limits, with the bound on its steps (6.6).
pub struct Plan {
    pub program: Program,
    pub limits: Limits,
    pub bound: usize,
}

/// Where a premise does not hold.
#[derive(Clone, Copy)]
pub enum Site {
    Term(usize),
    Outlet(usize),
    Program,
}

/// A premise of section 6 that does not hold.
#[derive(Clone, Copy)]
pub enum Premise {
    /// A part of the term is not a term before it (6.1).
    Part,
    /// The parameter is not one of the definition (6.1).
    Parameter,
    /// The message is not one of the program (6.1).
    Message,
    /// No row of the operator table takes the operands (6.3, primitive).
    Operands,
    /// The body is not a term (6.1), or does not have the declared type (6.4).
    Declared,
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

/// The type of a term, as far as it is determined.
#[derive(Clone, Copy)]
pub enum Found {
    /// The term, or a part of it, is rejected.
    Rejected,
    /// Every type (6.3, veto).
    Any,
    Ty(Ty),
}

/// The term has the type.
fn has(found: Found, ty: Ty) -> bool {
    match found {
        Found::Rejected => false,
        Found::Any => true,
        Found::Ty(t) => match (t, ty) {
            (Ty::Boolean, Ty::Boolean) => true,
        },
    }
}

/// The type of terms that need one type (4.2).
fn common(a: Found, b: Found) -> Found {
    match a {
        Found::Rejected => Found::Rejected,
        Found::Any => b,
        Found::Ty(t) => match b {
            Found::Rejected => Found::Rejected,
            Found::Any => Found::Ty(t),
            Found::Ty(_) => Found::Ty(t),
        },
    }
}

/// How the parts of a term stand.
#[derive(Clone, Copy)]
enum Parts {
    Typed,
    Rejected,
    OutOfScope,
}

fn part(found: &[Found], e: usize, before: Parts) -> Parts {
    match before {
        Parts::OutOfScope => Parts::OutOfScope,
        Parts::Rejected => {
            if e < found.len() {
                Parts::Rejected
            } else {
                Parts::OutOfScope
            }
        }
        Parts::Typed => {
            if e < found.len() {
                match found[e] {
                    Found::Rejected => Parts::Rejected,
                    Found::Any => Parts::Typed,
                    Found::Ty(_) => Parts::Typed,
                }
            } else {
                Parts::OutOfScope
            }
        }
    }
}

fn operand_parts(found: &[Found], operands: &[usize]) -> Parts {
    let mut parts = Parts::Typed;
    let mut i = 0;
    while i < operands.len() {
        parts = part(found, operands[i], parts);
        i += 1;
    }
    parts
}

fn branch_parts(found: &[Found], branches: &[Branch], default: usize) -> Parts {
    let mut parts = Parts::Typed;
    let mut i = 0;
    while i < branches.len() {
        let b = branches[i];
        parts = part(found, b.condition, parts);
        parts = part(found, b.body, parts);
        i += 1;
    }
    part(found, default, parts)
}

/// The typing of one term: its type, or the premise that does not hold, if one is to be
/// reported.
enum Typing {
    Found(Found),
    Fails(Premise),
}

/// 6.3, primitive, with the operator table (8.2).
fn type_primitive(found: &[Found], operator: Operator, operands: &[usize]) -> Typing {
    match operand_parts(found, operands) {
        Parts::OutOfScope => Typing::Fails(Premise::Part),
        Parts::Rejected => Typing::Found(Found::Rejected),
        Parts::Typed => match operator {
            Operator::Not => {
                if operands.len() == 1 && has(found[operands[0]], Ty::Boolean) {
                    Typing::Found(Found::Ty(Ty::Boolean))
                } else {
                    Typing::Fails(Premise::Operands)
                }
            }
        },
    }
}

fn common_body(found: &[Found], branches: &[Branch], default: usize) -> Found {
    let mut all = found[default];
    let mut i = 0;
    while i < branches.len() {
        all = common(all, found[branches[i].body]);
        i += 1;
    }
    all
}

/// 6.3, choice.
fn type_choose(found: &[Found], default: usize, branches: &[Branch]) -> Typing {
    match branch_parts(found, branches, default) {
        Parts::OutOfScope => Typing::Fails(Premise::Part),
        Parts::Rejected => Typing::Found(Found::Rejected),
        Parts::Typed => Typing::Found(common_body(found, branches, default)),
    }
}

/// 6.3, for one term whose parts come before it.
fn type_term(parameters: &[Parameter], messages: usize, found: &[Found], term: &Term) -> Typing {
    match term {
        Term::Boolean(_) => Typing::Found(Found::Ty(Ty::Boolean)),
        Term::Parameter(x) => {
            if *x < parameters.len() {
                Typing::Found(Found::Ty(parameters[*x].declared))
            } else {
                Typing::Fails(Premise::Parameter)
            }
        }
        Term::Primitive(operator, operands) => type_primitive(found, *operator, operands),
        Term::Choose(default, branches) => type_choose(found, *default, branches),
        Term::Veto(_, m) => {
            if *m < messages {
                Typing::Found(Found::Any)
            } else {
                Typing::Fails(Premise::Message)
            }
        }
    }
}

/// What is found of a program so far.
struct Checked {
    found: Vec<Found>,
    rejections: Vec<Rejection>,
}

fn check_term(program: &Program, e: usize, mut checked: Checked) -> Checked {
    match type_term(
        &program.parameters,
        program.messages,
        &checked.found,
        &program.terms[e],
    ) {
        Typing::Found(f) => checked.found.push(f),
        Typing::Fails(premise) => {
            checked.found.push(Found::Rejected);
            checked.rejections.push(Rejection {
                site: Site::Term(e),
                premise,
            });
        }
    }
    checked
}

fn check_terms(program: &Program) -> Checked {
    let mut checked = Checked {
        found: Vec::new(),
        rejections: Vec::new(),
    };
    let mut e = 0;
    while e < program.terms.len() {
        checked = check_term(program, e, checked);
        e += 1;
    }
    checked
}

/// 6.4, rule 3, for one result. A result whose body is rejected is not reported.
fn outlet_holds(found: &[Found], outlet: &Outlet) -> bool {
    if outlet.body < found.len() {
        let body = found[outlet.body];
        match body {
            Found::Rejected => true,
            Found::Any => true,
            Found::Ty(_) => has(body, outlet.declared),
        }
    } else {
        false
    }
}

fn check_outlet(program: &Program, i: usize, mut checked: Checked) -> Checked {
    let holds = outlet_holds(&checked.found, &program.outlets[i]);
    if !holds {
        checked.rejections.push(Rejection {
            site: Site::Outlet(i),
            premise: Premise::Declared,
        });
    }
    checked
}

fn check_outlets(program: &Program, mut checked: Checked) -> Checked {
    let mut i = 0;
    while i < program.outlets.len() {
        checked = check_outlet(program, i, checked);
        i += 1;
    }
    checked
}

/// The greatest number of terms, of parameters or of results of a program, and of operands or
/// of branches of a term (6.6).
pub const SIZE: usize = 1_048_576;

fn is_term_sized(term: &Term) -> bool {
    match term {
        Term::Boolean(_) => true,
        Term::Parameter(_) => true,
        Term::Primitive(_, operands) => operands.len() <= SIZE,
        Term::Choose(_, branches) => branches.len() <= SIZE,
        Term::Veto(_, _) => true,
    }
}

fn are_terms_sized(terms: &[Term]) -> bool {
    let mut sized = true;
    let mut e = 0;
    while e < terms.len() && sized {
        sized = is_term_sized(&terms[e]);
        e += 1;
    }
    sized
}

fn is_sized(program: &Program) -> bool {
    program.terms.len() <= SIZE
        && program.parameters.len() <= SIZE
        && program.outlets.len() <= SIZE
        && are_terms_sized(&program.terms)
}

/// Every rejection of a program that is not too large.
fn rejections(program: &Program, bound: usize, limits: Limits) -> Vec<Rejection> {
    let checked = check_outlets(program, check_terms(program));
    let mut rejections = checked.rejections;
    if bound > limits.steps {
        rejections.push(Rejection {
            site: Site::Program,
            premise: Premise::Steps,
        });
    }
    rejections
}

fn with_rejection(mut rejections: Vec<Rejection>, rejection: Rejection) -> Vec<Rejection> {
    rejections.push(rejection);
    rejections
}

fn too_large() -> Vec<Rejection> {
    with_rejection(
        Vec::new(),
        Rejection {
            site: Site::Program,
            premise: Premise::Size,
        },
    )
}

/// The plan of a program, or every rejection (6.6).
pub fn plan(program: Program, limits: Limits) -> Planned {
    let bound = program.terms.len();
    let rejected = if is_sized(&program) {
        rejections(&program, bound, limits)
    } else {
        too_large()
    };
    if rejected.is_empty() {
        Planned::Accepted(Plan {
            program,
            limits,
            bound,
        })
    } else {
        Planned::Rejected(rejected)
    }
}

/// Why a request is not accepted (7.2).
#[derive(Clone, Copy)]
pub enum Fault {
    /// The request does not have one entry per parameter of the root definition.
    Parameters,
    /// The value does not have the shape of its parameter.
    Shape(usize),
}

pub enum Intake {
    Accepted,
    Rejected(Vec<Fault>),
}

/// The value has the shape of the type (7.2).
fn has_shape(value: Given, ty: Ty) -> bool {
    match (value, ty) {
        (Given::Boolean(_), Ty::Boolean) => true,
    }
}

fn check_given(
    parameters: &[Parameter],
    request: &Request,
    x: usize,
    mut faults: Vec<Fault>,
) -> Vec<Fault> {
    match request.values[x] {
        None => {}
        Some(value) => {
            if !has_shape(value, parameters[x].declared) {
                faults = with_fault(faults, Fault::Shape(x));
            }
        }
    }
    faults
}

fn check_shapes(parameters: &[Parameter], request: &Request) -> Vec<Fault> {
    let mut faults = Vec::new();
    let mut x = 0;
    while x < parameters.len() {
        faults = check_given(parameters, request, x, faults);
        x += 1;
    }
    faults
}

fn with_fault(mut faults: Vec<Fault>, fault: Fault) -> Vec<Fault> {
    faults.push(fault);
    faults
}

/// Whether the plan accepts the request (7.2).
pub fn intake(plan: &Plan, request: &Request) -> Intake {
    let parameters = &plan.program.parameters;
    let faults = if request.values.len() == parameters.len() {
        check_shapes(parameters, request)
    } else {
        with_fault(Vec::new(), Fault::Parameters)
    };
    if faults.is_empty() {
        Intake::Accepted
    } else {
        Intake::Rejected(faults)
    }
}
