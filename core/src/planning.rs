//! Planning (`CORE.md` 6): the premises, the bound and the plan.

use crate::operators::{row, same};
use crate::programs::{Branch, Given, Operator, Outlet, Parameter, Program, Request, Term, Ty};
use crate::rationals::is_exact;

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
    /// The literal is not a number in lowest terms within the limit (8.2).
    Literal,
    /// No row of the operator table takes the operands (6.3, primitive).
    Operands,
    /// An operand is not boolean (6.3, junctions).
    Junction,
    /// A condition is not boolean (6.3, choice).
    Condition,
    /// The bodies have no common type (6.3, choice).
    Common,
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

/// What is found of a term: its type, or none when the term or a part of it is rejected.
type Found = Option<Ty>;

/// The term has the type.
fn has(found: Found, ty: Ty) -> bool {
    match found {
        None => false,
        Some(t) => same(t, ty),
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
                let f = found[e];
                match f {
                    None => Parts::Rejected,
                    Some(_) => Parts::Typed,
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

/// The typing of one term: what is found, or the premise that does not hold, if one is to be
/// reported.
enum Typing {
    Found(Found),
    Fails(Premise),
}

fn typed(ty: Ty) -> Typing {
    Typing::Found(Some(ty))
}

fn typed_when(holds: bool, ty: Ty, premise: Premise) -> Typing {
    if holds {
        typed(ty)
    } else {
        Typing::Fails(premise)
    }
}

fn with_type(mut types: Vec<Ty>, found: Found) -> Vec<Ty> {
    match found {
        Some(ty) => types.push(ty),
        None => panic!("BUG: a part of a typed term has no type"),
    }
    types
}

/// The types of the operands of a term whose parts are typed.
fn operand_types(found: &[Found], operands: &[usize]) -> Vec<Ty> {
    let mut types = Vec::new();
    let mut i = 0;
    while i < operands.len() {
        types = with_type(types, found[operands[i]]);
        i += 1;
    }
    types
}

fn type_row(operator: Operator, types: &[Ty]) -> Typing {
    match row(operator, types) {
        Some(ty) => typed(ty),
        None => Typing::Fails(Premise::Operands),
    }
}

/// 6.3, primitive, with the operator table (8.2).
fn type_primitive(found: &[Found], operator: Operator, operands: &[usize]) -> Typing {
    match operand_parts(found, operands) {
        Parts::OutOfScope => Typing::Fails(Premise::Part),
        Parts::Rejected => Typing::Found(None),
        Parts::Typed => type_row(operator, &operand_types(found, operands)),
    }
}

/// Every operand has the type.
fn all_have(found: &[Found], operands: &[usize], ty: Ty) -> bool {
    let mut all = true;
    let mut i = 0;
    while i < operands.len() && all {
        all = has(found[operands[i]], ty);
        i += 1;
    }
    all
}

/// 6.3, junctions.
fn type_junction(found: &[Found], operands: &[usize]) -> Typing {
    match operand_parts(found, operands) {
        Parts::OutOfScope => Typing::Fails(Premise::Part),
        Parts::Rejected => Typing::Found(None),
        Parts::Typed => typed_when(
            all_have(found, operands, Ty::Boolean),
            Ty::Boolean,
            Premise::Junction,
        ),
    }
}

fn conditions_have(found: &[Found], branches: &[Branch], ty: Ty) -> bool {
    let mut all = true;
    let mut i = 0;
    while i < branches.len() && all {
        all = has(found[branches[i].condition], ty);
        i += 1;
    }
    all
}

fn bodies_have(found: &[Found], branches: &[Branch], ty: Ty) -> bool {
    let mut all = true;
    let mut i = 0;
    while i < branches.len() && all {
        all = has(found[branches[i].body], ty);
        i += 1;
    }
    all
}

fn type_bodies(found: &[Found], default: usize, branches: &[Branch]) -> Typing {
    let body = found[default];
    match body {
        None => panic!("BUG: a part of a typed term has no type"),
        Some(ty) => typed_when(bodies_have(found, branches, ty), ty, Premise::Common),
    }
}

/// 6.3, choice.
fn type_choose(found: &[Found], default: usize, branches: &[Branch]) -> Typing {
    match branch_parts(found, branches, default) {
        Parts::OutOfScope => Typing::Fails(Premise::Part),
        Parts::Rejected => Typing::Found(None),
        Parts::Typed => {
            if conditions_have(found, branches, Ty::Boolean) {
                type_bodies(found, default, branches)
            } else {
                Typing::Fails(Premise::Condition)
            }
        }
    }
}

/// 6.3, veto probe.
fn type_probe(found: &[Found], e: usize) -> Typing {
    match part(found, e, Parts::Typed) {
        Parts::OutOfScope => Typing::Fails(Premise::Part),
        Parts::Rejected => Typing::Found(None),
        Parts::Typed => typed(Ty::Boolean),
    }
}

fn type_parameter(parameters: &[Parameter], x: usize) -> Typing {
    if x < parameters.len() {
        typed(parameters[x].declared)
    } else {
        Typing::Fails(Premise::Parameter)
    }
}

/// 6.3, for one term whose parts come before it.
fn type_term(parameters: &[Parameter], messages: usize, found: &[Found], term: &Term) -> Typing {
    match term {
        Term::Boolean(_) => typed(Ty::Boolean),
        Term::Number(q) => typed_when(is_exact(q), Ty::Number, Premise::Literal),
        Term::Ratio(q) => typed_when(is_exact(q), Ty::Ratio, Premise::Literal),
        Term::Parameter(x) => type_parameter(parameters, *x),
        Term::Primitive(operator, operands) => type_primitive(found, *operator, operands),
        Term::Junction(_, operands) => type_junction(found, operands),
        Term::Choose(default, branches) => type_choose(found, *default, branches),
        Term::Veto(_, m, ty) => typed_when(*m < messages, *ty, Premise::Message),
        Term::Probe(e) => type_probe(found, *e),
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
            checked.found.push(None);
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
            None => true,
            Some(_) => has(body, outlet.declared),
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
        Term::Number(_) => true,
        Term::Ratio(_) => true,
        Term::Parameter(_) => true,
        Term::Primitive(_, operands) => operands.len() <= SIZE,
        Term::Junction(_, operands) => operands.len() <= SIZE,
        Term::Choose(_, branches) => branches.len() <= SIZE,
        Term::Probe(_) => true,
        Term::Veto(_, _, _) => true,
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
fn has_shape(value: &Given, ty: Ty) -> bool {
    match value {
        Given::Boolean(_) => same(ty, Ty::Boolean),
        Given::Number(q) => same(ty, Ty::Number) && is_exact(q),
        Given::Ratio(q) => same(ty, Ty::Ratio) && is_exact(q),
    }
}

fn check_given(
    parameters: &[Parameter],
    request: &Request,
    x: usize,
    mut faults: Vec<Fault>,
) -> Vec<Fault> {
    match &request.values[x] {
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
