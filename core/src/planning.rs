//! Planning (`CORE.md` 6): the premises, the bound and the plan.

use crate::programs::{Program, Request};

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

/// The plan of a program, or every rejection (6.6).
pub fn plan(program: Program, limits: Limits) -> Planned {
    todo!()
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

/// Whether the plan accepts the request (7.2).
pub fn intake(plan: &Plan, request: &Request) -> Intake {
    todo!()
}
