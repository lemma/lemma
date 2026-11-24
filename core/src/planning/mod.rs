//! Planning (`CORE.md` 6): from a program to its plan.

pub(crate) mod bound;
pub(crate) mod definitions;
pub(crate) mod families;
pub(crate) mod layout;
pub(crate) mod operands;
pub(crate) mod operators;
pub(crate) mod passes;
pub(crate) mod paths;
pub mod ranking;
pub(crate) mod ranks;
pub mod rejections;
pub(crate) mod scopes;
pub(crate) mod sizes;
pub(crate) mod typing;

use crate::ir::program::Program;
use crate::planning::bound::bound;
use crate::planning::definitions::{check_definition, check_implicit, check_root};
use crate::planning::families::check_family;
use crate::planning::layout::{lay_out, Layout};
use crate::planning::ranking::Ranking;
use crate::planning::ranks::is_ranked;
use crate::planning::rejections::{first, with_premise, Premise, Rejection, Site};
use crate::planning::scopes::is_scoped;
use crate::planning::sizes::is_sized;
use crate::planning::typing::is_typed;

/// The limits a plan holds for (6.6).
#[derive(Clone, Copy)]
pub struct Limits {
    pub steps: usize,
    /// The greatest number of rows and of elements of lists of a request, together.
    pub rows: usize,
    /// The greatest number of segments of a change-point query.
    pub segments: usize,
}

/// A program accepted under its limits, with the bound on its steps (6.6).
pub struct Plan {
    pub(crate) program: Program,
    pub(crate) limits: Limits,
    pub(crate) layout: Layout,
    pub(crate) bound: usize,
}

impl Plan {
    pub fn program(&self) -> &Program {
        &self.program
    }
}

pub enum Planned {
    Accepted(Box<Plan>),
    Rejected(Vec<Rejection>),
}

fn check_term(program: &Program, ranking: &Ranking, e: usize) -> Option<Premise> {
    first(
        is_scoped(program, e),
        is_ranked(program, ranking, e),
        is_typed(program, e),
    )
}

fn check_families(
    program: &Program,
    ranking: &Ranking,
    rejections: Vec<Rejection>,
) -> Vec<Rejection> {
    let mut all = rejections;
    let mut f = 0;
    while f < program.families.len() {
        all = with_premise(all, Site::Family(f), check_family(program, ranking, f));
        f += 1;
    }
    all
}

fn check_terms(program: &Program, ranking: &Ranking, rejections: Vec<Rejection>) -> Vec<Rejection> {
    let mut all = rejections;
    let mut e = 0;
    while e < program.terms.len() {
        all = with_premise(all, Site::Term(e), check_term(program, ranking, e));
        e += 1;
    }
    all
}

fn check_definitions(
    program: &Program,
    ranking: &Ranking,
    rejections: Vec<Rejection>,
) -> Vec<Rejection> {
    let mut all = rejections;
    let mut d = 0;
    while d < program.definitions.len() {
        all = with_premise(
            all,
            Site::Definition(d),
            check_definition(program, ranking, d),
        );
        d += 1;
    }
    all
}

fn check_implicits(
    program: &Program,
    ranking: &Ranking,
    rejections: Vec<Rejection>,
) -> Vec<Rejection> {
    let mut all = rejections;
    let mut g = 0;
    while g < program.implicits.len() {
        all = with_premise(all, Site::Implicit(g), check_implicit(program, ranking, g));
        g += 1;
    }
    all
}

fn check(program: &Program, ranking: &Ranking) -> Vec<Rejection> {
    let none = with_premise(Vec::new(), Site::Program, check_root(program));
    let terms = check_terms(program, ranking, none);
    let definitions = check_definitions(program, ranking, terms);
    let implicits = check_implicits(program, ranking, definitions);
    check_families(program, ranking, implicits)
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

fn plan_sized(program: Program, ranking: &Ranking, limits: Limits) -> Planned {
    let rejections = check(&program, ranking);
    if rejections.is_empty() {
        plan_checked(program, limits)
    } else {
        Planned::Rejected(rejections)
    }
}

/// The plan of a program with its ranking, or every rejection (6.6).
pub fn plan(program: Program, ranking: &Ranking, limits: Limits) -> Planned {
    if is_sized(&program) {
        plan_sized(program, ranking, limits)
    } else {
        rejected(Premise::Size)
    }
}
