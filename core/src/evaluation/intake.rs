//! The intake of a request (`CORE.md` 7.2).

use crate::evaluation::request::{Given, GivenEnd, GivenItem, Part, Request};
use crate::ir::program::{
    Base, Definition, EndType, MeasureType, Node, Parameter, Program, Term, Ty,
};
use crate::ir::queries::find_argument;
use crate::ir::types::{
    base_ends, end_measure, has_item_base, has_item_elements, is_among, is_by, is_end_kind,
    is_kind, is_literal_unit, is_text, length, own_measure, row_definition, Kind,
};
use crate::math::calendar::{is_valid_date, is_valid_time};
use crate::math::loops::all;
use crate::math::rationals::is_exact;
use crate::math::vectors::pushed;
use crate::planning::Plan;

/// Why a request is not accepted (7.2).
#[derive(Clone, Copy)]
pub enum Fault {
    /// There is no part for the root, or a part that no instance has, or one that two have.
    Part(usize),
    /// The part does not have one entry per parameter or per application of its definition.
    Size(usize),
    /// The parameter is bound, or a request can give it no values.
    Key(usize, usize),
    /// There are more rows and elements of lists than the limit.
    Rows,
    /// The instant is no date.
    Instant,
}

/// What a part of the request is for: the definition of the instance and the application that
/// makes it.
#[derive(Clone, Copy)]
pub struct Owner {
    pub definition: Option<usize>,
    pub application: Option<usize>,
}

/// A request with the plan that accepts it (7.2), from which an answer is made. Every value in it has
/// the shape of its parameter, or is marked as invalid. The parts of the rows of a list that is marked
/// are still there, and no instance has them. Only intake makes one.
pub struct Accepted<'a> {
    pub(crate) plan: &'a Plan,
    pub(crate) request: Request,
}

pub enum Intake<'a> {
    Accepted(Accepted<'a>),
    Rejected(Fault),
}

/// The unit is one that a request value of the type may be in.
fn is_given_unit(program: &Program, m: &MeasureType, unit: usize) -> bool {
    is_among(&m.units, unit)
        && m.family < program.families.len()
        && (is_by(&m.owned) || is_literal_unit(&program.families[m.family], unit))
}

fn magnitude_has_shape(program: &Program, unit: usize, measure: Option<&MeasureType>) -> bool {
    match measure {
        None => false,
        Some(m) => is_given_unit(program, m, unit),
    }
}

fn end_has_shape(program: &Program, value: &GivenEnd, end: &EndType) -> bool {
    match value {
        GivenEnd::Number(q) => is_end_kind(end, Kind::Number) && is_exact(q),
        GivenEnd::Ratio(q) => is_end_kind(end, Kind::Ratio) && is_exact(q),
        GivenEnd::Date(d) => is_end_kind(end, Kind::Date) && is_valid_date(d.date),
        GivenEnd::Time(t) => is_end_kind(end, Kind::Time) && is_valid_time(t.time),
        GivenEnd::Magnitude(q, unit) => {
            is_exact(q) && magnitude_has_shape(program, *unit, end_measure(end))
        }
    }
}

fn range_has_shape(program: &Program, a: &GivenEnd, b: &GivenEnd, base: &Base) -> bool {
    match base_ends(base) {
        None => false,
        Some(end) => end_has_shape(program, a, end) && end_has_shape(program, b, end),
    }
}

/// The value has the shape of a type, but for its lists.
fn base_has_shape(program: &Program, value: &GivenItem, base: &Base) -> bool {
    match value {
        GivenItem::Boolean(_) => is_kind(base, Kind::Boolean),
        GivenItem::Number(q) => is_kind(base, Kind::Number) && is_exact(q),
        GivenItem::Ratio(q) => is_kind(base, Kind::Ratio) && is_exact(q),
        GivenItem::Text(text) => is_kind(base, Kind::Text) && is_text(text),
        GivenItem::Date(d) => is_kind(base, Kind::Date) && is_valid_date(d.date),
        GivenItem::Time(t) => is_kind(base, Kind::Time) && is_valid_time(t.time),
        GivenItem::Magnitude(q, unit) => {
            is_exact(q) && magnitude_has_shape(program, *unit, own_measure(base))
        }
        GivenItem::Range(a, b) => range_has_shape(program, a, b, base),
    }
}

fn item_has_shape(program: &Program, value: &GivenItem, ty: &Ty) -> bool {
    ty.list.is_none() && base_has_shape(program, value, &ty.base)
}

fn element_has_shape(program: &Program, values: &[GivenItem], ty: &Ty, i: usize) -> bool {
    base_has_shape(program, &values[i], &ty.base)
}

fn elements_have_shape(program: &Program, values: &[GivenItem], ty: &Ty) -> bool {
    all(values.len(), |i| element_has_shape(program, values, ty, i))
}

/// The value has the shape of the type (7.2).
fn has_shape(program: &Program, value: &Given, ty: &Ty) -> bool {
    match value {
        Given::Item(item) => item_has_shape(program, item, ty),
        Given::List(items) => {
            has_item_elements(ty)
                && items.len() <= length(ty)
                && elements_have_shape(program, items, ty)
        }
        Given::Rows(rows) => row_definition(ty).is_some() && rows.len() <= length(ty),
        Given::Invalid(_) => false,
    }
}

/// A request can give values of the type (7.2).
fn can_give(ty: &Ty) -> bool {
    has_item_base(ty) || row_definition(ty).is_some()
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

fn key_fits(value: &Option<Given>, parameter: &Parameter, bound: bool) -> bool {
    match value {
        None => true,
        Some(_) => !bound && can_give(&parameter.declared),
    }
}

/// How far checking a request is: the owners of its parts, the number of rows and elements of
/// lists, and the first fault.
struct Checking {
    owners: Vec<Option<Owner>>,
    rows: usize,
    fault: Option<Fault>,
}

fn check_key(
    program: &Program,
    definition: &Definition,
    part: &Part,
    owner: Owner,
    n: usize,
    x: usize,
) -> Option<Fault> {
    if key_fits(
        &part.values[x],
        &definition.parameters[x],
        is_bound(program, owner.application, x),
    ) {
        None
    } else {
        Some(Fault::Key(n, x))
    }
}

fn check_keys(
    program: &Program,
    definition: &Definition,
    part: &Part,
    owner: Owner,
    n: usize,
) -> Option<Fault> {
    let mut fault = None;
    let mut x = 0;
    while x < definition.parameters.len() && fault.is_none() {
        fault = check_key(program, definition, part, owner, n, x);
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
        check_keys(program, definition, part, owner, n)
    } else {
        Some(Fault::Size(n))
    }
}

/// The keys of a part fit its owner.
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

/// The row gets its owner, if it has none, and there are not too many.
fn own_row(
    limit: usize,
    n: usize,
    row: usize,
    definition: usize,
    mut checking: Checking,
) -> Checking {
    if checking.rows < limit {
        checking.rows += 1;
        let owner = Owner {
            definition: Some(definition),
            application: None,
        };
        own(checking, n, row, owner)
    } else {
        with_fault(checking, Some(Fault::Rows))
    }
}

/// A row of a parameter that has no rows is part of no instance.
fn own_row_of(
    limit: usize,
    n: usize,
    rows: &[usize],
    definition: Option<usize>,
    j: usize,
    checking: Checking,
) -> Checking {
    match definition {
        None => with_fault(checking, Some(Fault::Part(rows[j]))),
        Some(d) => own_row(limit, n, rows[j], d, checking),
    }
}

fn own_rows(
    limit: usize,
    n: usize,
    rows: &[usize],
    definition: Option<usize>,
    checking: Checking,
) -> Checking {
    let mut all = checking;
    let mut j = 0;
    while j < rows.len() && all.fault.is_none() {
        all = own_row_of(limit, n, rows, definition, j, all);
        j += 1;
    }
    all
}

/// The elements of a list are counted, when there are not too many.
fn count_elements(limit: usize, count: usize, mut checking: Checking) -> Checking {
    if count <= limit - checking.rows {
        checking.rows += count;
        checking
    } else {
        with_fault(checking, Some(Fault::Rows))
    }
}

fn own_value(
    limit: usize,
    part: &Part,
    definition: &Definition,
    n: usize,
    x: usize,
    checking: Checking,
) -> Checking {
    match &part.values[x] {
        Some(Given::Rows(rows)) => own_rows(
            limit,
            n,
            rows,
            row_definition(&definition.parameters[x].declared),
            checking,
        ),
        Some(Given::List(items)) => count_elements(limit, items.len(), checking),
        Some(Given::Invalid(count)) => count_elements(limit, *count, checking),
        _ => checking,
    }
}

fn own_values(
    limit: usize,
    part: &Part,
    definition: &Definition,
    n: usize,
    checking: Checking,
) -> Checking {
    let mut all = checking;
    let mut x = 0;
    while x < part.values.len() && all.fault.is_none() {
        all = own_value(limit, part, definition, n, x, all);
        x += 1;
    }
    all
}

/// The rows of a part get their owners, and the elements of its lists are counted.
fn own_part(
    program: &Program,
    limit: usize,
    part: &Part,
    owner: Owner,
    n: usize,
    checking: Checking,
) -> Checking {
    match owner.definition {
        None => checking,
        Some(d) => own_values(limit, part, &program.definitions[d], n, checking),
    }
}

fn with_fault(mut checking: Checking, fault: Option<Fault>) -> Checking {
    checking.fault = fault;
    checking
}

fn check_owned(
    program: &Program,
    limit: usize,
    part: &Part,
    owner: Owner,
    n: usize,
    checking: Checking,
) -> Checking {
    let fault = check_part(program, part, owner, n);
    if fault.is_none() {
        let checking = own_children(program, part, owner, n, checking);
        own_part(program, limit, part, owner, n, checking)
    } else {
        with_fault(checking, fault)
    }
}

fn check_next(
    program: &Program,
    limit: usize,
    parts: &[Part],
    n: usize,
    checking: Checking,
) -> Checking {
    let owner = checking.owners[n];
    match owner {
        None => with_fault(checking, Some(Fault::Part(n))),
        Some(owner) => check_owned(program, limit, &parts[n], owner, n, checking),
    }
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
    pushed(pushed(Vec::new(), Some(root)), Some(instance))
}

fn no_owners(owners: Vec<Option<Owner>>, count: usize) -> Vec<Option<Owner>> {
    let mut all = owners;
    while all.len() < count {
        all = pushed(all, None);
    }
    all
}

fn check_parts(program: &Program, limit: usize, parts: &[Part]) -> Checking {
    let mut checking = Checking {
        owners: no_owners(first_owners(program), parts.len()),
        rows: 0,
        fault: None,
    };
    let mut n = 0;
    while n < parts.len() && checking.fault.is_none() {
        checking = check_next(program, limit, parts, n, checking);
        n += 1;
    }
    checking
}

// Marks

fn value_has_shape(program: &Program, value: &Option<Given>, parameter: &Parameter) -> bool {
    match value {
        None => true,
        Some(value) => has_shape(program, value, &parameter.declared),
    }
}

fn with_invalid(mut parts: Vec<Part>, n: usize, x: usize) -> Vec<Part> {
    parts[n].values[x] = Some(Given::Invalid(0));
    parts
}

/// A value that has not the shape of its parameter is marked as invalid.
fn mark_value(
    program: &Program,
    parameter: &Parameter,
    parts: Vec<Part>,
    n: usize,
    x: usize,
) -> Vec<Part> {
    if value_has_shape(program, &parts[n].values[x], parameter) {
        parts
    } else {
        with_invalid(parts, n, x)
    }
}

fn mark_values(
    program: &Program,
    definition: &Definition,
    parts: Vec<Part>,
    n: usize,
) -> Vec<Part> {
    let mut all = parts;
    let mut x = 0;
    while x < definition.parameters.len() {
        all = mark_value(program, &definition.parameters[x], all, n, x);
        x += 1;
    }
    all
}

fn mark_part(program: &Program, owner: Owner, parts: Vec<Part>, n: usize) -> Vec<Part> {
    match owner.definition {
        None => parts,
        Some(d) => mark_values(program, &program.definitions[d], parts, n),
    }
}

fn mark_owned(
    program: &Program,
    owners: &[Option<Owner>],
    parts: Vec<Part>,
    n: usize,
) -> Vec<Part> {
    let owner = owners[n];
    match owner {
        None => panic!("BUG: a part that is accepted has no owner"),
        Some(owner) => mark_part(program, owner, parts, n),
    }
}

/// The parts of a request that is accepted, with marks.
fn mark_parts(program: &Program, owners: &[Option<Owner>], parts: Vec<Part>) -> Vec<Part> {
    let mut all = parts;
    let mut n = 0;
    while n < owners.len() {
        all = mark_owned(program, owners, all, n);
        n += 1;
    }
    all
}

fn accept<'a>(plan: &'a Plan, request: Request, owners: &[Option<Owner>]) -> Accepted<'a> {
    Accepted {
        plan,
        request: Request {
            instant: request.instant,
            parts: mark_parts(&plan.program, owners, request.parts),
        },
    }
}

fn intake_checked<'a>(
    plan: &'a Plan,
    request: Request,
    fault: Option<Fault>,
    owners: &[Option<Owner>],
) -> Intake<'a> {
    match fault {
        None => Intake::Accepted(accept(plan, request, owners)),
        Some(fault) => Intake::Rejected(fault),
    }
}

/// Whether the plan accepts the request (7.2): by its keys and its rows, and by no other value.
pub fn intake(plan: &Plan, request: Request) -> Intake<'_> {
    if request.parts.len() < 2 {
        Intake::Rejected(Fault::Part(request.parts.len()))
    } else if !is_valid_date(request.instant) {
        Intake::Rejected(Fault::Instant)
    } else {
        let checking = check_parts(&plan.program, plan.limits.rows, &request.parts);
        intake_checked(plan, request, checking.fault, &checking.owners)
    }
}
