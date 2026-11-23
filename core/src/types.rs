//! Types (`CORE.md` 4).

use crate::operators::Kind;
use crate::programs::{Base, Ty};

fn is_at(definitions: &[usize], d: usize, i: usize) -> bool {
    definitions[i] == d
}

/// The definition is one of these.
fn is_among(definitions: &[usize], d: usize) -> bool {
    let mut among = false;
    let mut i = 0;
    while i < definitions.len() && !among {
        among = is_at(definitions, d, i);
        i += 1;
    }
    among
}

fn is_member(a: &[usize], b: &[usize], i: usize) -> bool {
    is_among(b, a[i])
}

/// Every definition of the first is one of the second.
fn is_subset(a: &[usize], b: &[usize]) -> bool {
    let mut all = true;
    let mut i = 0;
    while i < a.len() && all {
        all = is_member(a, b, i);
        i += 1;
    }
    all
}

fn instance_fits(definitions: &[usize], base: &Base) -> bool {
    match base {
        Base::Instance(others) => is_subset(definitions, others),
        _ => false,
    }
}

fn base_fits(a: &Base, b: &Base) -> bool {
    match a {
        Base::Boolean => is_kind(b, Kind::Boolean),
        Base::Number => is_kind(b, Kind::Number),
        Base::Ratio => is_kind(b, Kind::Ratio),
        Base::Instance(definitions) => instance_fits(definitions, b),
        Base::Row(d) => row_fits(*d, b),
    }
}

fn row_fits(d: usize, base: &Base) -> bool {
    match base {
        Base::Instance(definitions) => is_among(definitions, d),
        Base::Row(other) => d == *other,
        _ => false,
    }
}

fn list_fits(a: Option<usize>, b: Option<usize>) -> bool {
    match a {
        None => b.is_none(),
        Some(n) => is_at_most(n, b),
    }
}

fn is_at_most(n: usize, length: Option<usize>) -> bool {
    match length {
        None => false,
        Some(m) => n <= m,
    }
}

/// `a ≼ b` (4.2).
pub fn fits(a: &Ty, b: &Ty) -> bool {
    list_fits(a.list, b.list) && base_fits(&a.base, &b.base)
}

/// The type has no row.
pub fn is_rowless(ty: &Ty) -> bool {
    !matches!(&ty.base, Base::Row(_))
}

/// The type, read in another instance, fits (6.3, projection).
pub fn lifted_fits(a: &Ty, b: &Ty) -> bool {
    fits(a, b) && is_rowless(b)
}

/// The elements of the first type, which is of lists, fit the second.
pub fn element_fits(a: &Ty, b: &Ty) -> bool {
    a.list.is_some() && b.list.is_none() && base_fits(&a.base, &b.base)
}

/// The first type is of elements of the second, which is of lists.
pub fn is_item_of(a: &Ty, b: &Ty) -> bool {
    a.list.is_none() && b.list.is_some() && base_fits(&a.base, &b.base)
}

/// Lists of so many of the first type fit the second.
pub fn listed_fits(a: &Ty, n: usize, b: &Ty) -> bool {
    is_at_most(n, b.list) && a.list.is_none() && base_fits(&a.base, &b.base)
}

/// The elements of the first type, which is of lists, fit those of the second.
pub fn elements_fit(a: &Ty, b: &Ty) -> bool {
    a.list.is_some() && b.list.is_some() && base_fits(&a.base, &b.base)
}

/// The greatest length of the lists of a type.
pub fn length(ty: &Ty) -> usize {
    if let Some(n) = ty.list {
        return n;
    }
    0
}

/// The definition whose instances the rows of a list type are.
pub fn row_definition(ty: &Ty) -> Option<usize> {
    match ty.list {
        None => None,
        Some(_) => base_row(&ty.base),
    }
}

fn base_row(base: &Base) -> Option<usize> {
    match base {
        Base::Instance(definitions) => only(definitions),
        Base::Row(d) => Some(*d),
        _ => None,
    }
}

fn only(definitions: &[usize]) -> Option<usize> {
    if definitions.len() == 1 {
        Some(definitions[0])
    } else {
        None
    }
}

/// The kind of the base values of a type, when it has one.
fn base_kind(base: &Base) -> Option<Kind> {
    match base {
        Base::Boolean => Some(Kind::Boolean),
        Base::Number => Some(Kind::Number),
        Base::Ratio => Some(Kind::Ratio),
        Base::Instance(_) => None,
        Base::Row(_) => None,
    }
}

fn same_kind(a: Option<Kind>, b: Kind) -> bool {
    match a {
        None => false,
        Some(a) => crate::operators::same(a, b),
    }
}

fn is_kind(base: &Base, kind: Kind) -> bool {
    same_kind(base_kind(base), kind)
}

/// The kind of a type, when it is a boolean or a scalar.
pub fn kind_of(ty: &Ty) -> Option<Kind> {
    match ty.list {
        None => base_kind(&ty.base),
        Some(_) => None,
    }
}

/// The kind of the elements of a list type, when they are booleans or scalars.
pub fn is_element(ty: &Ty, kind: Kind) -> bool {
    ty.list.is_some() && is_kind(&ty.base, kind)
}

/// The elements of a list type are booleans or scalars.
pub fn has_item_elements(ty: &Ty) -> bool {
    ty.list.is_some() && base_kind(&ty.base).is_some()
}

/// The type is a boolean or a scalar of the kind.
pub fn is(ty: &Ty, kind: Kind) -> bool {
    same_kind(kind_of(ty), kind)
}

/// The type is of instances of the definition alone, or of it and others.
pub fn has_instance(ty: &Ty, definition: usize) -> bool {
    ty.list.is_none() && base_has(&ty.base, definition)
}

fn base_has(base: &Base, definition: usize) -> bool {
    match base {
        Base::Instance(definitions) => is_among(definitions, definition),
        _ => false,
    }
}

/// The type is of instances of some of the definitions.
pub fn is_instance_of(ty: &Ty, definitions: &[usize]) -> bool {
    ty.list.is_none() && base_within(&ty.base, definitions)
}

fn base_within(base: &Base, definitions: &[usize]) -> bool {
    match base {
        Base::Instance(own) => is_subset(own, definitions),
        Base::Row(d) => is_among(definitions, *d),
        _ => false,
    }
}

/// The type is of a row.
pub fn is_row(ty: &Ty) -> bool {
    !is_rowless(ty)
}

/// The type is an instance type.
pub fn is_instance(ty: &Ty) -> bool {
    match &ty.base {
        Base::Instance(_) => ty.list.is_none(),
        _ => false,
    }
}

fn is_below(definitions: &[usize], count: usize, i: usize) -> bool {
    definitions[i] < count
}

fn are_below(definitions: &[usize], count: usize) -> bool {
    let mut all = true;
    let mut i = 0;
    while i < definitions.len() && all {
        all = is_below(definitions, count, i);
        i += 1;
    }
    all
}

/// 4.3: the type names definitions of the program, and rows of the definition only.
pub fn is_well_formed(ty: &Ty, count: usize, definition: Option<usize>) -> bool {
    match &ty.base {
        Base::Instance(definitions) => are_below(definitions, count),
        Base::Row(d) => is_definition(definition, *d),
        _ => true,
    }
}

fn is_definition(definition: Option<usize>, d: usize) -> bool {
    match definition {
        None => false,
        Some(own) => own == d,
    }
}
