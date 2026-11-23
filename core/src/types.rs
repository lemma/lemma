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
    }
}

/// `a ≼ b` (4.2).
pub fn fits(a: &Ty, b: &Ty) -> bool {
    a.lists == b.lists && base_fits(&a.base, &b.base)
}

/// The kind of the base values of a type, when it has one.
fn base_kind(base: &Base) -> Option<Kind> {
    match base {
        Base::Boolean => Some(Kind::Boolean),
        Base::Number => Some(Kind::Number),
        Base::Ratio => Some(Kind::Ratio),
        Base::Instance(_) => None,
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
    if ty.lists == 0 {
        base_kind(&ty.base)
    } else {
        None
    }
}

/// The type is a boolean or a scalar of the kind.
pub fn is(ty: &Ty, kind: Kind) -> bool {
    same_kind(kind_of(ty), kind)
}

/// The type is of instances of the definition alone, or of it and others.
pub fn has_instance(ty: &Ty, definition: usize) -> bool {
    ty.lists == 0 && base_has(&ty.base, definition)
}

fn base_has(base: &Base, definition: usize) -> bool {
    match base {
        Base::Instance(definitions) => is_among(definitions, definition),
        _ => false,
    }
}

/// The type is of instances of some of the definitions.
pub fn is_instance_of(ty: &Ty, definitions: &[usize]) -> bool {
    ty.lists == 0 && base_within(&ty.base, definitions)
}

fn base_within(base: &Base, definitions: &[usize]) -> bool {
    match base {
        Base::Instance(own) => is_subset(own, definitions),
        _ => false,
    }
}

/// The type is an instance type.
pub fn is_instance(ty: &Ty) -> bool {
    match &ty.base {
        Base::Instance(_) => ty.lists == 0,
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

/// 4.3: the type names definitions of the program.
pub fn is_well_formed(ty: &Ty, count: usize) -> bool {
    match &ty.base {
        Base::Instance(definitions) => are_below(definitions, count),
        _ => true,
    }
}
