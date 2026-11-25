//! Types (`CORE.md` 4).

use crate::ir::program::{
    Base, Declarer, EndType, Family, FamilyKind, IndexType, KeyKind, KeyPart, MeasureType, Owned,
    Path, Root, Scale, Ty, Unit,
};
use crate::math::loops::{all, any, find_first};

/// 3.1: a Unicode code point that a text can have.
fn is_code_point(point: u32) -> bool {
    point < 0xD800 || (point > 0xDFFF && point < 0x11_0000)
}

fn is_code_point_at(text: &[u32], i: usize) -> bool {
    is_code_point(text[i])
}

/// 3.1: the elements of a text are code points.
pub fn is_text(text: &[u32]) -> bool {
    all(text.len(), |i| is_code_point_at(text, i))
}

/// A kind of base values.
#[derive(Clone, Copy)]
pub enum Kind {
    Boolean,
    Number,
    Ratio,
    Text,
    Date,
    Time,
}

fn index(kind: Kind) -> usize {
    match kind {
        Kind::Boolean => 0,
        Kind::Number => 1,
        Kind::Ratio => 2,
        Kind::Text => 3,
        Kind::Date => 4,
        Kind::Time => 5,
    }
}

pub fn same(a: Kind, b: Kind) -> bool {
    index(a) == index(b)
}

pub fn is_numeric(kind: Kind) -> bool {
    matches!(kind, Kind::Number | Kind::Ratio)
}

pub fn is_ordered(kind: Kind) -> bool {
    matches!(kind, Kind::Number | Kind::Ratio | Kind::Date | Kind::Time)
}

fn is_at(definitions: &[usize], d: usize, i: usize) -> bool {
    definitions[i] == d
}

/// The definition is one of these.
pub fn is_among(definitions: &[usize], d: usize) -> bool {
    any(definitions.len(), |i| is_at(definitions, d, i))
}

fn is_member(a: &[usize], b: &[usize], i: usize) -> bool {
    is_among(b, a[i])
}

/// Every definition of the first is one of the second.
pub fn is_subset(a: &[usize], b: &[usize]) -> bool {
    all(a.len(), |i| is_member(a, b, i))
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
        Base::Measure(m) => measure_base_fits(m, b),
        Base::Text => is_kind(b, Kind::Text),
        Base::Date => is_kind(b, Kind::Date),
        Base::Time => is_kind(b, Kind::Time),
        Base::Range(end) => range_fits(end, b),
        Base::Index(index) => index_base_fits(index, b),
    }
}

fn same_key_kind(a: KeyKind, b: KeyKind) -> bool {
    match (a, b) {
        (KeyKind::Boolean, KeyKind::Boolean) => true,
        (KeyKind::Number, KeyKind::Number) => true,
        (KeyKind::Ratio, KeyKind::Ratio) => true,
        (KeyKind::Text, KeyKind::Text) => true,
        (KeyKind::Date, KeyKind::Date) => true,
        (KeyKind::Time, KeyKind::Time) => true,
        (KeyKind::Measure(a), KeyKind::Measure(b)) => a == b,
        (KeyKind::Boolean, _) => false,
        (KeyKind::Number, _) => false,
        (KeyKind::Ratio, _) => false,
        (KeyKind::Text, _) => false,
        (KeyKind::Date, _) => false,
        (KeyKind::Time, _) => false,
        (KeyKind::Measure(_), _) => false,
    }
}

fn same_key_part(a: &[KeyPart], b: &[KeyPart], i: usize) -> bool {
    same_key_kind(a[i].kind, b[i].kind) && a[i].range == b[i].range
}

fn same_key_parts(a: &[KeyPart], b: &[KeyPart]) -> bool {
    all(a.len(), |i| same_key_part(a, b, i))
}

/// The rows and the keys of the first type fit those of the second.
pub fn key_fits(a: &IndexType, b: &IndexType) -> bool {
    is_subset(&a.definitions, &b.definitions)
        && a.key.len() == b.key.len()
        && same_key_parts(&a.key, &b.key)
}

fn index_fits(a: &IndexType, b: &IndexType) -> bool {
    a.length <= b.length && key_fits(a, b)
}

fn index_base_fits(a: &IndexType, b: &Base) -> bool {
    match b {
        Base::Index(b) => index_fits(a, b),
        _ => false,
    }
}

fn index_base(base: &Base) -> Option<&IndexType> {
    match base {
        Base::Index(index) => Some(index),
        _ => None,
    }
}

/// The index type of a type that is of no lists.
pub fn index_of(ty: &Ty) -> Option<&IndexType> {
    match ty.list {
        None => index_base(&ty.base),
        Some(_) => None,
    }
}

/// The type is of indices of one row.
pub fn is_entry(ty: &Ty) -> bool {
    match index_of(ty) {
        None => false,
        Some(index) => index.length <= 1,
    }
}

/// The type is of indices, or of lists of them.
pub fn has_index(ty: &Ty) -> bool {
    index_base(&ty.base).is_some()
}

/// The kind of the parts of keys that the values of a type are.
fn base_key(base: &Base) -> Option<KeyKind> {
    match base {
        Base::Boolean => Some(KeyKind::Boolean),
        Base::Number => Some(KeyKind::Number),
        Base::Ratio => Some(KeyKind::Ratio),
        Base::Text => Some(KeyKind::Text),
        Base::Date => Some(KeyKind::Date),
        Base::Time => Some(KeyKind::Time),
        Base::Measure(m) => Some(KeyKind::Measure(m.family)),
        Base::Instance(_) => None,
        Base::Row(_) => None,
        Base::Range(_) => None,
        Base::Index(_) => None,
    }
}

/// The kind of the parts of keys that the ends of a range are.
fn end_key(end: &EndType) -> KeyKind {
    match end {
        EndType::Number => KeyKind::Number,
        EndType::Ratio => KeyKind::Ratio,
        EndType::Date => KeyKind::Date,
        EndType::Time => KeyKind::Time,
        EndType::Measure(m) => KeyKind::Measure(m.family),
    }
}

fn is_key_kind(kind: Option<KeyKind>, other: KeyKind) -> bool {
    match kind {
        None => false,
        Some(kind) => same_key_kind(kind, other),
    }
}

/// The values of the type match parts of keys of the type (6.3, `lookup`).
pub fn is_key_value(ty: &Ty, part: KeyPart) -> bool {
    ty.list.is_none() && is_key_kind(base_key(&ty.base), part.kind)
}

fn is_range_key(ty: &Ty, kind: KeyKind) -> bool {
    match ends_of(ty) {
        None => false,
        Some(end) => same_key_kind(end_key(end), kind),
    }
}

/// The values of the type are parts of keys of the type (6.3, `entry`).
pub fn is_key_part(ty: &Ty, part: KeyPart) -> bool {
    if part.range {
        is_range_key(ty, part.kind)
    } else {
        is_key_value(ty, part)
    }
}

fn key_part_within(families: &[Family], key: &[KeyPart], i: usize) -> bool {
    is_kind_within(families, key[i].kind) && (!key[i].range || i + 1 == key.len())
}

fn is_kind_within(families: &[Family], kind: KeyKind) -> bool {
    match kind {
        KeyKind::Measure(family) => family < families.len(),
        _ => true,
    }
}

/// Only the last part of a key is of ranges.
fn is_key_within(families: &[Family], key: &[KeyPart]) -> bool {
    all(key.len(), |i| key_part_within(families, key, i))
}

fn range_fits(a: &EndType, b: &Base) -> bool {
    match b {
        Base::Range(b) => end_fits(a, b),
        _ => false,
    }
}

/// The kind of the ends of a range, when they are scalars.
fn end_kind(end: &EndType) -> Option<Kind> {
    match end {
        EndType::Number => Some(Kind::Number),
        EndType::Ratio => Some(Kind::Ratio),
        EndType::Date => Some(Kind::Date),
        EndType::Time => Some(Kind::Time),
        EndType::Measure(_) => None,
    }
}

pub fn is_end_kind(end: &EndType, kind: Kind) -> bool {
    same_kind(end_kind(end), kind)
}

fn end_fits(a: &EndType, b: &EndType) -> bool {
    match a {
        EndType::Number => is_end_kind(b, Kind::Number),
        EndType::Ratio => is_end_kind(b, Kind::Ratio),
        EndType::Date => is_end_kind(b, Kind::Date),
        EndType::Time => is_end_kind(b, Kind::Time),
        EndType::Measure(a) => end_measure_fits(a, b),
    }
}

fn end_measure_fits(a: &MeasureType, b: &EndType) -> bool {
    match b {
        EndType::Measure(b) => measure_fits(a, b),
        _ => false,
    }
}

/// The type of an end fits a type that is of no lists (6.3, `lower` and `upper`).
fn end_base_fits(a: &EndType, b: &Base) -> bool {
    match a {
        EndType::Number => is_kind(b, Kind::Number),
        EndType::Ratio => is_kind(b, Kind::Ratio),
        EndType::Date => is_kind(b, Kind::Date),
        EndType::Time => is_kind(b, Kind::Time),
        EndType::Measure(a) => measure_base_fits(a, b),
    }
}

/// A type that is of no lists fits that of an end (6.3, `range`).
fn base_end_fits(a: &Base, b: &EndType) -> bool {
    match a {
        Base::Measure(a) => end_measure_fits(a, b),
        Base::Number => is_end_kind(b, Kind::Number),
        Base::Ratio => is_end_kind(b, Kind::Ratio),
        Base::Date => is_end_kind(b, Kind::Date),
        Base::Time => is_end_kind(b, Kind::Time),
        _ => false,
    }
}

/// The type is of ranges.
pub fn is_range(base: &Base) -> bool {
    matches!(base, Base::Range(_))
}

/// The type of the ends of a range type.
pub fn ends_of(ty: &Ty) -> Option<&EndType> {
    match ty.list {
        None => base_ends(&ty.base),
        Some(_) => None,
    }
}

pub fn base_ends(base: &Base) -> Option<&EndType> {
    match base {
        Base::Range(end) => Some(end),
        _ => None,
    }
}

/// The type fits that of the ends of a range type.
pub fn is_end_of(a: &Ty, range: &Ty) -> bool {
    match ends_of(range) {
        None => false,
        Some(end) => a.list.is_none() && base_end_fits(&a.base, end),
    }
}

/// The type of the ends of a range type fits.
pub fn ends_fit(range: &Ty, b: &Ty) -> bool {
    match ends_of(range) {
        None => false,
        Some(end) => b.list.is_none() && end_base_fits(end, &b.base),
    }
}

/// The ends of a range type are of the kind.
pub fn has_ends(range: &Ty, kind: Kind) -> bool {
    match ends_of(range) {
        None => false,
        Some(end) => is_end_kind(end, kind),
    }
}

/// The measure type of the ends of a range type.
pub fn end_measure_of(range: &Ty) -> Option<&MeasureType> {
    match ends_of(range) {
        None => None,
        Some(end) => end_measure(end),
    }
}

pub fn end_measure(end: &EndType) -> Option<&MeasureType> {
    match end {
        EndType::Measure(m) => Some(m),
        _ => None,
    }
}

fn same_family_kind(a: FamilyKind, b: FamilyKind) -> bool {
    match (a, b) {
        (FamilyKind::Plain, FamilyKind::Plain) => true,
        (FamilyKind::Duration, FamilyKind::Duration) => true,
        (FamilyKind::Calendar, FamilyKind::Calendar) => true,
        (FamilyKind::Plain, _) => false,
        (FamilyKind::Duration, _) => false,
        (FamilyKind::Calendar, _) => false,
    }
}

/// The family is of the kind.
pub fn is_family_kind(families: &[Family], family: usize, kind: FamilyKind) -> bool {
    family < families.len() && same_family_kind(families[family].kind, kind)
}

fn measure_base_fits(a: &MeasureType, b: &Base) -> bool {
    match b {
        Base::Measure(b) => measure_fits(a, b),
        _ => false,
    }
}

fn same_root(a: Root, b: Root) -> bool {
    match (a, b) {
        (Root::Own, Root::Own) => true,
        (Root::Field(a), Root::Field(b)) => a == b,
        (Root::Variable(a), Root::Variable(b)) => a == b,
        (Root::Own, _) => false,
        (Root::Field(_), _) => false,
        (Root::Variable(_), _) => false,
    }
}

fn same_label(a: &[usize], b: &[usize], i: usize) -> bool {
    a[i] == b[i]
}

fn same_labels(a: &[usize], b: &[usize]) -> bool {
    all(a.len(), |i| same_label(a, b, i))
}

/// The paths are equal (3.3), and the instances of the first are of the definitions of the second.
fn path_fits(a: &Path, b: &Path) -> bool {
    same_root(a.root, b.root)
        && a.labels.len() == b.labels.len()
        && same_labels(&a.labels, &b.labels)
        && is_subset(&a.definitions, &b.definitions)
}

/// The order of origins (4.2).
pub fn owned_fits(a: &Owned, b: &Owned) -> bool {
    match b {
        Owned::None => is_unowned(a),
        Owned::By(b) => is_owned_by(a, b),
        Owned::Several => true,
    }
}

/// The origin is a path.
pub fn is_by(owned: &Owned) -> bool {
    matches!(owned, Owned::By(_))
}

pub fn is_unowned(a: &Owned) -> bool {
    matches!(a, Owned::None)
}

fn is_owned_by(a: &Owned, path: &Path) -> bool {
    match a {
        Owned::By(a) => path_fits(a, path),
        _ => false,
    }
}

/// The type makes the units available, of one family, with an origin that fits or is none.
pub fn measure_fits(a: &MeasureType, b: &MeasureType) -> bool {
    a.family == b.family && is_subset(&b.units, &a.units) && owned_fits(&a.owned, &b.owned)
}

/// The type makes the units available, of one family.
pub fn units_fit(a: &MeasureType, b: &MeasureType) -> bool {
    a.family == b.family && is_subset(&b.units, &a.units)
}

/// The origin is that of the other, or none.
pub fn is_owned_as(a: &Owned, b: &Owned) -> bool {
    is_unowned(a) || owned_fits(a, b)
}

fn row_fits(d: usize, base: &Base) -> bool {
    match base {
        Base::Instance(definitions) => is_among(definitions, d),
        Base::Row(other) => d == *other,
        _ => false,
    }
}

pub fn list_fits(a: Option<usize>, b: Option<usize>) -> bool {
    match a {
        None => b.is_none(),
        Some(n) => fits_in(n, b),
    }
}

pub fn fits_in(n: usize, length: Option<usize>) -> bool {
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

/// The type has no row and no path: it says the same in every instance.
pub fn is_free(ty: &Ty) -> bool {
    is_rowless(ty) && !is_by_path(&ty.base)
}

fn is_by_path(base: &Base) -> bool {
    match base_measure(base) {
        None => false,
        Some(m) => is_by(&m.owned),
    }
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
    fits_in(n, b.list) && a.list.is_none() && base_fits(&a.base, &b.base)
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

/// The greatest number of instances that a value of a type is, or has as elements.
pub fn instance_count(ty: &Ty) -> usize {
    if is_instance_base(&ty.base) {
        element_count(ty.list)
    } else {
        0
    }
}

fn is_instance_base(base: &Base) -> bool {
    matches!(base, Base::Instance(_) | Base::Row(_))
}

fn element_count(list: Option<usize>) -> usize {
    if let Some(n) = list {
        return n;
    }
    1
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
        Base::Measure(_) => None,
        Base::Text => Some(Kind::Text),
        Base::Date => Some(Kind::Date),
        Base::Time => Some(Kind::Time),
        Base::Range(_) => None,
        Base::Index(_) => None,
    }
}

fn same_kind(a: Option<Kind>, b: Kind) -> bool {
    match a {
        None => false,
        Some(a) => crate::ir::types::same(a, b),
    }
}

pub fn is_kind(base: &Base, kind: Kind) -> bool {
    same_kind(base_kind(base), kind)
}

/// The kind of a type, when it is a boolean or a scalar.
pub fn kind_of(ty: &Ty) -> Option<Kind> {
    match ty.list {
        None => base_kind(&ty.base),
        Some(_) => None,
    }
}

fn is_item_base(base: &Base) -> bool {
    !matches!(base, Base::Instance(_) | Base::Row(_))
}

/// The type is neither of instances nor of lists of them. No parameter has indices (6.4).
pub fn has_item_base(ty: &Ty) -> bool {
    is_item_base(&ty.base)
}

/// The elements of a list type are no instances.
pub fn has_item_elements(ty: &Ty) -> bool {
    ty.list.is_some() && has_item_base(ty)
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

/// The type is of instances of all the definitions, at least.
pub fn is_instances(ty: &Ty, definitions: &[usize]) -> bool {
    ty.list.is_none() && instance_fits(definitions, &ty.base)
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
    all(definitions.len(), |i| is_below(definitions, count, i))
}

fn comes_after(definitions: &[usize], i: usize) -> bool {
    i == 0 || definitions[i - 1] < definitions[i]
}

fn do_ascend(definitions: &[usize]) -> bool {
    all(definitions.len(), |i| comes_after(definitions, i))
}

/// 4.1: the definitions of a type: some, of the program, none of them twice.
fn are_definitions(definitions: &[usize], count: usize) -> bool {
    !definitions.is_empty() && are_below(definitions, count) && do_ascend(definitions)
}

/// The measure type of a type that is of no lists and no ranges.
pub fn measure_of(ty: &Ty) -> Option<&MeasureType> {
    match ty.list {
        None => own_measure(&ty.base),
        Some(_) => None,
    }
}

pub fn own_measure(base: &Base) -> Option<&MeasureType> {
    match base {
        Base::Measure(m) => Some(m),
        _ => None,
    }
}

/// The measure type of a type, or of the ends of its ranges.
pub fn base_measure(base: &Base) -> Option<&MeasureType> {
    match base {
        Base::Measure(m) => Some(m),
        Base::Range(end) => end_measure(end),
        _ => None,
    }
}

// Well-formed types (4.3)

fn is_literal(unit: &Unit) -> bool {
    matches!(&unit.scale, Scale::Literal(_))
}

pub fn is_dynamic(unit: &Unit) -> bool {
    matches!(&unit.scale, Scale::Dynamic(_))
}

/// The unit is one of the family, with a literal scale.
pub fn is_literal_unit(family: &Family, unit: usize) -> bool {
    unit < family.units.len() && is_literal(&family.units[unit])
}

fn is_literal_at(family: &Family, units: &[usize], i: usize) -> bool {
    is_literal_unit(family, units[i])
}

fn has_literal(family: &Family, units: &[usize]) -> bool {
    any(units.len(), |i| is_literal_at(family, units, i))
}

fn is_declared(unit: &Unit, definition: usize) -> bool {
    match &unit.scale {
        Scale::Literal(_) => true,
        Scale::Dynamic(declarers) => find_declarer(declarers, definition).is_some(),
    }
}

/// The term by which a definition gives a scale.
pub fn find_declarer(declarers: &[Declarer], definition: usize) -> Option<usize> {
    find_first(declarers.len(), |i| declarer_at(declarers, definition, i))
}

fn declarer_at(declarers: &[Declarer], definition: usize, i: usize) -> Option<usize> {
    if declarers[i].definition == definition {
        Some(declarers[i].term)
    } else {
        None
    }
}

fn is_declared_by(family: &Family, unit: usize, definitions: &[usize], i: usize) -> bool {
    is_declared(&family.units[unit], definitions[i])
}

/// Every definition gives the unit a scale, or it is literal.
fn is_declared_by_all(family: &Family, unit: usize, definitions: &[usize]) -> bool {
    all(definitions.len(), |i| {
        is_declared_by(family, unit, definitions, i)
    })
}

fn unit_declared(family: &Family, units: &[usize], definitions: &[usize], i: usize) -> bool {
    units[i] < family.units.len() && is_declared_by_all(family, units[i], definitions)
}

fn units_declared(family: &Family, units: &[usize], definitions: &[usize]) -> bool {
    all(units.len(), |i| {
        unit_declared(family, units, definitions, i)
    })
}

fn gives_scale(unit: &Unit, definition: usize) -> bool {
    match &unit.scale {
        Scale::Literal(_) => false,
        Scale::Dynamic(declarers) => find_declarer(declarers, definition).is_some(),
    }
}

fn gives_scale_at(units: &[Unit], definition: usize, i: usize) -> bool {
    gives_scale(&units[i], definition)
}

/// The definition is an owner of the family (3.3).
fn is_owner(units: &[Unit], definition: usize) -> bool {
    any(units.len(), |i| gives_scale_at(units, definition, i))
}

fn is_owner_at(family: &Family, definitions: &[usize], i: usize) -> bool {
    is_owner(&family.units, definitions[i])
}

fn are_owners(family: &Family, definitions: &[usize]) -> bool {
    all(definitions.len(), |i| is_owner_at(family, definitions, i))
}

/// What a type is well formed in: the number of the definitions, the families, and of the scope its
/// definition and the numbers of its fields and its variables.
#[derive(Clone, Copy)]
pub struct Within<'a> {
    pub count: usize,
    pub families: &'a [Family],
    pub definition: Option<usize>,
    pub fields: usize,
    pub variables: usize,
}

fn is_root_within(within: Within, root: Root) -> bool {
    match root {
        Root::Own => within.definition.is_some(),
        Root::Field(l) => l < within.fields,
        Root::Variable(k) => k < within.variables,
    }
}

fn is_owned_within(within: Within, family: &Family, units: &[usize], owned: &Owned) -> bool {
    match owned {
        Owned::None => has_literal(family, units),
        Owned::Several => has_literal(family, units),
        Owned::By(path) => {
            is_root_within(within, path.root)
                && !path.definitions.is_empty()
                && are_below(&path.definitions, within.count)
                && are_owners(family, &path.definitions)
                && units_declared(family, units, &path.definitions)
        }
    }
}

fn is_measure_within(within: Within, m: &MeasureType) -> bool {
    m.family < within.families.len()
        && !m.units.is_empty()
        && are_below(&m.units, within.families[m.family].units.len())
        && is_owned_within(within, &within.families[m.family], &m.units, &m.owned)
}

fn is_end_within(within: Within, end: &EndType) -> bool {
    match end {
        EndType::Measure(m) => is_measure_within(within, m),
        _ => true,
    }
}

/// 4.3: the type names definitions (some), families and units of the program, rows of the definition only,
/// and paths of the scope.
pub fn is_well_formed(ty: &Ty, within: Within) -> bool {
    match &ty.base {
        Base::Instance(definitions) => are_definitions(definitions, within.count),
        Base::Row(d) => is_definition(within.definition, *d),
        Base::Measure(m) => is_measure_within(within, m),
        Base::Range(end) => is_end_within(within, end),
        Base::Index(index) => {
            are_definitions(&index.definitions, within.count)
                && is_key_within(within.families, &index.key)
        }
        _ => true,
    }
}

fn is_definition(definition: Option<usize>, d: usize) -> bool {
    match definition {
        None => false,
        Some(own) => own == d,
    }
}
